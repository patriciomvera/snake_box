import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s22624 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150593950447406153752) (lf 57349) (lf 57349)) (node (lf 56628540203047) (lf 14362001466) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 8781505959779352690736) (lf 1695823) (lf 1695823)) (lf 17248952513)) (node (node (lf 1187979) (lf 109961632350236) (lf 1187979) (lf 1187979)) (node (lf 4228243495) (lf 1080987063388209228) (lf 4228243495) (lf 4228243495)) (lf 66526426882073) (lf 3309873)) (node (node (lf 118209782145171) (lf 8265105209906579554348) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642841255) (lf 6272631650169745866760) (lf 105015642841255) (lf 105015642841255)) (lf 1876195) (lf 3441009)) (node (node (lf 14966579351) (lf 963870381587251254) (lf 14966579351) (lf 14966579351)) (node (lf 106115691323553) (lf 8191210135125922136086) (lf 106115691323553) (lf 106115691323553)) (lf 131407411994799) (lf 7895909108658213191704))) (node (node (node (lf 1597579) (lf 7379472334386467536924) (lf 1597579) (lf 1597579)) (node (lf 1515687) (lf 8633977051981774651456) (lf 1515687) (lf 1515687)) (node (lf 14966972619) (lf 1071965575314260038) (lf 14966972619) (lf 14966972619)) (lf 3326217)) (node (node (lf 1140957193) (lf 8486529180390187106332) (lf 1140957193) (lf 1140957193)) (node (lf 11215908654132681342992) (lf 9150593984532266614870) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 12913153249393488019486) (lf 3350935)) (node (node (lf 10268893321) (lf 136350985551916) (lf 10268893321) (lf 10268893321)) (node (lf 106115288719513) (lf 101164197281800) (lf 106115288719513) (lf 106115288719513)) (lf 16577781959) (lf 3383707)) (node (node (lf 106113677910169) (lf 8486403093894271664182) (lf 106113677910169) (lf 106113677910169)) (node (lf 1663171) (lf 855785095008075808) (lf 1663171) (lf 1663171)) (lf 16175194321) (lf 810731499703140376))) (node (node (node (lf 1630343) (lf 9150395794262824747036) (lf 1630343) (lf 1630343)) (node (lf 129204361732267) (lf 9150593972437638709312) (lf 129204361732267) (lf 129204361732267)) (node (lf 132506252353743) (lf 999907975236354118) (lf 132506252353743) (lf 132506252353743)) (lf 3408153)) (node (node (lf 14026940553) (lf 8412526040109193527340) (lf 14026940553) (lf 14026940553)) (node (lf 132504104607889) (lf 131956428636256) (lf 132504104607889) (lf 132504104607889)) (lf 53332287299617) (lf 3195211)) (node (node (lf 18143888236557) (lf 8412580087702768582708) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414162721943142426) (lf 828744804203675660) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 2040009) (lf 963870381587218443)) (node (node (lf 8265006124671624741008) (lf 117659958689846) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 118210990497987) (lf 8781505953182282924068) (lf 118210990497987) (lf 118210990497987)) (lf 2023603) (lf 1026904284635545624))) (node (node (node (lf 1155211) (lf 1035913683047759900) (lf 1155211) (lf 1155211)) (node (lf 95119232770189) (lf 8855401035659521736776) (lf 95119232770189) (lf 95119232770189)) (lf 103367511432038939215151174) (lf 3211559)) (node (node (lf 1286291) (lf 1053936877918699564) (lf 1286291) (lf 1286291)) (node (lf 169328347856932) (lf 630578720528236552) (lf 169328347856932) (lf 169328347856932)) (lf 15504023779) (lf 3490145)) (node (node (lf 4228128799) (lf 8412679166894570913844) (lf 4228128799) (lf 4228128799)) (node (lf 106115691372719) (lf 828750302432985110) (lf 106115691372719) (lf 106115691372719)) (lf 1071985919098699946) (lf 131950455947340)) (node (node (lf 1351717) (lf 900825483422728250) (lf 1351717) (lf 1351717)) (node (lf 14027399367) (lf 855775194571587622) (lf 14027399367) (lf 14027399367)) (lf 2039929) (lf 1008889885857775640)))) (node (node (node (node (lf 548869) (lf 8855464059666025971736) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 1053967664244621370) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449747535) (lf 936845485422542896) (lf 7449747535) (lf 7449747535)) (lf 3195139)) (node (node (lf 1695889) (lf 1116978477548535836) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 1080989262411497548) (lf 12819243183) (lf 12819243183)) (lf 66526426767385) (lf 3473717)) (node (node (lf 7896026202252887867526) (lf 8634085127377715462188) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505322663) (lf 828753600028393480) (lf 135802505322663) (lf 135802505322663)) (lf 1892455) (lf 3359091)) (node (node (lf 35736342749209) (lf 1116992771199549494) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557105825) (lf 936831191771381782) (lf 106115557105825) (lf 106115557105825)) (lf 1080995317913600174) (lf 8855139800492854706200))) (node (node (node (lf 873787397950750854) (lf 8486276978811053899804) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 12416491657) (lf 1008911876090331200) (lf 12416491657) (lf 12416491657)) (node (lf 16040845519) (lf 1071971072872398928) (lf 16040845519) (lf 16040845519)) (lf 3326221)) (node (node (lf 2214731785) (lf 8634112140179386712092) (lf 2214731785) (lf 2214731785)) (node (lf 106114751783085) (lf 126458199326806) (lf 106114751783085) (lf 106114751783085)) (lf 15101321423) (lf 3522881)) (node (node (lf 12416458905) (lf 8855256909476329340980) (lf 12416458905) (lf 12416458905)) (node (lf 136901614297241) (lf 7674701293364533772296) (lf 136901614297241) (lf 136901614297241)) (lf 16711999717) (lf 1105931)) (node (node (lf 123705863938201) (lf 963870381587398710) (lf 123705863938201) (lf 123705863938201)) (node (lf 1646787) (lf 855771896036704288) (lf 1646787) (lf 1646787)) (lf 16175177937) (lf 8412526029114077249560))) (node (node (node (lf 79791760533807327459983364) (lf 7896026204447548293148) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8633859947400709554314) (lf 8855464081656258527296) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1080987069898670280) (lf 3277083)) (node (node (lf 7674638256168252833928) (lf 819749694074175532) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959857203) (lf 126459138850916) (lf 3959857203) (lf 3959857203)) (lf 141302345490593) (lf 3342673)) (node (node (lf 1279039888305635340) (lf 900818886621462580) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12685058221) (lf 747674509863337996) (lf 12685058221) (lf 12685058221)) (lf 1630363545429098570) (lf 900825483422728199)) (node (node (lf 2885984291) (lf 9150593966940080570422) (lf 2885984291) (lf 2885984291)) (node (lf 7896134315035445444742) (lf 828755801064947750) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8121147495) (lf 8412580072309605793816))) (node (node (node (lf 1155085) (lf 7379562406379015110684) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486564) (lf 123158724870216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 122609976533143) (lf 3326247)) (node (node (lf 1482909) (lf 864785691555921964) (lf 1482909) (lf 1482909)) (node (lf 12148170917) (lf 7674521149379438624776) (lf 12148170917) (lf 12148170917)) (lf 15772475619) (lf 3424613)) (node (node (lf 6375596059) (lf 9150593965840568942644) (lf 6375596059) (lf 6375596059)) (node (lf 105565935550622) (lf 738672808166719510) (lf 105565935550622) (lf 105565935550622)) (lf 16175177957) (lf 14362402902)) (node (node (lf 11611185315) (lf 1008916274136809530) (lf 11611185315) (lf 11611185315)) (node (lf 14027399305) (lf 8191246172719034187814) (lf 14027399305) (lf 14027399305)) (lf 25233924184) (lf 1080947480969445400)))) (node (node (node (node (lf 286739) (lf 126454038577176) (lf 286739) (lf 286739)) (node (lf 12282355879) (lf 15435874362) (lf 12282355879) (lf 12282355879)) (node (lf 6375989319) (lf 936853188446388286) (lf 6375989319) (lf 6375989319)) (lf 3482023)) (node (node (lf 1302663) (lf 9150548916650155622428) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 1117019159478976588) (lf 16040452267) (lf 16040452267)) (lf 1818778) (lf 3522871)) (node (node (lf 48930482233367) (lf 8486529189186280128556) (lf 48930482233367) (lf 48930482233367)) (node (lf 9076653869361651925158) (lf 6494019600652427411464) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 13208400242012121219142) (lf 3424633)) (node (node (lf 35736342700049) (lf 7896071254737473241142) (lf 35736342700049) (lf 35736342700049)) (node (lf 9445602264933595545776) (lf 828753601236353050) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 62129856716849) (lf 7379472332187444281368))) (node (node (node (lf 1105927) (lf 94568469331996) (lf 1105927) (lf 1105927)) (node (lf 1450121) (lf 12885524544) (lf 1450121) (lf 1450121)) (node (lf 62127843418185) (lf 7674737351848366751806) (lf 62127843418185) (lf 62127843418185)) (lf 3260687)) (node (node (lf 5436088337) (lf 8855491083462813499420) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607919) (lf 136353804124246) (lf 132504104607919) (lf 132504104607919)) (lf 14967038159) (lf 3227975)) (node (node (lf 1269787) (lf 963869282075623476) (lf 1269787) (lf 1269787)) (node (lf 12953526425) (lf 7674737322161552801800) (lf 12953526425) (lf 12953526425)) (lf 1892553) (lf 963853892201398296)) (node (node (lf 106113677861009) (lf 1053942375476985910) (lf 106113677861009) (lf 106113677861009)) (node (lf 1630279) (lf 1071944679627096096) (lf 1630279) (lf 1630279)) (lf 141303419117745) (lf 98966247473176))) (node (node (node (lf 110511187435657) (lf 8633895967397272535068) (lf 110511187435657) (lf 110511187435657)) (node (lf 1417261) (lf 128655746220096) (lf 1417261) (lf 1417261)) (lf 8855446076609906933904) (lf 3211553)) (node (node (lf 5570224147) (lf 8264961094718503436332) (lf 5570224147) (lf 5570224147)) (node (lf 12148170915) (lf 136354743648356) (lf 12148170915) (lf 12148170915)) (lf 140752589668512) (lf 3277145)) (node (node (lf 12684861595) (lf 109963242962996) (lf 12684861595) (lf 12684861595)) (node (lf 1564735) (lf 855785093665898508) (lf 1564735) (lf 1564735)) (lf 130307900334283) (lf 1080969472745799744)) (node (node (lf 12013838499) (lf 8855464076158700388406) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 855785095410728998) (lf 1646665) (lf 1646665)) (lf 7986798647) (lf 900803493458673688))) (node (node (node (lf 95118293082253) (lf 8412580074508629049372) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488437388) (lf 9150666034429723279432) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 135254830145686) (lf 3260715)) (node (node (lf 47832447000599) (lf 7896107278036934131756) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 693629115311538184) (lf 1499191) (lf 1499191)) (lf 15772442787) (lf 3359079)) (node (node (lf 10805829787) (lf 8634112153373526245428) (lf 10805829787) (lf 10805829787)) (node (lf 1581121) (lf 855785094336987158) (lf 1581121) (lf 1581121)) (lf 1957999) (lf 15301959780)) (node (node (lf 125906229436579) (lf 123151745384506) (lf 125906229436579) (lf 125906229436579)) (node (lf 12175328513094859710474) (lf 828759099868315690) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 2105581) (lf 8634040080386325397528)))) (node (node (node (node (lf 1204359) (lf 131951596797976) (lf 1204359) (lf 1204359)) (node (lf 11208532105) (lf 16643981370) (lf 11208532105) (lf 11208532105)) (node (lf 14027448519) (lf 909835988728627270) (lf 14027448519) (lf 14027448519)) (lf 3211529)) (node (node (lf 1695903) (lf 8634085118581622439964) (lf 1695903) (lf 1695903)) (node (lf 62126769446959) (lf 1117024657037197388) (lf 62126769446959) (lf 62126769446959)) (lf 794653) (lf 3473723)) (node (node (lf 1261056275853262856) (lf 8634112148975479734316) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 106115288719541) (lf 792708307113869320) (lf 106115288719541) (lf 106115288719541)) (lf 15504007367) (lf 3539321)) (node (node (lf 87046201075363972919820304) (lf 8633941017687197483062) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9445602263833815416992) (lf 738678305724858400) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16175194349) (lf 8633850929201975492632))) (node (node (node (lf 581639) (lf 810733699934355484) (lf 581639) (lf 581639)) (node (lf 58827831877675) (lf 117660629778496) (lf 58827831877675) (lf 58827831877675)) (node (lf 101553901350691461298487312) (lf 8781587032269226901566) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3211543)) (node (node (lf 11879456909) (lf 136349911810076) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 125359358771296) (lf 106114751766673) (lf 106114751766673)) (lf 53332690018385) (lf 3408201)) (node (node (lf 10537361555) (lf 7379562419573154644020) (lf 10537361555) (lf 10537361555)) (node (lf 9150449853405433594008) (lf 936823495189987336) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 1876169) (lf 1026906483658555403)) (node (node (lf 7084274890716363292816) (lf 8412679167994082541622) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 56630687948871) (lf 891813892295540772) (lf 56630687948871) (lf 56630687948871)) (lf 811059) (lf 8633895965198249279512))) (node (node (node (lf 106507) (lf 85767007715356) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 1080973869248512072) (lf 26941055082509) (lf 26941055082509)) (lf 52232775720983) (lf 3195173)) (node (node (lf 10403111059) (lf 100067101294636) (lf 10403111059) (lf 10403111059)) (node (lf 819754100241744018) (lf 136355146301546) (lf 819754100241744018) (lf 819754100241744018)) (lf 6913040483) (lf 3244383)) (node (node (lf 846764701413228684) (lf 1035926877187440692) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 34638576148527) (lf 891789697939456012) (lf 34638576148527) (lf 34638576148527)) (lf 1071986469458690250) (lf 1008916276754251848)) (node (node (lf 15235080355) (lf 8855491097756464660534) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852041) (lf 101166210547750) (lf 48933703852041) (lf 48933703852041)) (lf 16577781975) (lf 8855337958876459368472))) (node (node (node (lf 94568470126730) (lf 9150449837458353291292) (lf 94568470126730) (lf 94568470126730)) (node (lf 4228259887) (lf 1026938369496236108) (lf 4228259887) (lf 4228259887)) (lf 66526963769431) (lf 3178801)) (node (node (lf 84023517546408279781031942) (lf 1035922479140929580) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091763) (lf 7674566185375712411656) (lf 105015777091763) (lf 105015777091763)) (lf 195719848542244) (lf 3441003)) (node (node (lf 10671579287) (lf 131953475846196) (lf 10671579287) (lf 10671579287)) (node (lf 175926222913568) (lf 999900282413105174) (lf 175926222913568) (lf 175926222913568)) (lf 61030076833839) (lf 16644104312)) (node (node (lf 125906229502117) (lf 131948912148538) (lf 125906229502117) (lf 125906229502117)) (node (lf 1053955576127045770) (lf 891813893100847152) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 17249018097) (lf 8412724187497681911832))))) (node (node (node (node (node (lf 90117) (lf 123155503644696) (lf 90117) (lf 90117)) (node (lf 10846928735012479320070) (lf 1026943867054456890) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436465227) (lf 7674737344151785357360) (lf 5436465227) (lf 5436465227)) (lf 17248821441)) (node (node (lf 1187975) (lf 1026906483658948636) (lf 1187975) (lf 1187975)) (node (lf 7449468967) (lf 1117015860944044108) (lf 7449468967) (lf 7449468967)) (lf 66526963769417) (lf 3375413)) (node (node (lf 118209782210711) (lf 8412679162496524402732) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642841239) (lf 6493992579054663139336) (lf 105015642841239) (lf 105015642841239)) (lf 15369789605) (lf 3457393)) (node (node (lf 14966841503) (lf 1026920777309962294) (lf 14966841503) (lf 14966841503)) (node (lf 141300197744817) (lf 7674737329858134196246) (lf 141300197744817) (lf 141300197744817)) (lf 1080995317913796814) (lf 8412417942723020161048))) (node (node (node (lf 1335443) (lf 774704902915325980) (lf 1335443) (lf 1335443)) (node (lf 1368201) (lf 8855337980866691924032) (lf 1368201) (lf 1368201)) (node (lf 16040714443) (lf 936859785516154954) (lf 16040714443) (lf 16040714443)) (lf 3178765)) (node (node (lf 2214731789) (lf 8634103132980131954716) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914795126800) (lf 123159664394326) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1576312652513787934) (lf 3375425)) (node (node (lf 12416393367) (lf 819754093328646196) (lf 12416393367) (lf 12416393367)) (node (lf 136902151184567) (lf 999900281473581064) (lf 136902151184567) (lf 136902151184567)) (lf 15503777959) (lf 105562176487435)) (node (node (lf 123705863954585) (lf 8633977046484216512566) (lf 123705863954585) (lf 123705863954585)) (node (lf 1859779) (lf 891813892027105312) (lf 1859779) (lf 1859779)) (lf 16175194289) (lf 7379508360984463310872))) (node (node (node (lf 1122313) (lf 98966515908636) (lf 1122313) (lf 1122313)) (node (lf 129204227498147) (lf 123158187999296) (lf 129204227498147) (lf 129204227498147)) (node (lf 132506252353737) (lf 1071965570348023878) (lf 132506252353737) (lf 132506252353737)) (lf 3490073)) (node (node (lf 11879587985) (lf 8486313016404165951532) (lf 11879587985) (lf 11879587985)) (node (lf 8855301943827497320592) (lf 136354475212896) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 12986944728738332016672) (lf 3178833)) (node (node (lf 2214830107) (lf 8486367063997741006900) (lf 2214830107) (lf 2214830107)) (node (lf 12953559221) (lf 675616915825278988) (lf 12953559221) (lf 12953559221)) (lf 1117024664420122824) (lf 1035927979182309430)) (node (node (lf 8265006124671490523280) (lf 8412724203990356328502) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 127008023060679) (lf 7674737337554715590692) (lf 127008023060679) (lf 127008023060679)) (lf 1859763) (lf 10201022488))) (node (node (node (lf 1269899) (lf 1080949679992553500) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 9150548940839411433544) (lf 97318390243469) (lf 97318390243469)) (lf 103367511405016791359471638) (lf 3227943)) (node (node (lf 1482899) (lf 1116987273641410604) (lf 1482899) (lf 1482899)) (node (lf 20669964324) (lf 6493929528659879837704) (lf 20669964324) (lf 20669964324)) (lf 15772459235) (lf 3514795)) (node (node (lf 6375612447) (lf 8855401024664405458996) (lf 6375612447) (lf 6375612447)) (node (lf 106115691372703) (lf 7305631311597431685142) (lf 106115691372703) (lf 106115691372703)) (lf 16175177963) (lf 1138764)) (node (node (lf 55528894341157) (lf 1026926274868150330) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646791) (lf 8781505954281794551846) (lf 1646791) (lf 1646791)) (lf 206716307161176) (lf 1026904284635693080)))) (node (node (node (node (lf 548871) (lf 9150611964845915668504) (lf 548871) (lf 548871)) (node (lf 11745419427) (lf 1080989262411497530) (lf 11745419427) (lf 11745419427)) (node (lf 5302214727) (lf 999895880608448560) (lf 5302214727) (lf 5302214727)) (lf 3318163)) (node (node (lf 1302667) (lf 10469605404) (lf 1302667) (lf 1302667)) (node (lf 16040468655) (lf 1117018059967332428) (lf 16040468655) (lf 16040468655)) (lf 12691792317210438467608) (lf 3522869)) (node (node (lf 7896026205551422750854) (lf 8855446056262632734764) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802505322647) (lf 7305658325498614562824) (lf 135802505322647) (lf 135802505322647)) (lf 56631493189671) (lf 3252619)) (node (node (lf 35736342732825) (lf 12214288438) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197695649) (lf 8781587010278994346006) (lf 141300197695649) (lf 141300197695649)) (lf 1080995317645164718) (lf 9150287705672744402968))) (node (node (node (lf 872488965) (lf 8633850931400998748188) (lf 872488965) (lf 872488965)) (node (lf 1515685) (lf 1026926274868248640) (lf 1515685) (lf 1515685)) (node (lf 1712209) (lf 122058139484248) (lf 1712209) (lf 1712209)) (lf 3162383)) (node (node (lf 3288473609) (lf 8855473069064303984668) (lf 3288473609) (lf 3288473609)) (node (lf 132503030849709) (lf 9150639020528540401750) (lf 132503030849709) (lf 132503030849709)) (lf 15101321375) (lf 3547567)) (node (node (lf 12416393353) (lf 100067638165556) (lf 12416393353) (lf 12416393353)) (node (lf 12953526453) (lf 855758701897170952) (lf 12953526453) (lf 12953526453)) (lf 1892581) (lf 819738704125280280)) (node (node (lf 106113677893777) (lf 1008906378532192310) (lf 106113677893777) (lf 106113677893777)) (node (lf 1876163) (lf 891800693055733792) (lf 1876163) (lf 1876163)) (lf 132507057660081) (lf 8486313005409049673752))) (node (node (node (lf 9740205138888510980100) (lf 8264961085922410414108) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1053937981860438154) (lf 125357211287616) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 1008921229322158224) (lf 3326235)) (node (node (lf 1204243) (lf 7379517379178834346028) (lf 1204243) (lf 1204243)) (node (lf 3557187603) (lf 8855491123045232099428) (lf 3557187603) (lf 3557187603)) (lf 141302345375905) (lf 3359063)) (node (node (lf 10805813403) (lf 8265042163909842763828) (lf 10805813403) (lf 10805813403)) (node (lf 12685058205) (lf 828755799320117260) (lf 12685058205) (lf 12685058205)) (lf 1630363545429098538) (lf 900825487650652224)) (node (node (lf 2886000675) (lf 123157516910646) (lf 2886000675) (lf 2886000675)) (node (lf 8486430125394151096454) (lf 8781415882289246978086) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8121147479) (lf 8633941001194523066392))) (node (node (node (lf 80999653353768227677749252) (lf 864776895462899740) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 125357748158536) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 135804653068439) (lf 3162411)) (node (node (lf 98966516727954) (lf 8265006130714777223212) (lf 98966516727954) (lf 98966516727954)) (node (lf 12685090997) (lf 675614716802023432) (lf 12685090997) (lf 12685090997)) (lf 15504007363) (lf 3457381)) (node (node (lf 4228112407) (lf 123157382692916) (lf 4228112407) (lf 4228112407)) (node (lf 105565935485086) (lf 828753600967917590) (lf 105565935485086) (lf 105565935485086)) (lf 16175177901) (lf 15033491552)) (node (node (lf 12148056227) (lf 1053952271081603130) (lf 12148056227) (lf 12148056227)) (node (lf 1646729) (lf 936839987864404006) (lf 1646729) (lf 1646729)) (lf 16712130745) (lf 10201169944)))) (node (node (node (node (lf 548883) (lf 9150638986443679940632) (lf 548883) (lf 548883)) (node (lf 15503646887) (lf 15704342586) (lf 15503646887) (lf 15503646887)) (node (lf 7449731143) (lf 104465953390654) (lf 7449731143) (lf 7449731143)) (lf 3514795)) (node (node (lf 1433735) (lf 117658213859356) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 15435874380) (lf 12819226791) (lf 12819226791)) (lf 14899822746) (lf 3359035)) (node (node (lf 48929945346057) (lf 8634103141776224976940) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651925142) (lf 765686709349597192) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 13208400242012121219110) (lf 3449251)) (node (node (lf 53330676293657) (lf 8265006136212335362102) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933595545760) (lf 936849887898239002) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 202317723713616) (lf 7895981166252251250712))) (node (node (node (lf 73735) (lf 6715425576528734748700) (lf 73735) (lf 73735)) (node (lf 1515657) (lf 8265105220901695832128) (lf 1515657) (lf 1515657)) (node (lf 62128917192781) (lf 891817185730150462) (lf 62128917192781) (lf 62128917192781)) (lf 3293455)) (node (node (lf 5436219409) (lf 9150638988642703196188) (lf 5436219409) (lf 5436219409)) (node (lf 12953460909) (lf 8486529217773582450784) (lf 12953460909) (lf 12953460909)) (lf 14967038111) (lf 3260743)) (node (node (lf 85231410240267290920763402) (lf 1026919677798334516) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711688377) (lf 891787498916200456) (lf 16711688377) (lf 16711688377)) (lf 1974501) (lf 1008889888475185176)) (node (node (lf 123705863905425) (lf 1080963973643862070) (lf 123705863905425) (lf 123705863905425)) (node (lf 56629748359235) (lf 828753601907441700) (lf 56629748359235) (lf 56629748359235)) (lf 9445818464107209818288) (lf 7379517368183718068248))) (node (node (node (lf 13490069641) (lf 8855256896282189807644) (lf 13490069641) (lf 13490069641)) (node (lf 26941055131685) (lf 131954281152576) (lf 26941055131685) (lf 26941055131685)) (lf 1080987069898621072) (lf 3244321)) (node (node (lf 1237139) (lf 8412535047308448284716) (lf 1237139) (lf 1237139)) (node (lf 12148170899) (lf 128658296356966) (lf 12148170899) (lf 12148170899)) (lf 1153045214564843680) (lf 3178845)) (node (node (lf 10805813389) (lf 963869282075770932) (lf 10805813389) (lf 10805813389)) (node (lf 35738356244535) (lf 936849886958714892) (lf 35738356244535) (lf 35738356244535)) (lf 131407411962059) (lf 12886007872)) (node (node (lf 15235063971) (lf 125356540198966) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 891813892429758502) (lf 48933703852103) (lf 48933703852103)) (lf 7986667575) (lf 7896107267041817853976))) (node (node (node (lf 774704907479523466) (lf 8486367050803601473564) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1433647) (lf 131954818023496) (lf 1433647) (lf 1433647)) (lf 135254360244374) (lf 3309867)) (node (node (lf 84022336846697872777953286) (lf 109962706092076) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 6493974564656153624584) (lf 34638307581975) (lf 34638307581975)) (lf 8634112179769926238370) (lf 3408231)) (node (node (lf 10805829783) (lf 8855473082258443518004) (lf 10805829783) (lf 10805829783)) (node (lf 35738356162593) (lf 891813891356016662) (lf 35738356162593) (lf 35738356162593)) (lf 62129856929895) (lf 15436144742)) (node (node (lf 12148121765) (lf 125351037075514) (lf 12148121765) (lf 12148121765)) (node (lf 13893198019) (lf 936849888971980842) (lf 13893198019) (lf 13893198019)) (lf 2105533) (lf 8855401009271242670104)))) (node (node (node (node (lf 1597575) (lf 136349643374616) (lf 1597575) (lf 1597575)) (node (lf 1368229) (lf 900825483691229248) (lf 1368229) (lf 1368229)) (node (lf 14966989007) (lf 936857586492899398) (lf 14966989007) (lf 14966989007)) (lf 3227913)) (node (node (lf 1695919) (lf 8855446047466539712540) (lf 1695919) (lf 1695919)) (node (lf 35737416605713) (lf 16107044940) (lf 35737416605713) (lf 35737416605713)) (lf 630813) (lf 3162431)) (node (node (lf 10330573015638421454856) (lf 126455380754476) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12416639157) (lf 855785093397463048) (lf 12416639157) (lf 12416639157)) (lf 16577847527) (lf 3187075)) (node (node (lf 87046201075363972919787536) (lf 8855301946572114755638) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1597507) (lf 828753601639006240) (lf 1597507) (lf 1597507)) (lf 132507192107217) (lf 9150359763266782461976))) (node (node (node (lf 1122439) (lf 8264952078723155656732) (lf 1122439) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 8412724209487914467392) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 101553901350691461298454544) (lf 999903577189843006) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3227927)) (node (node (lf 14026940557) (lf 7379508371979579588652) (lf 14026940557) (lf 14026940557)) (node (lf 132504104607917) (lf 126458870415456) (lf 132504104607917) (lf 132504104607917)) (lf 53332690018337) (lf 3457353)) (node (node (lf 10671579283) (lf 864790089602433076) (lf 10671579283) (lf 10671579283)) (node (lf 34638576050203) (lf 8191291192222633558024) (lf 34638576050203) (lf 34638576050203)) (lf 16712081609) (lf 1116978478555529244)) (node (node (lf 8264866511433774596240) (lf 8486466144289054965814) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 98530627489893313900199942) (lf 936849888569327652) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 679987) (lf 8855256894083166552088))) (node (node (node (lf 221195) (lf 963856087936090140) (lf 221195) (lf 221195)) (node (lf 1351106279510458404) (lf 1117002666804346952) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 48934106488855) (lf 3227941)) (node (node (lf 12013723795) (lf 94563100737580) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 136355548954736) (lf 1482805) (lf 1482805)) (lf 7181475939) (lf 3277151)) (node (node (lf 1302559) (lf 1080962874132234292) (lf 1302559) (lf 1302559)) (node (lf 96111964126363120197550110) (lf 936825694213242892) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1071986469458690218) (lf 1008916274136809483)) (node (node (lf 12013887651) (lf 128655075131446) (lf 12013887651) (lf 12013887651)) (node (lf 1477229061658452038) (lf 999900283486847014) (lf 1477229061658452038) (lf 1477229061658452038)) (lf 16577781943) (lf 9150485864056349065240))) (node (node (node (lf 385055) (lf 105563585773596) (lf 385055) (lf 385055)) (node (lf 7449485359) (lf 14362001484) (lf 7449485359) (lf 7449485359)) (lf 53332287348761) (lf 3211569)) (node (node (lf 100615582834835) (lf 1080958476085723180) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957911) (lf 720650713075810312) (lf 101717107957911) (lf 101717107957911)) (lf 195719848542244) (lf 3457387)) (node (node (lf 12819095707) (lf 136351522422836) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421873) (lf 1071957876451164182) (lf 106115691421873) (lf 106115691421873)) (lf 132507192090831) (lf 16644137080)) (node (node (lf 1026919682631049378) (lf 136347495530554) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5436448843) (lf 936849889374634032) (lf 5436448843) (lf 5436448843)) (lf 17249018081) (lf 8486511163792654336024))))) (node (node (node (node (node (lf 155653) (lf 8486529178191163850776) (lf 155653) (lf 155653)) (node (lf 10847144907794593103878) (lf 15033172026) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436465223) (lf 891809489148756016) (lf 5436465223) (lf 5436465223)) (lf 1157561459784024256)) (node (node (lf 1302673) (lf 1035913683047907356) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 15033172044) (lf 7449600047) (lf 7449600047)) (lf 53332287234073) (lf 3391797)) (node (node (lf 6715326495144419672198) (lf 117659287601196) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 100617327796375) (lf 7305649318299359805448) (lf 100617327796375) (lf 100617327796375)) (lf 1941733) (lf 3482023)) (node (node (lf 1318945) (lf 1053942375476838454) (lf 1318945) (lf 1318945)) (node (lf 141300197744801) (lf 891795195497594902) (lf 141300197744801) (lf 141300197744801)) (lf 1080995317913796782) (lf 8486204919017992585240))) (node (node (node (lf 1597587) (lf 7895981168451274506268) (lf 1597587) (lf 1597587)) (node (lf 11879620745) (lf 109964048269376) (lf 11879620745) (lf 11879620745)) (node (lf 14966972615) (lf 111063023157322) (lf 14966972615) (lf 14966972615)) (lf 3195149)) (node (node (lf 3288473613) (lf 8855464061865049227292) (lf 3288473613) (lf 3288473613)) (node (lf 11216124835161333678096) (lf 125358687682646) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 12913153249393488019486) (lf 3408193)) (node (node (lf 88520954929289) (lf 8264961099116549947444) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416639129) (lf 1071957875511640072) (lf 12416639129) (lf 12416639129)) (lf 9076870067985174806694) (lf 117656804573195)) (node (node (lf 123708011454623) (lf 8855337975369133785142) (lf 123708011454623) (lf 123708011454623)) (node (lf 13624729795) (lf 936849888300892192) (lf 13624729795) (lf 13624729795)) (lf 141303419363537) (lf 7896017195049270280216))) (node (node (node (lf 40133852209157) (lf 7379517370382741323804) (lf 40133852209157) (lf 40133852209157)) (node (lf 129204361715875) (lf 8486529200181396406336) (lf 129204361715875) (lf 129204361715875)) (node (lf 123709085524113) (lf 999913472794493008) (lf 123709085524113) (lf 123709085524113)) (lf 3162395)) (node (node (lf 14027071633) (lf 8855247897879028072492) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 8634112179761805312100) (lf 1466419) (lf 1466419)) (lf 141302345490641) (lf 3211601)) (node (node (lf 1946378253) (lf 8855301945472603127860) (lf 1946378253) (lf 1946378253)) (node (lf 12953559213) (lf 720652912099065868) (lf 12953559213) (lf 12953559213)) (lf 1925227) (lf 1080963973643681803)) (node (node (lf 1335331) (lf 8486511180285328752694) (lf 1335331) (lf 1335331)) (node (lf 118211393151171) (lf 891802892078989348) (lf 118211393151171) (lf 118211393151171)) (lf 16510632114) (lf 7896071238244798824472))) (node (node (node (lf 1400971) (lf 1116978477548388380) (lf 1400971) (lf 1400971)) (node (lf 130303739076749) (lf 117661166649416) (lf 130303739076749) (lf 130303739076749)) (lf 103367511432038939215052822) (lf 3260711)) (node (node (lf 1286297) (lf 11543199788) (lf 1286297) (lf 1286297)) (node (lf 12416622771) (lf 828744803935240200) (lf 12416622771) (lf 12416622771)) (lf 15369789635) (lf 3375461)) (node (node (lf 2080595991) (lf 117659824472116) (lf 2080595991) (lf 2080595991)) (node (lf 864796144030826654) (lf 8191075027137100775446) (lf 864796144030826654) (lf 864796144030826654)) (lf 15906726117) (lf 1008923973335646294)) (node (node (lf 10773132750418740527108) (lf 12885426234) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13490512009) (lf 7674737338654227218470) (lf 13490512009) (lf 13490512009)) (lf 25233924214) (lf 1035911484024651800)))) (node (node (node (node (lf 155659) (lf 125354526933016) (lf 155659) (lf 155659)) (node (lf 12282290339) (lf 15301640250) (lf 12282290339) (lf 12282290339)) (node (lf 6375989323) (lf 1071953475720118320) (lf 6375989323) (lf 6375989323)) (lf 3350935)) (node (node (lf 1433739) (lf 8412679153700431380508) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 15301640268) (lf 11745452199) (lf 11745452199)) (lf 14966939803) (lf 3359031)) (node (node (lf 1253401) (lf 9150593961442522431532) (lf 1253401) (lf 1253401)) (node (lf 135801968320663) (lf 747672310840082440) (lf 135801968320663) (lf 135801968320663)) (lf 61029808136231) (lf 3375481)) (node (node (lf 53328528777241) (lf 7379562420672666271798) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197630113) (lf 999881586957287446) (lf 141300197630113) (lf 141300197630113)) (lf 1076488969238724782) (lf 85772107743256))) (node (node (node (lf 2483101701) (lf 8855211860285916020764) (lf 2483101701) (lf 2483101701)) (node (lf 1351817) (lf 1035933474257207360) (lf 1351817) (lf 1351817)) (node (lf 62127843434569) (lf 130854232637528) (lf 62127843434569) (lf 62127843434569)) (lf 3211535)) (node (node (lf 5435957257) (lf 9150620974244193681436) (lf 5435957257) (lf 5435957257)) (node (lf 12953460911) (lf 128657222615126) (lf 12953460911) (lf 12953460911)) (lf 123710025162959) (lf 3162439)) (node (node (lf 101715631349897) (lf 900818886352912436) (lf 101715631349897) (lf 101715631349897)) (node (lf 136902151184565) (lf 8191210127429340741640) (lf 136902151184565) (lf 136902151184565)) (lf 1974503) (lf 864774695634010119)) (node (node (lf 123705863938193) (lf 1026920777310109750) (lf 123705863938193) (lf 123705863938193)) (node (lf 1876169) (lf 936836689329520672) (lf 1876169) (lf 1876169)) (lf 17248952529) (lf 8855247886883911794712))) (node (node (node (lf 9740205143287027277830) (lf 8412535038512355262492) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1053936882281627786) (lf 8634112159970596012096) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 1080978823360086160) (lf 3440925)) (node (node (lf 1812127763) (lf 819749695282135084) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 128658162139236) (lf 3959873587) (lf 3959873587)) (lf 140752589668560) (lf 3178841)) (node (node (lf 88521223397517) (lf 8486403092794760036404) (lf 88521223397517) (lf 88521223397517)) (node (lf 12684992669) (lf 7674638245168773726220) (lf 12684992669) (lf 12684992669)) (lf 1630361895557480490) (lf 1008911876090232839)) (node (node (lf 11208532131) (lf 8486529194683838267446) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 828759099599880230) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8121147447) (lf 9150449835259330035736))) (node (node (node (lf 81000833945388945089052676) (lf 7896071240443822080028) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488486540) (lf 126457259802696) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 135254830145734) (lf 3195179)) (node (node (lf 30238247673875) (lf 105564659515436) (lf 30238247673875) (lf 30238247673875)) (node (lf 12685058213) (lf 8191029983444245594120) (lf 12685058213) (lf 12685058213)) (lf 15504007331) (lf 3506533)) (node (node (lf 6375596055) (lf 8486529193584326639668) (lf 6375596055) (lf 6375596055)) (node (lf 864796144030826654) (lf 7674593214670058078230) (lf 864796144030826654) (lf 864796144030826654)) (lf 15906676909) (lf 15033524320)) (node (node (lf 15369281699) (lf 13422362682) (lf 15369281699) (lf 15369281699)) (node (lf 12175202411205714526218) (lf 999890383050309670) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 17249018041) (lf 8265105198911463276568)))) (node (node (node (node (lf 548899) (lf 128653061865496) (lf 548899) (lf 548899)) (node (lf 8486322024707295297670) (lf 1117024657037197370) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449862223) (lf 999903583229689918) (lf 7449862223) (lf 7449862223)) (lf 3547567)) (node (node (lf 1695879) (lf 8412724189696705167388) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 1117021358502264908) (lf 16040583343) (lf 16040583343)) (lf 1654938) (lf 3391803)) (node (node (lf 48930482233353) (lf 8855464070661142249516) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076626847213796245654) (lf 7305703361494888349704) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 13208400238163494748198) (lf 3473785)) (node (node (lf 87045020344130017658339344) (lf 8412580088802280210486) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 9445602264933595480224) (lf 101165405241370) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 202317723713584) (lf 8264916047727113371672))) (node (node (node (lf 188423) (lf 7084360458003596869660) (lf 188423) (lf 188423)) (node (lf 828759099600830600) (lf 8412679173491640680512) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 62128917192777) (lf 8191246185913173721150) (lf 62128917192777) (lf 62128917192777)) (lf 3326223)) (node (node (lf 9731940489) (lf 128653330300956) (lf 9731940489) (lf 9731940489)) (node (lf 11879686289) (lf 8855464099248444571744) (lf 11879686289) (lf 11879686289)) (lf 1008928926440472734) (lf 3293511)) (node (node (lf 10404098780955983101962) (lf 1035926877187293236) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 136902151184537) (lf 8191246156226359771144) (lf 136902151184537) (lf 136902151184537)) (lf 16711983305) (lf 1116976279532273688)) (node (node (lf 123708011454617) (lf 12214435894) (lf 123708011454617) (lf 123708011454617)) (node (lf 56630151028807) (lf 828755800930730020) (lf 56630151028807) (lf 56630151028807)) (lf 974947) (lf 8264961083723387158552))) (node (node (node (lf 13490135177) (lf 100066027552796) (lf 13490135177) (lf 13490135177)) (node (lf 26941055131661) (lf 136352327729216) (lf 26941055131661) (lf 26941055131661)) (lf 1761367) (lf 3277089)) (node (node (lf 1269907) (lf 8486322023603420708908) (lf 1269907) (lf 1269907)) (node (lf 12282388643) (lf 131956831289446) (lf 12282388643) (lf 12282388643)) (lf 140752589553824) (lf 3162463)) (node (node (lf 12684894365) (lf 1008905279020564532) (lf 12684894365) (lf 12684894365)) (node (lf 35738356211759) (lf 101164465717260) (lf 35738356211759) (lf 35738356211759)) (lf 131407411962027) (lf 963880280480464968)) (node (node (lf 11476983971) (lf 8634112154473037873206) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 909828290939273254) (lf 44535120453641) (lf 44535120453641)) (lf 16712130775) (lf 8265042148516679974936))) (node (node (node (lf 85771571798154) (lf 8633941003393546321948) (lf 85771571798154) (lf 85771571798154)) (node (lf 3288719403) (lf 136352864600136) (lf 3288719403) (lf 3288719403)) (lf 1108007568553853078) (lf 3391789)) (node (node (lf 84023517438318590189256710) (lf 1008900880974053420) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512784544503578662) (lf 828750301493461000) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1876069) (lf 3457383)) (node (node (lf 12819112095) (lf 126455917625396) (lf 12819112095) (lf 12819112095)) (node (lf 175926223028272) (lf 936849887629803542) (lf 175926223028272) (lf 175926223028272)) (lf 62129856897071) (lf 15436177510)) (node (node (lf 15369347237) (lf 126450682921018) (lf 15369347237) (lf 15369347237)) (node (lf 15772278987) (lf 101166478983210) (lf 15772278987) (lf 15772278987)) (lf 1941693) (lf 9150548914451132366872)))) (node (node (node (node (lf 1204363) (lf 6715389547731715719196) (lf 1204363) (lf 1204363)) (node (lf 11879637129) (lf 8412616123096857378880) (lf 11879637129) (lf 11879637129)) (node (lf 16040730831) (lf 108863999901766) (lf 16040730831) (lf 16040730831)) (lf 3260681)) (node (node (lf 7600842271574581133446) (lf 9150593952646429409308) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62126769446957) (lf 16643981388) (lf 62126769446957) (lf 62126769446957)) (lf 191321466306588) (lf 3277119)) (node (node (lf 1261056276323049480) (lf 8855491092258906521644) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 136901614297269) (lf 891813890416492552) (lf 136901614297269) (lf 136901614297269)) (lf 16040911047) (lf 3219847)) (node (node (lf 106113677910173) (lf 105565330604086) (lf 106113677910173) (lf 106113677910173)) (node (lf 5033746499) (lf 747685504979615776) (lf 5033746499) (lf 5033746499)) (lf 132507192107185) (lf 94568200896536))) (node (node (node (lf 1237127) (lf 8412526031313100505116) (lf 1237127) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 8486511185782886891584) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709085573321) (lf 1071961172301512766) (lf 123709085573321) (lf 123709085573321)) (lf 3277079)) (node (node (lf 10805715081) (lf 810742496027377708) (lf 10805715081) (lf 10805715081)) (node (lf 12953460881) (lf 128657893703776) (lf 12953460881) (lf 12953460881)) (lf 53332689952801) (lf 3490121)) (node (node (lf 711654513434574986) (lf 7896071253637961613364) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1414164371814629418) (lf 999873890375893000) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 2040049) (lf 12080021515)) (node (node (lf 8265006124671624773784) (lf 8634040096878999814198) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 98531217785703672605851654) (lf 101166076330020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1666396739890462770) (lf 100065759117336))) (node (node (node (lf 352267) (lf 1008892084880883740) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 13422395464) (lf 97318390292645) (lf 97318390292645)) (lf 47834326425623) (lf 3309861)) (node (node (lf 12013756563) (lf 963864884029112364) (lf 12013756563) (lf 12013756563)) (node (lf 169328347856932) (lf 6493884492663606050824) (lf 169328347856932) (lf 169328347856932)) (lf 6778806339) (lf 3318163)) (node (node (lf 2214846491) (lf 1116991671688069172) (lf 2214846491) (lf 2214846491)) (node (lf 11732417495893667069982) (lf 1071933684510818316) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1071986469458493610) (lf 1117002667811340360)) (node (node (lf 15235113123) (lf 131953610063926) (lf 15235113123) (lf 15235113123)) (node (lf 1477224663142154248) (lf 1071957877524906022) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 16577650871) (lf 109961363914776))) (node (node (node (lf 647199) (lf 900805692481929244) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 1026943867054456908) (lf 3154468903) (lf 3154468903)) (lf 66526426882121) (lf 3244337)) (node (node (lf 100615985504407) (lf 1116987273641558060) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091735) (lf 8191075019440519381000) (lf 105015777091735) (lf 105015777091735)) (lf 195719848542244) (lf 3285391)) (node (node (lf 14966579355) (lf 900819985864540214) (lf 14966579355) (lf 14966579355)) (node (lf 106115691421857) (lf 7305766419586253045782) (lf 106115691421857) (lf 106115691421857)) (lf 132507192090799) (lf 6346382606463792283672)) (node (node (lf 1368103) (lf 622650) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 101166881636400) (lf 44535388921869) (lf 44535388921869)) (lf 17249018049) (lf 8634085116382599184408))))) (node (node (node (node (node (lf 286725) (lf 8634103130781108699160) (lf 286725) (lf 286725)) (node (lf 10847144912193109417990) (lf 1035953265466703930) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6376005711) (lf 8191246178216592326704) (lf 6376005711) (lf 6376005711)) (lf 3187075)) (node (node (lf 1433745) (lf 1080949679992700956) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 1035953265466703948) (lf 11879702699) (lf 11879702699)) (lf 66526963769369) (lf 3424565)) (node (node (lf 7895918115861830975622) (lf 8486511174787770613804) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015642742935) (lf 738665111585325064) (lf 105015642742935) (lf 105015642742935)) (lf 1876133) (lf 3506545)) (node (node (lf 35736342749213) (lf 1080963973643714614) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557171361) (lf 8191246163922941165590) (lf 106115557171361) (lf 106115557171361)) (lf 8855513644349823500462) (lf 8633778871607937433624))) (node (node (node (lf 1597603) (lf 8412490002516081475612) (lf 1597603) (lf 1597603)) (node (lf 1450149) (lf 963875879145537600) (lf 1450149) (lf 1450149)) (node (lf 16040714439) (lf 114361558040656) (lf 16040714439) (lf 16040714439)) (lf 3244301)) (node (node (lf 5435957261) (lf 125354795368476) (lf 5435957261) (lf 5435957261)) (node (lf 11879702701) (lf 8634112172065223917654) (lf 11879702701) (lf 11879702701)) (lf 15101321431) (lf 3440961)) (node (node (lf 10805780617) (lf 8412535051706494795828) (lf 10805780617) (lf 10805780617)) (node (lf 16711622839) (lf 7305766411889671651336) (lf 16711622839) (lf 16711622839)) (lf 16175128805) (lf 123154362793995)) (node (node (lf 106113677893785) (lf 109963377180726) (lf 106113677893785) (lf 106113677893785)) (node (lf 15235375299) (lf 101165807894560) (lf 15235375299) (lf 15235375299)) (lf 141303419363505) (lf 8264952076524132401176))) (node (node (node (lf 9739988966106397196292) (lf 819740899189112860) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 783720904639398026) (lf 8634103152771341254720) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 132506252353681) (lf 1071971067906162768) (lf 132506252353681) (lf 132506252353681)) (lf 3195163)) (node (node (lf 14027202705) (lf 98967589650476) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 8855473108646722584676) (lf 3691421747) (lf 3691421747)) (lf 123710025113761) (lf 3244369)) (node (node (lf 2214830093) (lf 105565196386356) (lf 2214830093) (lf 2214830093)) (node (lf 12953559197) (lf 828753600296828940) (lf 12953559197) (lf 12953559197)) (lf 61030076604459) (lf 475147)) (node (node (lf 2617548835) (lf 8855446061760190873654) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 936838888352776228) (lf 127008023044291) (lf 127008023044291)) (lf 2023543) (lf 8265006119719660945432))) (node (node (node (lf 1663115) (lf 10469457948) (lf 1663115) (lf 1663115)) (node (lf 6936768500368374268044) (lf 9150593976835685220424) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 135804653068487) (lf 3309863)) (node (node (lf 1482905) (lf 7379562415175108132908) (lf 1482905) (lf 1482905)) (node (lf 12685058227) (lf 7305586267904576503816) (lf 12685058227) (lf 12685058227)) (lf 15369789603) (lf 3391845)) (node (node (lf 4228112411) (lf 8412724202890844700724) (lf 4228112411) (lf 4228112411)) (node (lf 105565935550638) (lf 8781370837496880168982) (lf 105565935550638) (lf 105565935550638)) (lf 15906726061) (lf 1117010364392734806)) (node (node (lf 10773348923200854310916) (lf 109956263641146) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1712329) (lf 891803991590617126) (lf 1712329) (lf 1712329)) (lf 206716307161176) (lf 1053925882802569240)))) (node (node (node (node (lf 548875) (lf 8634112137980363456536) (lf 548875) (lf 548875)) (node (lf 15503515811) (lf 1053968763756265530) (lf 15503515811) (lf 15503515811)) (node (lf 7449731147) (lf 891817192172601406) (lf 7449731147) (lf 7449731147)) (lf 3449251)) (node (node (lf 1695883) (lf 8855401011470265925660) (lf 1695883) (lf 1695883)) (node (lf 12819226795) (lf 1080990361923141708) (lf 12819226795) (lf 12819226795)) (lf 1818826) (lf 3408183)) (node (node (lf 18143619768329) (lf 123156845821996) (lf 18143619768329) (lf 18143619768329)) (node (lf 7010591510958326464662) (lf 8191102041038283653128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 65427854647335) (lf 3408249)) (node (node (lf 53330676293661) (lf 864791189114060854) (lf 53330676293661) (lf 53330676293661)) (node (lf 7121298999747529801888) (lf 1071939182068957206) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1974385) (lf 6715389545532692463640))) (node (node (node (lf 2483134469) (lf 9150359765465805717532) (lf 2483134469) (lf 2483134469)) (node (lf 1515697) (lf 1080969471202000960) (lf 1515697) (lf 1515697)) (node (lf 53331750395977) (lf 1071978769453793374) (lf 53331750395977) (lf 53331750395977)) (lf 3244303)) (node (node (lf 3288604689) (lf 126454307012636) (lf 3288604689) (lf 3288604689)) (node (lf 16174686383) (lf 131955757547606) (lf 16174686383) (lf 16174686383)) (lf 123710025162911) (lf 3211591)) (node (node (lf 828750302635278472) (lf 98961147248692) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622837) (lf 8781505937789120135176) (lf 16711622837) (lf 16711622837)) (lf 2040039) (lf 900803497418096664)) (node (node (lf 123708011454621) (lf 1035927976699068470) (lf 123708011454621) (lf 123708011454621)) (node (lf 15302459586) (lf 999887084515426336) (lf 15302459586) (lf 15302459586)) (lf 16174948529) (lf 9150395792063801491480))) (node (node (node (lf 10268844169) (lf 8486322014807327686684) (lf 10268844169) (lf 10268844169)) (node (lf 1053937981793255562) (lf 126456722931776) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 1080987069898670224) (lf 3178785)) (node (node (lf 3422740499) (lf 7896026213243641315372) (lf 3422740499) (lf 3422740499)) (node (lf 12282405043) (lf 131956697071716) (lf 12282405043) (lf 12282405043)) (lf 123709957996704) (lf 3227993)) (node (node (lf 10537361549) (lf 8855337974269622157364) (lf 10537361549) (lf 10537361549)) (node (lf 864795044384964764) (lf 792710506137124876) (lf 864795044384964764) (lf 864795044384964764)) (lf 131407546245347) (lf 1008911876090232843)) (node (node (lf 11476967587) (lf 8634103147273783115830) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489772093574) (lf 792724799788285990) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 7986798679) (lf 105563317338136))) (node (node (node (lf 81000834017446539126980612) (lf 8265006121918684200988) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 128656283091016) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 122060220711062) (lf 3244331)) (node (node (lf 30238650343447) (lf 900814488574951468) (lf 30238650343447) (lf 30238650343447)) (node (lf 846777897163571364) (lf 8781325793804024987656) (lf 846777897163571364) (lf 846777897163571364)) (lf 15772442819) (lf 3539301)) (node (node (lf 6375858207) (lf 125356405981236) (lf 6375858207) (lf 6375858207)) (node (lf 105015575691422) (lf 792716003695263766) (lf 105015575691422) (lf 105015575691422)) (lf 1080994218402152620) (lf 15301927012)) (node (node (lf 125905692565667) (lf 117653516156986) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291179273090748661770) (lf 1071947978161979430) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 140754200477880) (lf 8412679151501408124952)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150666008041444212760) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879637157) (lf 16107044922) (lf 11879637157) (lf 11879637157)) (node (lf 14027448523) (lf 1071961177267748926) (lf 14027448523) (lf 14027448523)) (lf 3178761)) (node (node (lf 1433759) (lf 8486511165991677591580) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 15704342604) (lf 1450033) (lf 1450033)) (lf 794701) (lf 3440955)) (node (node (lf 1261056276323049494) (lf 125355869110316) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 9076653869361651826838) (lf 7674638242969750470664) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16040911075) (lf 3506553)) (node (node (lf 87046200935750735069642768) (lf 8486367065097252634678) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9445602264933327044768) (lf 855768597501820954) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 202317723467824) (lf 8412490000317058220056))) (node (node (node (lf 319495) (lf 7379508363183486566428) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 8634040102376557953088) (lf 1400875) (lf 1400875)) (node (lf 101553310987325458780586000) (lf 936853182003937342) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3162391)) (node (node (lf 10805715085) (lf 131951865233436) (lf 10805715085) (lf 10805715085)) (node (lf 16174686381) (lf 9150612004428334268512) (lf 16174686381) (lf 16174686381)) (lf 1843297) (lf 3342663)) (node (node (lf 10671595675) (lf 12080070708) (lf 10671595675) (lf 10671595675)) (node (lf 16711622809) (lf 909801897425715208) (lf 16711622809) (lf 16711622809)) (lf 2040037) (lf 10201653272)) (node (node (lf 123708011454609) (lf 8265105215404137693238) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630687899719) (lf 855785095276511268) (lf 56630687899719) (lf 56630687899719)) (lf 974899) (lf 8412535036313332006936))) (node (node (node (lf 900803498022609030) (lf 900805692213379100) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 24741897609229) (lf 1008916274136842312) (lf 24741897609229) (lf 24741897609229)) (lf 52232775721031) (lf 3326241)) (node (node (lf 1466515) (lf 8855256905078282829868) (lf 1466515) (lf 1466515)) (node (lf 12282388627) (lf 136354877866086) (lf 12282388627) (lf 12282388627)) (lf 1859683) (lf 3211615)) (node (node (lf 12684861581) (lf 1026919677798481972) (lf 12684861581) (lf 12684861581)) (node (lf 35738356211743) (lf 855760900920426508) (lf 35738356211743) (lf 35738356211743)) (lf 131407411765419) (lf 1008916274136809479)) (node (node (lf 12013854883) (lf 126456051843126) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964745) (lf 936849888703545382) (lf 48933166964745) (lf 48933166964745)) (lf 16712130743) (lf 8486403077401597247512))) (node (node (node (lf 94567664820362) (lf 8855301932278463594524) (lf 94567664820362) (lf 94567664820362)) (node (lf 3288719399) (lf 1008923970718318668) (lf 3288719399) (lf 3288719399)) (lf 53332287348809) (lf 3440941)) (node (node (lf 84023517546408279848181766) (lf 1026915279751970860) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11437512784544503578646) (lf 7305631303900850290696) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 23891583074) (lf 3391851)) (node (node (lf 14966595743) (lf 128654940913716) (lf 14966595743) (lf 14966595743)) (node (lf 175926223028256) (lf 101165136805910) (lf 175926223028256) (lf 175926223028256)) (lf 61030076833871) (lf 16107233392)) (node (node (lf 15369412773) (lf 128649974612026) (lf 15369412773) (lf 15369412773)) (node (lf 15772246211) (lf 855785096081817648) (lf 15772246211) (lf 15772246211)) (lf 17181802684) (lf 117657945423896)))) (node (node (node (node (lf 1335435) (lf 774704901707366428) (lf 1335435) (lf 1335435)) (node (lf 1450151) (lf 8486403099391829803072) (lf 1450151) (lf 1450151)) (node (lf 13893198023) (lf 999907981276201030) (lf 13893198023) (lf 13893198023)) (lf 3293449)) (node (node (lf 1187857) (lf 123155772080156) (lf 1187857) (lf 1187857)) (node (lf 62126769446929) (lf 8486511197877514797142) (lf 62126769446929) (lf 62126769446929)) (lf 1826911) (lf 3309887)) (node (node (lf 10805780631) (lf 128654404042796) (lf 10805780631) (lf 10805780631)) (node (lf 12953526455) (lf 936849886690279432) (lf 12953526455) (lf 12953526455)) (lf 16040911015) (lf 3416479)) (node (node (lf 123705863954589) (lf 900819986133090358) (lf 123705863954589) (lf 123705863954589)) (node (lf 1630403) (lf 792721501253402656) (lf 1630403) (lf 1630403)) (lf 17248952559) (lf 6715425574329711493144))) (node (node (node (lf 1368199) (lf 8486313007608072929308) (lf 1368199) (lf 1368199)) (node (lf 96218878664867) (lf 8634085138372831739968) (lf 96218878664867) (lf 96218878664867)) (node (lf 132505178595529) (lf 936857580050448454) (lf 132505178595529) (lf 132505178595529)) (lf 3293463)) (node (node (lf 11879456905) (lf 7896017206044386557996) (lf 11879456905) (lf 11879456905)) (node (lf 16174817457) (lf 9150666047623862812768) (lf 16174817457) (lf 16174817457)) (lf 6510223393) (lf 3162443)) (node (node (lf 1286173) (lf 8265006135112823734324) (lf 1286173) (lf 1286173)) (node (lf 1414164371814629402) (lf 1071931485487562760) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1974473) (lf 963870384875814966)) (node (node (lf 8265006124671624773776) (lf 8855401025763917086774) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217821735768226848774) (lf 855774095059959844) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2023651) (lf 83567984459800))) (node (node (node (lf 614411) (lf 1026906483658801180) (lf 614411) (lf 614411)) (node (lf 103915460059301) (lf 8265105225299742343240) (lf 103915460059301) (lf 103915460059301)) (lf 52232641372183) (lf 3162407)) (node (node (lf 1253523) (lf 1026915279751823404) (lf 1253523) (lf 1253523)) (node (lf 20669964338) (lf 7010393326728413020168) (lf 20669964338) (lf 20669964338)) (lf 7181492323) (lf 3342687)) (node (node (lf 2214846487) (lf 12080218164) (lf 2214846487) (lf 2214846487)) (node (lf 11732412989545260630046) (lf 6493974572352735019030) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1062978719843958954) (lf 13422878792)) (node (node (lf 8338730055520019054755) (lf 136351656640566) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1477229061188665352) (lf 7674701309857208188966) (lf 1477229061188665352) (lf 1477229061188665352)) (lf 1117028512710705334) (lf 963853888912982040))) (node (node (node (lf 81605370723245044590002182) (lf 8265042150715703230492) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 1035951066443415628) (lf 4228243499) (lf 4228243499)) (lf 48934106505241) (lf 3260721)) (node (node (lf 118209782161559) (lf 11543347244) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107859607) (lf 8781370829800298774536) (lf 101717107859607) (lf 101717107859607)) (lf 23891583012) (lf 3408241)) (node (node (lf 12819095703) (lf 100060658876470) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389089) (lf 855766398478565398) (lf 106115691389089) (lf 106115691389089)) (lf 131407411994831) (lf 7379400274593406222360)) (node (node (lf 56628540137507) (lf 1026938369496236090) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436448781) (lf 855780692129726512) (lf 5436448781) (lf 5436448781)) (lf 17248952545) (lf 8855446045267516456984))))))
set_option maxRecDepth 524288 in
private def p22624 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x122099c05b0265080e01b820280df0164037423d80ba08f209ac05b02690ef601c83bc80d7016403543ef80be0fba1ddc03907750efe01c83be841300dc1044207806e081a07ac03501e903de01a80f687db017c1f643f180be0fc2036c05900d91b7e38986e88ceb1c7c33a46cf8e161b3a32dc70b0cb51afe38d8d0c8d571c6c35f46a98d561aa2345c6ab0d151b7637186e08d7b1b8c35e46db8e0a1bea369c7050de91aee38286ba8da31c14375435b8e420d6a364c7210de11a8635086de8cbb1a8436446598dba197232ac6fd0db5182637e86d08b7b1bf432a40178e3a005a24ec71d0cb10d6e38485bc86771b4c24e40178c12005a0cac0a90066065213fc33b02ce09fc1ad4cd3819a00d46694d398baa17ba229c06508a5097e032825e98e30314638407980c201e21fcc06707f1085601f8214849f0194127424780ca091a124c0650491092e032824a98b3019462c424d80ca09321e5c0410795041601e8104821700f408540578076015a084c03d0211041e01e8106827b018c09e43cd80820f321e7c041079d0f2602083c898eb0e9463a4c4f807e313a69bc15300e934d608a8196832b06540234cc382e600f408f8cc2809b13041ec804c9a6713bc0144d318c0a17da697c0b519a901d603080b700e91a7e062844c872f1b7434f438f872e17cc1c746458e361912696c059014a0964017806a9a5705cc04e4c99878611ca03fc07f0b223262694c259014a32c2102c037040918c6318807e9a4f02d466d4d25818e348e20d809c9a430ab404e4d1f8d5a185a659c033196534761f3844c8c5b01fc31686c18e3a1b0231dc07f0c7603d268dc30706dd01360268d1999de066a008c2f30021345e015806e99670a946428cb29a27100c019839d1a2534560198d1387aa0ef232fc65f00d518d631a807e8c5701fc315871b0c2e012a688c033021e03d2635c4bd18d5343e30d86c69a1b18ac03f4c9999320a92685ccb70409199e01986669a1302a4660c0330099199e01680468c7f043c0548277002103ce25e843a802300cc07986dd0cce080c0088007198103ce019861f0c7e03ca34ec6fd0d39331e03f8cc70335333600b807f199a1822339c6dd0ce5341e0e7826c8d6f1a8435b465f8cbe01fa682c62d00fd31ae03f843b18d618aa681c6a706f1065667781949a03186c3134cff85120daa11dc05d04751a5638f86948c531b24350862880e7018405c826300e533f60da84d48d4f1c44353460b8c161b22388c7130e2118ce319807e99f70b2416f4cf9842e0c42651cca305b933de16482dc99eb05ec1b74cf38732336605b8cd899e3107404e4ced859233b2335c71b0cd5198e385866299df194c30dc70b0c3503e601a807f0c7603e2676c2dd0d260cfa675c09906dd338665185e48cdb19b467082a299d30b24652cca50bc9189638e8624995f32bc1514ce580ba00dc0e58ce5047a198466ec71d0cd91ad60d7839880ef018405d80768cbf18ac38d86228c1b0184039460b80fe183431a46078cbe199c303860b0c2e1ad466e462f8c5e01fa66eccdd00951ac638586b099cf199c36e86b499cb072c10240f3808e00140794ce380d60a843128ce18e3a19ea66fc067082e027231dc63b0e1618ba340c60b0d01337600483bc99b7018403b4cd980c2054c03946378e3618da645c035005a02a4087804700fe322c30b46498dfa192266bc3e1075d33560308074997b32f432f4cd382ca03ca668c2930629333e38d865e8c8f1c7432346ad8e361ab2666c71d0c59332e144838106d533263278196998f322c3274cc586de0a241cc4cc381a6041231ec63d0dfa1992660c0f3008e32fe31b8cbd8e36185a65ac065196932ee3058666997306bc26946f78e3e1bda65bc66700fe182c3194cb5851e092a659c1cb040532c61508caf80fe326633c8c8b8e3618aa381c0850d23021c1b746118c221c0a1b4c1f719150d9e1b4809706cd185630a86908d27326434941d783ae07642e24cad809e04ba655c0ff0629325664a869299530b24653c5e7194b0b7c651c70f0d0b1c7c342460f8e22183c35383749943060c1b5809b0969327e2eb85fd064617ba64ecc790051326e1bb82f70d471a8c346c7210d1932663908682992f0b1c16f464381e20bda309c6130c853256390870c9927111c26a46cb835e1352343c7210d95193632682c18e261a1a158c2c105620272648c5990bed323e011802509e5114e147824688931124044845284bf073c12f8246991b0ba406b80ea99170cac644c34305dd321e08f80d301d5321632f871b0cf11a6e38d869a99070d142fb4c81811202640dd4c7f807602f4093805698fb1bf431e45218796146429085c498f7023c04a802898f307440e985c498ef17642378041083e0f2a63ac041083e0f22639c42901391b5605e8173024a06ea0e1c71b0da906f60e18085037931c6263841b08a131be04b81be98db0e2406182c298d71c6c3614c698516162a633c4cb0bed319626285f698c711c423785d918c3106402083e1073e0f2a62fc03b01820fa402b4c5d869a17da62dc3470bed31660ea824698af1c3c373c71f0dcd10f621e844501390ca62fd83290bdd31562e685e698a70a742cb4c51859a0d4c19e4c4f83aa0a3410a4c4d88ee10bc624425b853a096a625c431086a2a0a624c3b707b5) (ReplayFast.packedGroup 6 0x1cce23d847f0eb11cbe399872f08ee1cc2395ce51066600fc3a58bed007a2e343b483351ca2024c04880830e7e07045d7810f064e1cac179836d18751d2e3b48e5115da2bf419b8335007a01045c383d70122020c0e08b650a821d2a57ec3331ca12bb672883330ed2116c19a81131ca21cfc1938041012200fc5f480930e560bcc1b68c348e7f0cdc7284335808200f401d8b3d15da116c59a4323807a00ec576833506461cc439f8111165a0dfc57e4769807a010423787689ca300ec7278b231c9e00f4020846f1856307c5bc83d708b615043aa4e4f812a0244020803d096a17542394e4d964204445724e4b8122020c724c1c1068e06ea723c0950106112a596c03d00762bb41798b2c985f307c2868c2e8e971d6439781930e95383e04a80831c1d391630e86b307aa0eec00480489c8709dc37e46078c0e081264dc16502ce326a351c6a306ed39060e38e3f8506081268ac4371a2a1b1a71ec0b500ad38ee63d83ca884f109c1e54d1b8526346a1afc16f050a0d7a71cc03502da18ca71bc3a70b8938d604180811c670e840144e31823e041a104c27d041138be0c98e2d9b2a17a2715c1511b7138a62e285538846154c1d383f89c4f1c3c712c6e709ed388e2ee85c49907180c6414e218bae0c9c2f74e1f8b720b8270ec4db09ed328e2ee84708b6b387436884f90b6a16e465185e49c3b1a2438a8e1b85c216dc2f24e19898e35d4248425f89c6353412f85589c2f177423646f99b5a0b7a2a4c4db0df2152270ac57309be15226abc06700ca355a36fc6df0e0136be6d786ee83f30184032856d03f209ba709c1f304cd2d2e12c8b4a9c2310c42c9449380ce018c2494e0f8b421142706c1b50731382e02a812e9c1315a42fb4e078abe15842b1858a9c0b1c3c701c68519f5380667b84f91bff1b4434446db868a018403282bb0db5190e1a3806100c6190a64cc5d9193137f634282de9bf7007407547438b9a17243a14df98e1e1a1467b4643835e05622e9c5d30c85145e28b85c497530d245d44df78c22164a36dc56b04d91a6611c83410a961b6c34c4ba983e609ba30ac5cd05ee179c30a8718972f2e5c5d4814116ad1b8e01580491a021b8a6fac06100c605626dfc3451b7d37ce0338063092937c62ea85fd0bdd37be07f847108e637b62128d6c9bd7076c0ee85c49bd3017413a86329bcf01dc1a68cd49adb0e7c6b64de5819a18ea206c05f081a1afa6f1c1c703c9378608980f69bbf05d404e4ddd818605dc04e4ddb850e09746ecc1cf048d375e27f8dd598ae17926e6c03d1b9913f626d84fc9ba736342a54dd18b2a184438a4dcf9b2a31526bfcd7f07753736020846e8cdb151c3364bcb80560ff4036462384f62f2a099c165019a04ca1f8c40f0a8e029c1fe806d0c461aac1f84dcb80ca0a3c04e463b806a18ea6e4c4eb1b8f176c2e24dc584ea0724129823c9b8705e406c810a9b6b107c6da431d8bae0c742f74dc19b820e626d9c1b51b65370614484d49b7f0acc1cc4dbd83e60bba6ddc5fd0bed36e606a813c84bf0a4412f4db78ac617da6dac3a5079536ce26a84d107320a241c946f989ee1b7c37c4db18bf217da6d7c68b05b936b62dc84f69b5717741894da98c0613326d3c5ff0bed36962ff844309a9368e1a185f68d2f1a5c1608cfa9b43138c2ac4d9f835e0e4a6cec5dd01fe11c26cdc601057e0e626ccc28f06d5139627384e50051365e6c984d29b2b1a9c1bb4d93835a067c04e4d9185920d02124c1cf0491363e02f805d1b11363638886f89b170acc1c84d8989b6153267ac28f19e9361e03080b70139361605d8cd48d5f18943574b4d815a02840558b4c877b0ef468f804a9b0705dc0628d229b0313a42ac4d7f9a3e01226bec4b1091d35ee0bc80d9027919460358651032d037606e813c9af3048c0824d77894e123a6bac0d502e2052c09e4d47873e11a46a34d4d8aca3532336c253039219b2699c4f11a6535ce27985c49ae30d2c1774d63864a0d9265ec38d071217da34ec1531ac509fe34e827e8ccf071c3338cbd040535be16782ee9adb0f8c1e54d6b880e1afa6b4c03d02fe02726b3c181020935960ba83649ac7047c0dc4d2b807a34aa6b0c5b10b5617da6afc4d909f93576050802b008d356e04d844a85130a240c18d2498e7060c6394d598b1616246abc4e90abd355626084368af715ec04e4d5381a6042a328c6250ca135462148d0a9a9f0c2c18185c498e70a546394d4d89c6157a6a5c5630abd35261ec84c1198233be67781969a8f10941e44d4588320f226a1c4c1032d350620c844a8b5b16b42d485f69a7f021c042836a9a7b009c1d74cc98d7e332269dc02303f534a617883649a2f31e40fd4d158c36012a688c4271a1b0e7c1e54d0b852a162a673c56704d109ae069810484cf09ac2fa82668cdb09d4336823c99cb0a541b54ce3873e0eba659c56704d9322e06281ba98ef0e8c2e2472182d21afa38fc29506d91c7613b8709814a00bc12c87088e3703142254713820e0c5e2ee8310861f0c3c2e083168e17081c67383bc809b00cc026470980b2338a382c0591a511bf601b8d0a8a43010429046fb84ee32ca303c0390c0d1bd60af8c8a8de331dc23840f3880e03ca375c15f1a2118fe0af863e8dd3101468a46e380b2345a370c27d19c9012e019804a808f00cc02340498066)) (q (ReplayFast.packedGroup 6 0xf401d80950dba033c00b8041082200c458c8b3915d62c34059827708be1c941158e39160e32ec0e3820305e20bcc59580150126133200ac091010600540948b2c8063010424f8dcd07a200ec1e9845700621cbc3b28129085900c66e680308083010401d849f1b9a00f45988b3315ce12e422c87650063133426785ed02521d9c2448730802f033c24f8dcd008200f400b803107b22e0c08984590e620cdc0948767099e120c3b240318082081424f803d187e30145c280ad080e09dc0b6822b032a00b4018850b175612f439386f4806302440418041006213342678603025206e409f815316b2016412c865e802f033c24f8dcd007e00f420883d707aa2fac5c48c09045605b422f80ab01a22f1c392810d008a071c7078e43099a0ecc2f680168127024c048860306d90346208803102da117c39280ab04ee1afc31d8617000a011a04ac01101a2025411780ce885b12ec57c40958be6127c1e88095010616bc2288e1909a10346008849f1b9a0f4404a8083008200f401d822f019e131458e8ae516423584228842d18ce04bc0688af4898b033c24f8dcd07a202540418041007a00ec2d78451098a30745b9845902261cc42168c67025d1316067849f1b9a0f4401e803b07ae2ddc22f842d18ce04bc6668730819f010439d80cf07ae03b61ea8c26819f307400cc3d91835005624f8dcd007a00ec57d8b3915d612f422f8764802303b426283d707aa033c00880150dba309c00c84d48dfb072c37e471f83c60b8c333cdff09fd005600883d100360052262c0cf01da00441e8804100361b7426283d90eaa306a262c04107a2006c3aa8c1c885b02540418b0b089901f62ee8dee80230104008842d00fa199c262822f180d199e020822f18060f64602442d87aa0f5c21684c50e3e309a216cc2b045e302a008c5ff07a20254041803f00220f541eb842d0cce113462246678c06024c048803d099213145d68b890c7e0bc4179836d186d10b65f684c517d50046020803f00fa00445f484c5040901f660e8c1f07b2131460d401180fa09dc21680ab008200441158bc48023044c1ec866702d60042333c60301260244020872306da0c9439b407d84ee10b4055860301260244020807d0e521dac08983d90cce0bc4179836d0e451ca613b87290de910b6020803d170a2e1c1ec84c5170501f613b80ab0c0601f421687610ea21d4a3b0c6030126024402087610ed6044c00886671a521c8a3b5cc4109922eaa3b0c041007a2d8c2648b868ea309dc055860301260244020803d06e61c8c1b682f10c7e199c08a8b848e4730c42628c34885b17fc216877681db033c1e88041007a00ec07686dd0e761dac599820516622b9c1158b05038e1d8430185ff099208bc57b8b15022202c439b8add06e61c8c216875095bb00ec02080930122358c593476b8e7600ec07683d100361dac59c840504562c1c3aa803f00762c340e3803d15d6024c04880310c0613241178afb1632057c05882770e462cac1b682f10406198c394862e8e4709dc0af803105e60dcc1018723196d1dae39d803b01da0f4401e83d315d21d8430184c9045e2be458b81110e6e024c048803b0ea60dcc192836d16511d8600d875589aa006400ac0150bed0066094801905d60554075473b808200ec58e8b2107a62c7a39ac49d0cf51cae12c8cae8dbb020c1e88095089a006c5b246b38ad617da287c5cd066b338464b432384aa0964580425795ba2c0c12b8b1081db0f4404a8083008200ec59e8b23166a0f4c59d80ed0bfe1132076c03b00822cd459e83d316760cd46e6803f161e0f4404a809101061344094873109121d9c19181b902aa03b2067c0cf0ed5142e0488083008204a40dd81c1027e054c1b8871d16b1130e3878685192d0816020803f17ce1d545f24195978a0f645e140ed8b5a1132068c11108b61cc2006c6b30d6231f4317800d01e9033e25b81950e561d8439d83d10076391c59c401784ee00c468286331c86005c65d850f0a16033c068820306b603b438685e30e6906565c6876107a2310c1eb8de50bd21c5c38c86dd0d52130c24c822b012a020c22580a9007e00f45c48beb178e043c0af802d038e011c0ca861706e2333c10283750502004238fc22f1811081601f8beb007a2e2413b863f040a0bc438f4e0f807e2fac13b803d17120244041810d021e2eb40dd81c1027e054c1b8870916b53796395877898871cac621873b8906121439a80e509321cea621cb8d0ec20f4439580950106010461f84511c1e16bc6218c051bca393c5d581291c9616b2727c041007e2f9c0558283007a2e140498091021e057c31f873500220bc41988365186537962f48baf8e2a1aec1ed4b8d8ec20f4404a8083175e01043b083d1012a020c1eb8b8c999b2ddc0878ba6975f112c6134b8d8896306a3b0c42f086a0f4400d876116cb14cc1d744618b7616dc2304b2d86fe0702585c01b0ad20eba316c62d07d92bf61ce83ec95db05946f2476989b213da1dece050bd10aee0f184fe802b14141d74007802a001c1de40ef868a0aec1cc40ed81de03b466646af8d5e01b23acc56d0bed1d56020803f00760f4c1ec8b0a8e9737fc27b473f9b5e357a38fc091008200f45c48c3f05e6143461b871f188d1cae727872a8e6702540488041007a11cc25a472f8e5e1ccc3b284850ea9) (q (ReplayFast.packedGroup 6 0x3601a800c8dd7043c39883d518fa1bac00980051afd0ae602d8aec85530ae4154809c9b7b0d246de4ecd818201542264ecb8ae2164a718c3490bed0ac61588e310bea16ca6cacd950bc93b264288ec7893626c2762c28b1bb92b760388adc9d872ff45de8b550e3a2f62760c1011d7f11cc74c84709d7b040418a40fb81f60c5275dc347035e366a75cc0fd025d0c4e2e185bf06253ade27381ed1d6b08340ef4eb38bba03fc2394eb183060daa757c48f092a35f40be809c9d2f039469a4777810e1dda734cdf31d2200a25f8ce9714a916162c28e68855709bc13882ab049d2ed6253849096972fc45a58bb49d5b2fd45fe825516a938ce0338e329d573a1c7114ea9883612d2753c35312553a9609c8490850f0a1c1254ea3850e0a2c2ad4dd3850e091a5fbc0851ba505e60bc810696a32fdc5a88259176d3a860bc80d902093a7e147824e9d3b0c54188817f020d168e27185a29af335e424a4e9b852a163274cc42507953a5e50c835313bd3a561678e228e271c4c1874e9182723a44749cdbb09293a46247849107f204e463d4e8f826e124231fcb7716422ff45ec863f174d297e2ed8e870b891f4e3e98a5e9d1b157c2be82469d170b4416980289d0f0b547434e89830204ba2d1c5a30ab53a1e16b80289d0b106c2254e83829e125239bc1150e6d3a0660884c1174139fe2ee82d70b8939f62ee8caa9cf703fc1874e798862312273bcc1317fa0dcc5d34e7586a61f0a739c5df0b8939c609b84949cdf035c2e24e6d811202640e04e6b85ae0c42733c1770969168e27185670abe108c1a681f504d2168c7334e698b922aa2733c34d04d214ac6344e6580e209b2731c5671905204e23f88129cc3258c23e894e9cbf2abc23e8a729cbb289423e8a389c1703fc1928e0a9cb710ac0c284d49cb31b9c70e46678cce23c424487928ccf11f4240879085bb199c16e4e5788e6359c236499993321f2c0788a369cab015c11a4e53873e0f32728c32b1b35393e301856f1b45392e0788b769c8f389c177476b8ae61daa722c3270db938fe24b89569c6318041588398898b13ac2624e2f8902200a601c601180512fe14e8c53097e0de2713c1eb0051383e1988d9a98af315c2f44df78166164413d8cae9bdf178c62bcc5709f9195631886550941379e35e86ec9b430a746d0454b89b6152a320c6850c81379653e84949bc731dc1d74dd5811212d26e9c0990895373614e85949b8f17c41cc4dbb88420fe26d0c19306f136462708dc69b1b374c2f24c639986318a6bcc4210969358e2e685c913ad1e8e24187a29a9312244a54d4589be15cc2a547d3890e11e424187d29a6b020404581c11be9297e69a84810912297a69ac7d508fa1fb2694c4e703bd346e2f385cd0b96264268ac43518a5340e14e8374936f172c2e689b699df108465b4ccd892e2a7265bc3a107f1316638a84311bed1b7e15d86df18a5311606789189887078c6eb82bb0b6e36ba620c5db09da1712541cc570bc529f61d083ae85970b2c16f48958bb21712444c8951112125c44e4895893612645414883912a125c24c8882945329f4514849b10dd29f624b849910d5225653e849b112925564aa8a850936227a4aac4970932222a41dcab9092e2a3241cc83912aa126c41d4839892e126441c483d92ae126c41e4c0b9baa3872603c8d9120a03c43ce45d1876e11f42f387150da614421adc2c70ba20d6a601c2bf07212fb66ff82e297d3176c18a4be5812e06e25e2c2bf08712f0e2ec83c308d92e360da84d09713078c1704b87852e09a25b2c41709992d8e2e58a38967b105c21185b29677105c1fc4b35874a107c1fc4b3183ea09a231ec63d08dd2cb667d82df058e260a3b3c3450ecd2c8e03383a1162f03840144b15831e1e1a588c31f061d2c3e1a28dba961b35d42684b0b86a6373a583c0110ebd1d76008875c960b05ec1b542e1858e0b82581c5fb0bed2c0668185e695ef17342f2460f8b92183c70a464d85661932353c6a70bc92ba62ff84d295cb354c0974add857209c23bbc09703811a4e6c8869319ed1dae1db85108ecf0acc13847658d160b7a3b0c4c318a919360fa8270851b193417141d583aa0a341274755856a09c23a9c2910b111d460568d148e77121c71746518146194239bc0ad1a910136056804c8e6302b4722472f815234d237dc0ab0df500fe017803e84bf17d412f4729805a378a079c0b101e503be30080ee8e4f05cc718472582fe346a391c0bb1bcd1bd62b28da083f30d240fc46dd8bf634e234ec28d18b1001e28680068cbf016c02e8d908cb710a4148809c8c7b385c661460f9b1a179a303c0bb0c19161e21182910aae161a003c0070c0d08260e582088b0b173c2e58ad68b0729b42b98a6e81ef18f407b450b82fa36e2262c4ed005112761cf8d44887318042d9442d8a3a109a1d9c173016e1a72186c34d03af17fc359403d80ce00f4186830503ae17141d38028840b034c17d8d78832b160c04d8584830f127433040d187d6015a067c5c909b2389c2f240958a1a38fa049c60f0bd1024612c81c704ee1c2404883710c4e196c3318de304060b6c1788338812309640354083853a0de2023c187054101060af80a900810116179863e8083043c6778046807f096403740318c1610e200bc1c70405005611c8c508023004424f8dcd007e) (ReplayFast.packedGroup 6 0x13142e282f91f670af41cc4c919f620d1c7d9860119213ece2ee8d510a3a145c18184728e670a540c184291f6612d41b785dd0e653ece7d886031f6635442d084d49f6714c45834fb1852a3ac27d7c4291aa23e9c74d46eb880a1baa7d6c15f032d3b860c1829518e6018c2d3cf1106d516762d3859d0bed323e64780ea85bb0b2416e432381863b8212bc0690646095a5a5c06904aa2d2a5f2c08717c9183605b860c9f570d4c5124fa98102022c0df4e7d841a39f26a2c2391a89087610e8b10995b06c46564e7b864a08441b08e7a8d670d143594641822e190464b4fa78bfe36da7d2c78d037a2e9a7d1ce8b0b8932ae2ec8213195603fc2e18473078e297a4c9c993092e263a7d0c4ab1d1d3e7e37386851c3f387c27c4f9d86a6062c405457b8afa15ea7cdc18b1c5933e62f481170c261c5a18cc343059e3b8c18c8cf907213e6601280ea9f2f17c42fa83909f2b320425a4d9f8c060d1c6cf4e2589d2138c2a14caf80b209d412a8cae96df136471246fd84fa1bf257acb6f15e93e4e2b985929f2315c476e4e518bb2176c4e58e5101d225aa728c2c71546394424080e510053e3e0c184b48623170c2df83109f1b101c0b786be9bbf0a546ef4f8b868e0e526b5c0b11ad53e260ca858b0846157a252c4bd09493e1e1cf83c8854709441514f8587aa3dba32cc1c7005a3dbc0f3863b8cb2187a006c40502be04441e9845b001a003c31d400d82220f4c0af845b00190ac630082b09f070c941c74f7d82c23df27b3c39f1ecd3e062b382709efb0dcc0cd428b818e0a2a678c2911ef932fe65f80f484070bcc1014c6b82c631aa145c28b19e13dfe0548cc1822a0122006c00d077532fe65f8cc09efb155c1274f7b88be0efa7bcc17f021534ae0618d2a843b08741c74f7781b61712635c40718d53dd60b082790d7d3dce63b80289ee306040834f6f815a012a2c6c5570b191bf602e86fc990b32141034f6d81660a0c1ea80069ed7094c3704f6989d20e9a76ac6971da9098e13180768a2f146c28b4f6787c610b27b2c0e51b7128465278a1106a6275a7b1c9d314960d4c5064f6191da39d646c835311c92d863de8e750f9d2bd65d38af502262d827afcb6f174136ae7438daa9ebb040c6514f5b82e6041a7acc40509820f4c21d46e381421b8a7a6cf4d04dd343e05683d90876343c024463b8c76003400983ba8347068c2684f578182015a500ca0113820d4c51c4f559352126c4244f5388362fdc25a4f5194d2125c52e4d4b933e126c4224c9580ce01946a54c5598aa32546284ba980c201945d4464d8ada19327a6c01f1e993d3e030806519653d3615b81fa9a6b17cc69a4f4b80c201942f885f304dd355e2b38d569ab335642ae4e07811e023403380651c0d3d260a081969e4b00841d74db18d6e3c926c5c3451b151d962b58db08b6f387460586ef0b6e1d927a3c4951dfb3bf42474a839506387242ec497093621727a2c06500ce35327a1c26f017233527a0c34903e609a279fc0bd00ad3cf610985429e7714942a146af827e1aba68fcd1f1dbd3ce620b844c9b2b06bc26846af814e3b7c1fe86ae8ea30ff43a8480b8b9a36523d7c7af03c6202a03fc0b300fd0d0611c83409b1b137c2b98d8c9e6f0cac6014b8786a631441ba8237170d3cd673780289e671254285848e9d973b2c2924ec5817a06ea573c4291d8925c621484211b01079601981e48e6b230c49a823912e1079601a803915cd07260558275039200b412982a10e6a0792798c4bd03313cbe01980ab04ea18c2796c49b007d3cae06a84909adf0c6c6b74f298502081a003c413000d3c9e050804a9e4b058405886348b7710641e744638b76118a791c4cd018a1342726c02d009119fe2de867e96df393408a810f16ed2b8e5718115021e2dba571cae302222c62790c02301d501ae015806a9e3f033407a4f1d8a0a17da78dc6031e330f9c26a4f1389c615947894f179cde03aa78ac0cd02693c4e7518d249e230d1c0ac4f0f9bd6091a786c25504ea0a82785c5bd03353c2622d848a893b0f8424e4f0786c237cc6b44f0580560122781c08501321132780c417196d3bfe166833e9dfb05f409e4efb80520eac0fd42ff860e0bfc1c7407f84f601fa77cc025075d3bde1d78ef5804e009416c8c769963017413a8253196136be6d782ba9de709d41524785912e1e140c988729a8717ec26a489f8162350a0bcc0d902f11e363c68a430f9e063443d478d8f1a227c0c588028f1b064c0c7878c9aab0f4c6aa4edd8aca3b72778ce3d04693bbe0918eed81a604225b2c4a916ca123a707c1a7068e383a1d3c491092a0e9c6dd4e259c4a164a775c1a11dd30d8c1c74baf975e178a771c3431dc53b9e1fb848e9c4b389437f4ee58642069c1c74ee3863235ba6c1cd83083211b2770ccbd037118ae019862a9a47030401d81831a453b7e205839d07750776125824703ba15621c2c4bb02c61cba1bec38506fa17da3a9c5570ea53b76271855a9db70944035476f875a033c3b742018402144a76cc55707f13b5e25a84909dab0b2419f4ed3866204ba768c5c30b7e0c52767c6e70ed139462e58ca685eb0b341a982f49b6737ac127464d868a1932398c4050e6135fe1a18e509973180c65c403f814a00fa393c0d30e4d0ca62eb8328812302840484c9b82ba326a576c6031b65)))) (q (q (ReplayFast.packedGroup 6 0x1a8e1a981930d463f427f1c94b092e252262bcc5712ed326e04b8c9a9a430af46904fdf836e1352008c0112001196e008865a91e300444784fc180223f927d1c0111fc532760088c9c8cff004433f4cad802232b2668c01119a12c560088b149f2300447e04f7780223f7a6e0c0111b81131600884c4995700446554f7380223e8a2bdc0110af5337e0088cde9e2700447b9428b80220a2a6efc0111bbd297e0088a5e89cb00442724d218022348277dc0111e253b9e0088efa855300441544d838022360a158c01105612b9e0088ae69cd300447344eaf80223aba719c0111c653aae0088eaa962f004458b4e8b80223a2a743c0111d0d389e0088e26964700445914ddd802237726e5c0111b952bb60088aec9b0f00446c34d938022364a639c01118e50a2600882889a4b0044692409d8022027221ec011087900a600880288de71bdc3794d9798ea149264dc01101323c0c6cb433b859a3bfc1a9861519360ddc0668143026a191419d479180223b9c014464191ce1e44320818b1041391e69985c4874f37cc1d38d33802234ca704c0111c8d298e7f98a629bf308dc7c84dd186620e3a67cc6111b9931662b385f682e305c40a581b896bf31642f14b079eee041a3b5c4df0ed51b2e30186ca95e70a0c6fc4779890233e23b9c603036a0e4a3b7cc1d17b2143461646b58c060d1c35a475f95e62d7c0898b9e8bff17fc704475d8ae6373200dc56d18b90046008801b0ee614c43af401b8ede1de42a0801a8a930fec2a4401b8eba006c1d7475d8ede14e429b875c8edf1dbc5834c358b9215cc6e84b81986a2e02803c163032d40162ff856b1c612dfe61a8b7e9e77086c79d42918ab2157c1488f0e93cf125c4f34b0183222c04055811c924b0b341648924a00339bc64e407f881201fa7a4c60309a130ee2ac9000877f104c1df46298b963d22037c40307fa10dc314806e986b30d422f8459186530d661a845b1875400e22b8b72a00307541364fff985a16445fe4ffd8812164421d4ffb89aa05dc2664ff989c63a9c7de4d8d8b9236320d9c1b3019109f6244847d0fe5072e0e5827d04793b662b384f10486156a65fc113197d226e0898bb0910f226c44384991501080e2118ed881ef05ac17980f70405196e032865a8e43016c3904f3588b21ada6fcc0a1000d36ae042809908a1219e6d5886691e313bc2788cac860f37e42f1403b80763cd209dc13b09661242177c30705dd190647887911196190445d4ff789de0fdc2b045518aa212527fac05d04ea18ba7f9c4550fa6299c23d87da854730b45de8c27183a0a8c5ec4a638fa61fd4531848515412df622b845916f93fc60f08cf69fdf0d3445c4eb5848613c475a4fed809e08d27f5c24303bd3fa627881de9fb717547ed4fe79d6636741cf8e989fcb3acc1cf8cac9fc73a1c01484f11c453f8624b88849ebb12bc7ae4fb580c2099a753c5811b0133460468e8719a119fe0f48028833702bc150867f033536ae7da887a99a317746688daa93e317cc5868fe090bb3a9c49b485990ba27c424c88589fc30d344aa489b892e126c44d4eff86a63bfa7dac35310a93dee1938d38947f3dec2474899843e075413347fd99aa099a3e5c7cb147e22640c587fc9ef73ed42484b0d976a129c5864f798b8236ca7acc0db1ef13d262e689c0995b037c014472b82ba1caa142c16f05090a061988cac84070a041014d1d88223dea006c0b10019105e20b8d1c9e5f02c47ac4f0d814a3c32793c05d1e5d3a460118e9095bb0d1c56e4afd88162bf25c6c603171936563018d948d6718043594f0581423c1278fc02b1e4d1d4e21187529dd70c8477545858bc21612746c03b193939062b18e8c855715ac1554df7881237da6a0c5cb0ba1013608a804c98830b546204ccf87c23502395c0a31e911ade0b28f1e825704ac7ab406b84aa01aa319c03502d618ca151c6b705462d5235bc1c7012a333c30b802f1f0a2c84330866984622ff2151c1c7012a198c33e828303c207f43348bfd046a02cc2c882a31a4d19a62868e41199e185c33480091f0a1caa334c50d1c8219a435b86e90e5708c4590435d814a1caa142c28506b93f7e0bd8dca9fbb0dec1c185f699af0a442ab82488e170a0c3854b1581c2131243ac39f19ad1f2e3e5818d032621d23e5cb150f95379e6f38c4c9fb7048c69c4fd98ad631727ebc3531fa133e60788cf89fab0d1c15e81ab07313e560bb8f949fa717ec2f74fd1859a174a7e7cd5306523f3606981069b83180c1a38dc11b3d37466e885e49f9710a42c44fc984262c427e3cf01091d392e2408e4a98a329f424746e185ea1b846284b318ada0d141598b309e473c8c22684cc9f8b10d4624473f83c61cfa796cad715b615cc56c46618cc218947968d2c9f871c4c082470b882614343854fc19d5e0fd404e8fbf89663a3a7dec55f0ab23eee148858a9f73180c6d14fb7894e2ed46bb83a11f6b35ec3784e819d02304a631c4cd18c613427d8c4e111293ebe06181c09f3f11cc0698e568c8303c43204d5f97da357a770cb9b16d6043c5844c91846a0bbe1498214840b17f41a1832d05de17042f74123875e00941d1839f08da11cc0c08123020a0814711473383c63e7a2d3c0350066046a17cc29503060dbc3998ee1052a060c2d38fb1068e0354031842919223e3c3018faf0bb6) (q (ReplayFast.packedGroup 6 0x1d1642780cf1099179e4bb8ca91309046e2f081f9202a0d7c19c81e71376178c386868d072e174408d81e11bde179c499896112823f5c3d4411b8ec2178c24d82b70e2e184c38a86d30e8a137c3dd81fd046a010c71e8267046e24ec62a87a103163e6c179811a8f7714541db89528e8b250c3d58f9d126917466de84618f0622344388fd710bd0e5e2f1870f0d0a406a1afc1f9200a25520fcc5e103f20ce47ae81f503ce26ec2f187170c261c3434387150da62e647b9908109be144c4d2899b1252214c4df87bb0e8a0edc2e88f9b1952062c65384610aee0d7c2bc811716020e5c71c4f738bc61c3c3428f731eeb325c4bc4f7383ea178c38a86d30a261d844ba451389be36342b98c35046e144c14b826703fa3bc25ccc9770ec2276a0fccf5d03ce17840fc465997322eb45d3822104662e7457d865907aa394c5d541f983f2177c1d585011ee53d762f081e70a85360e04d8d8288eb170423a40b381663ff2035c0a100d5129620384a49aab02c46aa4efb81623bea375c0a90dd512be7ae84ae9eb337cc8134e91804a3a427a0c3031eb102460158090995f02946574d83811e360a5a5c2971695087618f821c9e6302bc7ba4d6b82c635aa252c1630949001e14180069aab10146aa4efb82c63cc22d1c5670b451dae7a28efa8b9f173c3b541e78a563d020c3c18703cd3d068478f410ec242566de89d2a11f423c807896ea11f17a438786e71c3a3d06295900f1e81137626e84f69e8325dc2f4870f0d0a1b9c3b082df1b5a273a6e3c43118a5256e4ad80831179249e70e89269b7b17a43f8ce590e1d1f1624487c48fcf122423e87f08f0f1f9c24d878691330acc19581f3069203a46de889903aa335405b8dc71e81384e2ec85c3211e3a2a153c27104de0a9c1274815902a22d44ed8a511f3a284a6decdbd03e608d471e80571c26021c7bc500f81c614ac29880e9201d424e79983f90132410e6dc90428f8b11f43e2509190f6126c518435d80b20d72847c3c70a49423616785db0636084c18a81011b92389a7e8c343065620ae6f980e901c63ccc1d0908c8ba71264415446381e2118c2e9477d875240aa11cc2391dfe0d4c5858143104a3f443be4e4b9dda392a80fc14b099d3f1e80f888c93d3180c431419d810a06721a0c131059a0d02458c5f10be609a243bc4a71aee3f1c4f483f890c72d9479983a907f120b642988b1105a21dc00a8862a11b3a2c704508b9536126c45b4cfd8c0633f2844c4a71785407e24d8a7895132a2424d88a497130d14159901e93ff034c097498196e2044c58d45e793021a2c38c85e7130717342e489cc930333dc170898291bb27fc46e8b8913011a6626f8698937717244dd50879576121c408505382f636e272bc0e5078717641e18f9e93570d4c4fe42d385a6395a0bfc18302fe11ba423c9ab108d212e0d29052908f211c24b884aa10b28ac24d88709377172c2e689baa107129c6315081909e126c4d7507f8a66405283ec0b704d941ee1d58028945f28bc24d887695972b2c4e88915141608e452449b39366126c429507987563a2a257c4af18c541de54690758936229a4d5c499135541ce24784950b8a12cc06e49ab893626aa838c9b509362152837c3c71f3d41b624d8a2a9477126451d500b8922402c24a5049a0da1e0a501d049140541b624d87e2a0d7213424d89aca0d30d9c7b18c12847308e462a493f927e125c49d506781a63dc2832c3ab162d27a64f484cea0c70eac7438e231d821392270c3ab09c141863018c5a9adf07dc6b7505f8ada320a816cd77166a40b282ec1ed0051416e1c984d10512135282ccd7716ca0fe282bc361061d13862708a5ea0ab0d2c6d350538956134a828c34f1b4d20de24d88369ad3111c2208d689cff138c73f4fe186420d8c07e830e9d83177476047858f0a062c0c787fa912f3f8444b504f99aa09b2826c4e7195906fe0448099037d20fe41f849b12b12a1e450849b150d412e24b8a86a093125c4f95045841a2c5a44bd045112d411e1d48b16a08b126c53f4fe189323f82821c49108423cca820c727061d40fe630863c833b067409b903d99b63c4281dc19d072507760ee855ca0733f3418a4dd5810a375281bc95f206b125c4b54475860a11d2819c9f104dd40c625a817d092940be2448a649c5f38bc55184870fed38be23c8e2e9c7f126444949679c7e259a655c32519553f7e21e8fdf013940b62538e16a057038c0145029836e0c7c15e838ea04f0ea46564f6981d603547b48e6e81f70b5c07d4b3b8952123c65c83f307ea2cea812c0d30629408e1e18eb29f6706dc7d94fff9ffe309a810c3310b01407e1988dc0a03b208424d88eea037325c4bb501982ea1a440dd4f3786863cda6e8c1b51ba1405e1fb8558a02b29d44bed01112fa40544d3497d92fa143c4965015859a17346528950a02303a480850139102126c52e501181c6403e53e8f46a01b0acc77887669c1b180c0d78f8a9b83180c7064581835e190c6e08d948aff15fc2c0809c9f5740347d5898c808300b40204faba01a3eac4f0500d93da0d4c4d34d979b2e3602805cf991b7540266f5824ca0033be40754f2b9e5603aa43ec87d0936126452b487d90fe125c43e42b5854e0ad404e4c6f810e31ba7f9c8691437126c50d49e9811202640dc49e793ce27a27f2cae3173d) (ReplayFast.packedGroup 6 0x178c08e870e82d7137c2bc8200823b1b9c70e8fc6822f033c07cc1e71376178c386868d09ba2a0c543401581f2079c4dd85e30e2a184436985e1002a045c4c689a1134625f40748339023a232c3ae8533134904760fa85330a26269208bc01503ce26ec2f187150da608ec08e811702d607fc4c885cf0a66266a0ffc015023a045c0f389bb0bc61c5436985e10c2208ec19c816b047207fc467875d0a6626fa11cc9bb03ea14cc28989bf03ff0edc7298c1c82d7178419c89bb0bc61c3c3738e531c3a07fc4dc4117823a00540f389bb0bc61c5435d89bd022e14cc4ec8e791361045e4dd81170bc5047600a81e713ad045e38786e70ed2273a00ac1e71376178c38786f7023a005408b8a2111ce287c6de8a1d0a66288c6a289e0822f079c07c811d002a03a44dd85e302d629bc4be85330e2a18443878685192e22ec3ae894e802b03e400a80e90ec2251a00ac0150a6608ec08b8239023a079c4dd85e30e1e1a141298c970e2a1b4c2e7897884a726ec2f187150e1e1a1464b86110da6258c3ae85d0802b08ec08b811d03ce26ec2f1870d0d1a1c3c34280151506325c3d48fd71265005638786950d0a36f44818961002a237211dc0e901f108e608b811d01f2079c4dd80e9047214cc2f187610e2a18444b988c318a610c44ac42399b7a1d844b641ff876e307208ec11d01f2079c4dd85e30bc229bc83f87150da626ec2f0897d03ea03a419c816b0a2629ca0b5c4c31299047607c81e71376178c38786e70bc204740b580e9067207fc29982391c961f3a11cce1d146907fe0f389bb0bc61c5436980f9023a05ac074876108c105ae4dd85e30e1a1a1c4cc8a37149a0edc232849f091e3a3c7528c75020e2e1208ec0f903ce26ec2f1870f0dce178408b80e90672047429984c302d6392c3d8416b9c3a258208ec1e71376178c38787150da603e408b80e90d0a04740b58c970c5905ae08e85e103ce03e408b80e9067226ec26f82510bc61c34343868d0e2a1b4c0b583b701e23f5c28a846308ca07fc1ab865909be35042bc85770e2a1aec38786f7092e128c36b8cdd047615341fd8c4882d72abc2f187150da615cc2898b5f03c207d46eb8a78823b079c2f089bb0bc603e408b80e90672130c4b989591376178c38786e71c3a0d3438a86110862165c14b8ac903ea15b408dc26904e2313c778411781f2079c4dd85e30e1e1a14074901a81f3079c4dd85e30e2a1b4c08d823904a60a6c24d898f04a6269c0f382390236094c4dd85e30e2a1b4c14d835f0bc20ce407c87b70f1e310c3cf40f99376178c387849b0e321aa438b86130e2a1b4c342818b1f360de414b827912460b2c65382e31602047408b85b903c2010c0b5823503fa0cec28a83b7076a1d0407c433b91aa310c4e6429b903a20cc42888450536310c299884c84a708e419d849b04a6169a230c93d1286173c4a2425384a6079c4dd85e304720cec23085e106721c54369854b037a2e9c2998785031e062c3f687d50b9e1ffa2a5c25303ce26ec2f1811b04720cec230854b0c82179c2b490508bcf1c5430885e70fae1d743ec45e78e321aa43878685192e062c041894e8a97094c19d811b0472079c4dd84610a66178c24d87150da6152c3a285e68c5b1eb42e787a48bcf1d843d5454b8a96178a2e8c8bf0b9e23122d3c7611275152e38c86a90e1e1a1464b818b12b511863b08976867708e419d876110690cee809833b03ce26ec2f185e104720ce445a811b0e2a14cc30884610bce1e2444780f1076e402c6e18e5316e511862a588288677079c4dd85e30e1a22d434685d08473079c230823906760d7e4dd85e30e2a1b4c763849b133e26a44d785cf0a6626ca19dc8550473118408d81e71376178c19d835f10fa169c3d085330471169e0f389bb06be21f42f187150d76169c437887310da313443545a786be0cec230811b03ce26ec2f187150b4e179c299888686bf0cec230811b03ce26ec2f1835f0c5a286c0f389bb0f4314cc2f187150da6126c5178a2d0b9e289a316c7150c22126c299862d047223bc3ae8a5884731c3c24d870d0d1a1c5436986950472196431647458fbe173c3f4465993f2173c4f7462d8fca062c316435f8676046c0f389bb0bc61c3c34a835f10d2208400a8856867711840fb84f503ce26ec2f187190d520cec0de87cb0a66112432c8a290106221a316c7190d522a3c04188f886bf21ec08d84610676079c4dd85e30b4e14cc2f1835f0e29169e387869510520054430454b9156371c442433b94a222d425b81e71376178c38c86a90e1e1a5424d833b13ed1376553880f149a3f5c507446184a641c214dc8531092173c42742538236079c0fc8253053641b4207c9bb1505094e14d849b04a61f8c7ce8a0c84a726ec2f1870f0e1a1a3438b86130e321aa414d849b0dee1a5437384fd09ba08e43df8d8f03163e6c1bc85a706ae0d541298f60853726ec2f1870f0536178c386868d0e1e1b9c3b4846085371b9c70e88a084a70a6c1298d890a96103c316435f86be179e30886d30ae6173c6e6882486bf178c3878695105907e60f389bb0bc61c3c37381f9149a1da452341f99376178c0fc870f0dce0d7c7ce8a0f019e28221afc80f0ed2201a0fcc70f0dce22a43b488a2823707e4299835f03ce26ec2f1870f0dce046c2f38745124e126c4dd8ca912fd))) (q (ReplayFast.packedGroup 6 0x11042cc84eb0fba1a1c5848b1d0e162c92275c4eb0c1e1f9c4098aaa8c1f07943078af116262b8458c86f915d513ae00c860f09d51be60b28cae83e337cc0f886f11c9e0cea039c07319e51bce1cc901907210cee19d857799120b446f9902b07423cca19dc33b03d635fc0738f3702ea06ec040902b0742009477e85768c1f183c613433ba01e0cec0fb854288c3118453141f183e20eac81546f181ce226236bc511071d10be21784350fd111863e984608d23114c2af85610be2377c1cc46878cb21a1c0898b7316822bcc5bd468796aa30745798c2c8cb32f640898b6a8c83159c3b3463b8c06416a316ce331a99184e3008db68c1f0f5460e40ed983a03b459045e78c761ca22e8cbd307aa2f5a2d3cf890ab515762ad855d00ce34ca196c343065a17f41cc4579857e14b426f457799023b5a2b4c5a918ce322a2a6cc8905a2137a2a5c0a3198d151e60a8b7905e62f6a289c691089914460438097037513b669184d089d72c4c59f8547166d13962c18a7289bf32441c844dd88361342232c4251f0d118e3018fb288c3118424284770fe91186400847f154111766148c230a8e2fca00cc019163e0f4c58e401987ae0062227cabf090a205a19dc0e70675103e27584ed2055094e1298797100a1f043798d4487f71fd4550818d11210ee621484b4876b10bc54c43978892309a1bcc09b19d50d7e0c18f8f01360dba1adc0c5089d0d5e283907919110c662eb82cf1dc617f4196831906c6086c81c433b8bfa08146d18507113215ba17bc4e51d550b2e552848110190a6e244847d0fdd0a0e6bb8bb5094e3edc780901e84df29e424087e284a720242e78804832304741d08494802b064400a81891d9105ae6d68ca4802b05ac00a80e504770eac849416b802a039c0b58191002a0394835416b832205aa11cc1e10b690806032806104dd07e62b5806500c23d341364191832207e20ffc3e7099907e600a850f01ca079e421849b12bd0726287883c8323039c00a418981ca005208ece930921005600a811d03121ee42408489137a268c1e183ad13aa033c4e74189823a06240e487868313064400a8489023a29bc1e183ad0311072608e85cd01d20cd44bb4191802a1204556811d823a1ef40c88015091204740e483ad1a9507260c88015091204740e489a70786358c605906a839312047aa4191802a04742448191075a269a0c8c0e9023a274c0b5c5b71255047600a816b032204740e483ad1f6e25520e4c3ad039106460b581910936079c3f1419182d604742e68c0b0f0505ae00a848902d6061c0c883ad13d9064600a848912fa17342f2870f0dce064424d8e1d1519079e2e68c0a832305ac00a818703ce120408e819110b5079e00a8487091204740f383ad14ae126c43f41e78b9a302c44141c98392126c3ef847d0fa107263c0847d0efd0476074811d0b9a17943878685192e1ec20c3c5cd0bca1c3434682cd06a60bdc088880a823b005424485cd030e1794386868d0e1e1a1408e83ad1f56202c0888c9705ee0b34496411d8b9a04742f241878f9e05ae00a848902d614e4512416b8b9a302c525401582d600544ed411b8a5607d42b685390235046638786850dce1be200ac1870392046400a83ad1f6d07260b58847023303a408c85e1067200540e483ab075a3efc6bb84a704d61bc208cc1e7023205ac0fc8993075a17a438c86a90e2a18444ee89cb03fe1ecc68a878e83ff064c39d80831ce907e62f487190d5207e46de8acb0f6e270c6d088d283f336f44ca41e78a66061e0b59094823300540b581190bd21c3c37389f104a2178419c8e1d039207d42b6852b0a720eac00d8bbd023606547a58231043e30b458b8b2117b20a0c0e2802d030e005a0e4c5e90e1e1b9c70e9068823314b42f085330bd21c3c37389f10232078427e89d283132b4c0678acc82d705ac40a80e90b9a0e5c0b5c1f90b9a06242f187150c2205ac0e4900f03ce00540ff83ad1f6e221c43e88970c1e1d747c983fb086a23d20ffc1e7212107e60b5856d039200540c481e70bc20eb47188fb70c09079e07481c9831205ac29581950bc20ce42e685e30e1e1a146168c9712f215cc4ba41898a6605aa08cc3390a7e04620b5c16b002a03a40c481911f6d06260b580e90312220a0c8c3a910ed06262e68a8282d717342f1811d8e1e1a143738c971c3a25ba08cc2b70ad6046a08bcc4f046903e6038809c802b005429c80f9022e273c0f380cf13a9045e07c801503ce26ec2f1870f0a7e39642f187150c221c3c37b89cd135a2744084c5731c2a0fec2c940f9802a14e407c801503ce178407483391376178c386870f0d0a1b9c80d8eed16ee042472583e31c3a307440287a908ba137c1ad41099c3a046207cc0150a72079c4dd81f901f22a0c84240f98212079c00a80f903f226ec08e840f0bc61c54308811709361f8c0c58778822f209c3ae853f1149042608b85e103ce005407c81f902120ce44dd85e30e1e1a1408c8e4b0ec21ea208ccc9712c104264dd85e30e2e184c071810902d6062420788710f9203c451d81f305b640145b48a491b1a30d40e48118831326ec2f1870f1cb228d20b5c1f31376178c38a86d302d607fc100840f2092038c08485e30e2e184c07883d116d21de408c818b0312064401687390c55080626f8577077214420ffc9bb023b) (q (ReplayFast.packedGroup 6 0x404219dcfa101390c8e6da8d110ab10bb614e8fe485cf2ac440d80f113bd063e0c7878a85a336d41e2820f804e0da2102c2050a7e20ac1028533067508161078fd1040a15041b38519040a083c41585f305a215042fa82e701c6094c2ad42d190560d2c4aa42579ff606e426a425389e20b42107c531040b3f444158367040a083c1298fab0c1e1534176835684a70c8c102860f041e14dc7e8882b06ae0d2436e8e5306ce0d2c2f980e70aaa3bb4379863b04a61bd437c8cd917ca092c6368e19084e147c1ec879d04ae2b7a37cc4d50856147a129c253100d1bd670e8769101d0d5e29b8349069617cc2fa8fd101ce15542f785bf0dea2f942d38c6d06ad1bd62f985f509aa134420d8a7d1f791bce5088a0116c21bc61db847f18391a767448ae48c1f083c7e883670c1e1462105c7531f12082c0ef460f841e081441585f31c4a150c70383ab1d16156e2e28b0d0bbd083e107832385da20aa107c82b0bea156c102834b0be6083c19145558be6039c63f855486470d2c799420f80ce3c041d0820f18fe1352107c0e720563fec26a820f064608d22adc52b0ab515a62748ea71bb2157a2adc82b0bea0d2417382ed01ce34f427485170ab61a741238dd3010e39522a6c1950a99081641582ed10560d2c1028537081d113e6bd8d530797060424842d19a660b44032855c840b3f44415834b079620ac1738205089e14ac2718e72889f20ac19dc34b081d081619d86f108923f44415836706920d2c07380e3037a01e42a183ab0c1e1bcc02b8231044602146dc856918220814625844e8de70d9c51f8d670c76206a307c54307e601e40de844906ce183c02b8231044602142778db90ad21bd4379831d090630c45ef8c390a1a1fea37ac48910f9183e0de844906ce28fc6b3863b0c1e1bcc18e8c3107ae2ca2379ce810fa90cee41582e706751bc6415834b1fa2219c24c854e8b173a846b3849089d70d9c27545559eae13522a7ca0514860d4c4e544ef810e02242c542d1832a34cc2aa854f011a0b421b4c4ef06d11b5e7a18268822f34bc08b4691894e28fa343cc4b040918ee4c08c128c4706340c58a408c1f1f3c3c68dcf0f7917466f9877c831f20040c787cc8b3332542bd855c8ad339dc5df8b5717c22ffc5cb871c8a9b139460b451f8dce1bfc3e7879d18a62062129c7ef04a6202228cc195002a13ae5f88f2d182d109e61b8b2b07aa30ca207ca7d1e650f2e00a8888878b0f2c2138db5013607721b4c5631c821562161c097010a0b0a1abc69d04690d0e1fb8f3286572a7424d88b8862b091c2d342e9855a1b5a169d041071d0b46277855d18f6162a112c573159107c66bc8490839b0fd46be417f9f7e07c4757403b865600ea039c26704e2159c6d9403b839a00ec1168ee2807700ec6bf8c7f039900ee03981cd1be60da42e085c305a20eac01d407380e6039c0e6822518fe0e3c381805680e701cc6f88df3191207347458c7f00e6088c11885431c260e3c1e3829502fe0dba0e6c0e905a63b8c03985dd06560b3c1748315039a084c071847318ee38ea174c0731dc6177416781011c4631e478985031e490b4e1a1832b05a6103c6e086030732069466183c500e60d5c0fb82e90ad20d0c169832b0c0601cc1c886dd06f240546b68018881f0afc1e2c2d3081e0f141a1832b0c060e6466180730dba07dc2a182e98bb20ba2207c2d31be6103c156834305a60cac231860300e60e4c0d2809d095a318a1e2c2d3065601cc1e28357991217041a1860307320d5c66182e985d211ca1e2c32b05a637cc1e28381068618ea207c3430702180c27543c5855a0cac1a18c8905a20b4c2318df30b82180c039839319860694239809d078a40aa174c40f05d2146444a440f8a4608d21abc3430a990a4e149836e85a70cac0398df105a60d0c6b7851f0a863b8c039908d00ce3cca179cb7518220bcc5eb42d386560b4c6f88072865b3a641e5832d08e10b4e169851f065637cc1ab854285a737cc03982d3078e103c745889485a737cc039840f112a176407382d28a3f0afc28f45798bb21314292451f81ce147a2bbcf1f0c3e1a041528f0d0c45147e1a1860106560e64039851f1dc60b3c2ee8d750aee04041d385c48aef177410d83148a3f0d0c300832b0de513ae26a84d1018e358421cc41b089910be639843887e736d421386f4867713a444a432d813209aa039c0e900e50c6658c8c0907aa3012102ca7114b610cc5334073865601ca076c7d90fa210cc3ea407381ce0d0c03980570102038c076802705a23822076c0e700e6015c04282bd017a02041c7808720560dbc073807300ae0af405e832d075635fc1678dc90a8501ce1a180730c2603b42bb41eb8a3e08d2076c1f300e603b40fb8df303d640ac1d08543044e389417485171b0215842298f9681db08141a1853700e63be47928d331a7a38cc2fe80e703e6089c18c832d072203b423183790d2103b67ca8c5080330064076431d885e1ffc21887e08633039c18c407386861bc419d860300e63b8c6448df305a23ee483c85790add07c61f9809c80e707c40398df303d640ac29e852d05d2177c63b424d8ba22c22039c1f10b1e0cec30186f101ce0d0c17882cf01c601cc18e85071a7a0ebc792824d1c6635fc79b82bf08c60e6c1d1839f1dfa069439383610b8a02746d383090802) (ReplayFast.packedGroup 6 0xbda17fc3691e650676190819c858b180c18f81b509aa134420d844d01820a0417f823480eb0b141598453058a01d409d82871be60eac8328e870c451b4e0d7903c8d4f2e3467e8641818e10e2188c21f062116ce30184d4858b01d409d8453068e0b142b6826904e2075418f823501ca38f2162c07508a604ec1628df301ca0eac74385b300ae021c12580e10052188e1068d288b670eac822823488a7255403a84528b4712d475484290b6512ae7cc8ec101d506760ce8234858b0c7c09d42a9863e08d20cdc1b51f0501d6162813b0aca138c1d58f451d0e01d41d68e230fa60aa41188321033632f475c42a98276138c16283ab1e8a3a1c03a83ad1c461f4c775819a833b0c841c781251621066e711813d9eca07c203ac13b09c60eac7a28e871c460b142b280e31b2214cc18f80750336067418e813d03e23f7409c80e50e25066e7a282a9166104f6071813b0aca3d1427182c507563a1c6c8853300ea04fc18f8371063a08d46938ec280eb0c7c2e28e2300ea3a8c159821f0b4e04f47f0819a80eb0c7c25586411a5e01d411a8309071d12ae18f831d046a04f40428eeb01a104f60f88d7b027a0c3c01183610629109e6a7812e858b138c2b2813b0c060eb464185f70a6614ac18f8b65063a3c8c16284ab09aa1dac213844c8aff22bc45b88811126222c21883b7175d046e1a682b301ca046a261c0e50f461e9a09dc13b01c614ac6b185e50e1e24ac701898a8553090c8324189892e22f209dc0e3027617342f284c3206d04ee09d82a90ada15fc64181888aff0aa409d8f45068315fc83242a9855204ec31181891b2a129c810850f0b9a038c4bb85e50a721c3c0c885a30cce1a541a046238276159483085330b9a17943878685192e17342f287150c22038c29c8979128e231c2e7c95f1b8e2542154c2a902760d342b686230ec215b42e685e30e321aa4387869501c624dc5c3894685530aa42e685e30e2a1b4c38786850d4e325c09d81890c06420c071897712ca14e44a885cf0a5625d2353c6850a66038c7ba42a98b9a178c3878685192e0aa2330ca4f1462289473c8a38855304ec2b290610a66038c1d6897901c617342f187150c22231c4a386a712a107367df8add069a07347c882a9048209a22e8c0bf04e1168e496847d126108ee7cc9092827704ec11d905f12a90cf634e84d084770cf411d44538c062d9465b8f32867b0cf44aa444f94d210c4542433d867a04ec1a7c60321050cf6299852b067a17842ef856509c617141a780971e1e169a1a7c0dd03e10cf629585e10bbe14cc271813b01c63ccc2278e6f01d633f4140841685d310742148da884fb09f453084810fb10b161c48c7f0469066e0758023048e114c174414384f20dcc0cd413b82860cf44f885e101c600542b28f4507561b5c0e68243195a00a419c813b05890cfe5008fab076e284219ec01509c6050c2f080e30a6614ac2ef85c51cde0b647a382431db20fd42778c690ff90b1615a811a828714ac29986610b820b1407180150aca138c7a285e1075a0eac1a78d630bee18140a186911cde00a40ed8edd0ae217946528715118e251c67c8e608287422c2f487190d521c54308870f0d2a005437985d11ec223b41bb833d067e08dc0a18edd104615c42d146f3a0e217a438a86112122404c353c29d18a6024c21889aa8cc300541d683ab09c6198434889548cc3178473940838106396c6294095838e198404a45a39c2240746e68ff28aff090c2d145198afe1462316c8ff14622a4c3ae8a968c47180c2fb46158c0641622e8c8db0936207a238cc7708e113ce00f802109e515562748d9688e331e46b9443d887a135210cc3b70fb50816040805683ef2a2c24b8ab681c703a407141f384320c3a071c1f701c6424c01385d081c707cc1028df301ce0d0c0718e270aa907de20781f3040a07dc11d431d841a084418a431b8052034c23840ed863a03b20fbc0e703ee0c6c7a2855486332d145a78ae116922d0c0228b56800f303458c8c0506322f3c5a680068c1f2d745a78ae116b62d647b68b488bcf00b47c2455d97622fbc59f8b8f181a011461e455b975a2eac5ce8b9f1eda2bea2aac0e31a660b3c6b88fd1068640ac10681df048a147c389830f030235ec248454d8422147e5828eb1092114662ae80651a66405c0144427818208d21e2cfed01390dd61f5823486d30e848494357874613ca197c4291f7907ce18d81f2859b0b341a9861483e707cc299832e8317064c0c5889c865f03a4197434b892e289a197c1f3065714fc20742eb8c460b940c9889c85cb1f34311887883e703a47e88205065e07cc00a832a853f138c0ef862c83e73f44102832f03e614ac29c82e505d603a42718565075617142fb85df0d2218120f9cfd1040a0cbc1ab801515b63f44102832f06ae00545f8836706963cb40ca901107a20b6c1b4825103e62f0452a822f044208cc6008be3165e0a7c01685e700950da600a837486af0d2c8088fd1040a0cbc1ab836906eb2b6c5f88ad715a2248452a829d06ea3b3c352435786964044102835706d307cc2b380e317520b943be8d331db2090c105855e86af3f441a58d6306ae0da406783c486d33f442f2870f0e321b9c35487691ec60da21e2c0e915110d5e6b186a706ad0da65258d03122d0d5e527891b15aa2844681434b8a62))))) (q (q (q (ReplayFast.packedGroup 6 0xbb42f8814b07310cbe1a3861301c63f5402985f1065d0c6e071831b0a4711f40754513868e0d8c81d44e785aa083463c8deb1fd10cbe2d3832f04690c6e2c0831b09550f2e0bc83cb03e113966f3876888fb0b5c069847c876b1a1c55f83b514e113866f586d681bf037c656867f1d0e3ad2261c1e91d6912be6668ac28927130c2438d4888fb084c5f4447585aa39f2229c06500c209b21c9c1a51dd10e262b38554870f084c2ed838f1f9239ac7ad437f990a0a821b4c0651f690d3e10683748687008c16a820d1d390cbe0e781fa85db0cbc2ac419381c6064a0efcea503bd0b166ca86cb08361114369817d1fbe0b146e5829505d90d063008fd8867b158c62d433b998a0e4a162cd210729064e0c982c500aa13d419d80e51c5e0f0c0679086867725f40728368858b0b144af83bd13f90b1624b8193206a17a43878685039b33ec502419380aa064c1598e0d0d6a0cec0c982b3039a01547068379058a060c1b78087065711343654193839a13d40c9856f20c201520c9c05506560af4156819286570cac02a8643035e180c706837909a21b2c0c184451b961b4c63982ec865701540e6845300aa190c0e68e0d058a060c1b78087051e0a5436982ed891a3fdc09c856109e200a2162c3790c86180c65c8c9b0a2507363598055039a0d1c30982c50b9a40dc60582ec858b0b1449541cd80aa18047ec8055035e36947078601210618a431181cc864713646a0431985c222ea176cc43123d0b1662188d8850f34ec07542399a7a07ea0d9c2390289067638786e709fd05160a2800720ed05ae2538f2a828b038c02a814512be001c3b189fd019e0b245498ca50b9629ec2988cab2001051617f80cf093601546f98343115e13a452f4055828a038c02a414581c605142e69070828b126c421816b0bc901564af850f136900f64aa8145050e06d418f81b300aa04bc4ff80fd19fa2e3479984450836337c01e8f07055a06720d9c14503660a1c35382c4850f0514771832b000e05147718287063e0c6441e858505d90c6618d9000850f06cc0a28603000e17841438e6310c60c62143c1451dc60c8c143416b8e1e1b9c0b54287850e0cae2ed8f688637180c2ee84af075203ac011801d01a60c6c66884ad1fbd0c8e62188ff093620c218cc31f068a0acc23180571e7a08d2176c2cb19522832143c0cf107d07362f1852d039a1c3a137c1b50662180c02a833c828b06cc3018145066206d467e8b8d08363b34841869c828b051429882ec83ff0af4156809d089a0a1a0a2c1451712038c0a8ce6304750516301832b02a205146b1800701c60d3c2f2870f0dce17842ef80eb1cde135c27b907504dd0516301832b028a05460da8f18828b0c641958bbd0366001c30181ff07ce13547fd81b702a22d54071860306e217846f984a9064603ac04e838901aa09cc5fe8b95028a1c22195c1b3000e17842a1431986320cc40d9800701c60caa19dc60306fe3c62195c6030bc23c6c1c383238bee15bc84185df01d603542a88e6e86330cc4176c0070587038c800417f804205fa0eac56503a90a1e301884a84fb038c68b423f816231aa105cbc3207d07961b8878483bf124c3c841d581363fe20e6c6e703aa1ccc0e641d58ed225d20e6c769123506ce003832a8327190c59d833a82af159c0e641518c0e18342d9413b9b620eea028c44500a206ca003c52b000d02466f984e080eb148c23a401b9c66123a003c53903aa15fc03a85e10a66181400d80070afe1c2c299813b1be6077c748807f9be60bda003c3ab1e8a04ec74380750bc207542bf85330c0a006c2718565063a1bcc3858b1700461be43e985f70646112409f851f02aa055c0a88491092a07c46ea8f710416056c16180d103ca0c3c18c80070aba024402c83ff0ab603b403f859103262a020eac53900ea04ec176857f01ca09f42b6834d050e0eac7438e911f420644014820d1a5208fc6cc81d5045e053c1384287803e0184153427d85da14cc2bf80e5068237cc0efc58500ea17842f287150c2209f41d58e53032a15fc09f813b162e3a1c01184e7041a077c65a824b050e021c04b809b19b6015c389844d0c1e001c04883ff0c5a2a6a13ec47d04fa199c72e84e51b990d0609d82ed205901be053806e85db3d142bf834102760eb4379870b0c460bb223ec4890f8a11f432042ed8afe138c299813b0aca0c747a283ab1d0e0bb43308d9301c21be67a28029048a0a7a330c4a907ea123a176c57f01c215fc27185330276159418e8f4507563a1c379870b00ea038c014829f048a0eb42718565063a3d141d58e8705d9137626e84d485db16142f287150d76147c7d08fcd0e2608bc119866105da0ef437c897885db23943e182ed142d02465e38b3901222faa385c0e50afd1bd682685c48de73d1473f82f68aff0bfc09d84e31e8a0eac7438e230b0a01d429985e50e2a18441d6857f1cba188c65686f31cbe404c23e8a7b08fa10c462989048aff04ec2718f4507563a1c71185850a66179438a86bb075a038c2bf86f50df2126c65489fc8df3257c4a889751cf2259237ac9791952285a330c66114a51bce1068fea8c831fcc3c98dc70fbd188e311848108fa1f72311d02f0fed0c861a38321034e0e6203ac53900e907560ea8f79049e008c38944538d9619046ca43698906122440142f78756) (q (ReplayFast.packedGroup 6 0x7c60c98014839f073c07181fa83ab35340ea8dd883cb0cc46df418d88ce31e20c5c72300ee099463240a5814a3fd20a8cb7d170103b60438d5a80b71f7440883b70fed006e02d80ef01da176c1a1847d003503b602d80ef01da11842a182f107960c3c28f8d3f012e0abc02b81c10c7d03b602d80ef0bae0d0c2eb80ed01c2006e1e5801b19420c3a076cf9901d63a1c812405b81da17843e98223164200cc10f8bfd0436084c2a180ef02a209442b5818b069a09c40a9814f174e2e542d685f7031a016c613859f1bee30b20c5c7d31f49054607685e10fa6088c10d8bbd043e2ff410985430b1e08441068151164202ac0708b23184a0ee41238c2d0cda2fd20a8c21b028903b607680ef031614f415b856b04260544106834d01c22c8c2a683b91d0630ea0a8c46102a23e641e68c1c8317088c076853d08c208340fd8bbd03e229f41e584951aea2bd20a8c461037a2e9c17283fb031608640f240ed81da03bc10882130a86087c10d9001069a175c10680e10052153403983f7029e06420a6c90b092e23ea076c21b043e088c108820d048e103c0a683cb032235d40a78af501d9053610985430bae0384699831d0be217ba076c44901da1e745fd8b4b16a503be01e83ad007a169c01e831f029a160401e831f01de053629b831f08c214cc1da839681df417c29981fe807b0c7c0778603007a16040a680eb0046034c187836106c610f41c083eb0b0208d40a881fa82df3384171414d863e03bc01e82110b02180c0a6836320863f7a0a6c21f20520c7c301821107262d9404e40ef807a0fac01e8531063e05bc07782bf0566092c1b183831a423f34768814d18b609fc6ed856f07ea123c214856084ff03bc01e816f063e092c1c1854105660afc1b1814d18b634842b783f5091e106c2148425095e38bc151424b863e0f2c18741f18f5e1e6a0b7c21f01df00f42a0831f02de08d40f080ef06c63f340a680e1036e08241a785850bca1c3c373836303e204c41a8831f065e183c27e883a84132bd440d41b79aea07c20b7c20d007a411c0b741a5988640da0b7c0ef06c605366dc81f081df0c7c1c79041007a0834823854104360514444403d829a03bc01e860302de0d8427684d4829b0c7c0a6803d0c0605bc07781a506f6416a0d2c31f0c0636fc2ed8343042607ec11a416f98fe03bc01e8381035e0c7c0a68213046a1c9c6468be8829b03bc01e8c9f02de0d8c1b0831f029a180c2aa8543192610ba0b7c0ef06c60d8401e81b7193e150c04e8441095236a2077c03d0c06327c18f80ef071e0afc15684d509a234940c08fc90a8503be01e831f034a03bc2ed82131f9239ac08340ef98fe00f40d28c9f01de053615f854281df180c18f8d8b20523e5c077830f046a34ec08340ef84220274174854308822f1202ecbd308222f6a01ecc9f063e0dc4230803d027e0d1c077836300ba150c28485db04260d0c0a6816f1c7a015c15e822d1d8505be18f8ba7031a2f64590816f01520acc6e98d2117ea100437e418d82be05745bb8179172905be1788fcd0c7d053618f8bd906e20bc41c08bfd04ee081c331867d1e7e2f645fe8277164208d405582a104a207ea02ec36306c20d1c18f8601057e366c7ea809d00ba3cfc590405d88022ff4300858f06e201745fa8fd90c020e6465a405d815600cc09f82f100ba1bec13a8ef317b219ec33c87250c4a1afc5bb806b02ca2d540a68b9481df0c7c13f8c030a8500f664f8461063e0dc417882851c7a2d540b7836106c63b145d380a3007a14242ed821306862f64077825105662ff413b837e81df0c7c1b882f1048e2fd410486630cfa3c34334403d88c23b145d38e3d16aa0dc42a18601057e03bc2aa85a31856058c152824b1d5a0634116803c854b2ff41688c1d00721044111822d17b22ef413b870482df0c7c2308e3d16aa09fc2a1858f057e2ff41c780a50daa05bc01a8b76850b327c230831f164200cc1c385430b1e180415f8bfd015605bc1b182850aaa168c79542859f2a3caa0b7cbfd06e20bc4609838f04f214446408f95054a0f3c61586790d0230740b7869b081a10441428c251bd230b42c68bf4870f0c7c291427f863e084c5ec85db068614241b882f118263f241c38f2902f20acc6e98665172a09fc5fa460f92ee33b4509460d9b3233fc1364217842e09b21dcc01b1ce20ee2303d07d209d178e655807c89c33d6463c84e0849f14ac29c8fe70ada07d48068211041a2cc4379824e87833acc1e08cac8bbf19fc133455d8bba15722dfc42109a516ce0da860303360d8421e442f813a11042178ae8884f175c7e941ff8a5614dc0ff8f2d032204c42d9849b116622b44328841084e20ba2d9c95d13f62a4447e8a95084f0b2434c41ff884e14ac27185650cc207fc1c980eb1f9a008c2d9457f8aca4182213c1b519fa2e34254857f03fe3b342df84271ba116ce18e90570629169e28380068aff0eac74386f48a9b0f2c189854d1da115ee1fa81dc87ef159c1fb82ed03bd156e24c81348a270b5416b904701d50e66289834707320e440d583610ab5157616b8ebc869f0ea433f834f00510636486879b031a20ba2adc563013a15ec59e81dc8aab17c42fa83988aa30bb424744c385aa130a197c36303e204e469983610aa20fd41fb809d00520834197455186c607c41a38613091e) (ReplayFast.packedGroup 6 0x1ac430d83bf1a3a3c1422a8b6b021a3f3202fcb0900562e6c02c804717ae00c46b586170501012602c8039008e2f5c2038031013e021413d8591016608fc36386c31736186c35f8f8d0e4202f4037816d17a22e44584800b16d63c145ea80d9021a04141858c791c65003e0298bd300722f6c018804717ae02e405b8bcd1736003c5ea805f00922f7413d8591047d01265ed8bd5073a02dc5cd816301722f3401c804717ae101c018809f00922f247fa86b10776115c5ec404997aa02d4584804717ae0124037826102f3141c0e7406f9612179c5d94049808e2f5c2038031013e185c31086ad0cba344c21d85090b1e13ba007c0b71736058c05c8bcd0072011c5eb84070062027c00786170c42186c356865d1fea01240598bc90736080c5ee400f816e2e6c0b180b9179a00e40238bd7080e00c404f800f087602cc2c78bdd01762f247fa806f0d62012205dc2030b0e146c71b406f816e2e6c05a8b090062002414040498062011c5eb80b9179a02cc5ee8407013e10ec2c780b516121ba428484ee801f02dc5cd80b5161200e40238bd7080e00c404f86c70d861ac40378d6b00921c84007810d1dc22e441dd845502f101be05c8bcd011209ec13a8bdd1792155c1fc802719e1014e5ed824900a62f541d2806f168e02e405d406f97b609240298bd5074a01bc58480bf01772f3413d827501762f72037c04717ae101c0378bcd0186093a037c03100de1b1c169c61b1e3d093e03d804717ae101c127861705a3070c251424f973600ac018828080a7011c5eb84070062093c363861b00a62f3405c80c3017e2d1c5cd8b0900560a067bf8bd8849f00c40238bd7013e10dc1fe8b4701722f34029c27b00a509260238bd717b6101c0008b47016a02e405b8bcd00de2c245cd804717ae00c404f8245009300cc36386c30c3635ac001804880df00c40238bd7013e10ec059858f05022f72000c04717ae2f6c203809f00b200045b5803502da18d435084a1009711645ec4001808e2f5c018809f0112021c0408001173602f46958b09179a00ac02586210cba02cc029cf6717b9002e584802b008e2f5c20380310ea1000602c804717ae2f6c2038031010e093c22a82d10d5635ac019800100162c2405f8bcd00a62f541fe806f07de094412c82550a8a2ecc1248bc880a700cc584805318e90b46018804717ae027c30b86c3086e0ff45ea8c7517b20f94584802b1981093e5ed816300b2011c5eb8407013e19540c28031008e00cc5848053099e1d5a018c04717ae02241e88bd907a62f4c1cf8031049e1482018c04717ae2f641ec8b09017e2f341e98bd31ece2f7413d840907a202f45cd84c1016a2d1c02c8591013e351c5b580350222057c0188cc907fa0abe1578bd4849f011c5eb8bd907b22c241e98bd3073e020474380bd1736130405f84cf049e0e3c2a78bd0849f021404380811d0e0dba0a3c3a104060fe41d78bc90a8a141c6e28bb28177080c5e44047817603045a38b09049e011c6ae40c59ece2f4a023c04717ba02ec0628b9b028e058c0b0815d02be2f6c5e88b9116d60be46bd414787ce051a157c141091a2e420a3c0bb168e0304584804717ba2f6430e85bd018a2e6c2d08449096e051c397428b8dc600fc12882551766335c5e442818a3a13ba127c0c1161203145cd8245822a2f62023c0c7179a09ec0608b09006602ec5a3802b00b203145cd809f048a2f4c2098bd907ae3dfc30b86190c3e1ab479886bf0c4a1a045e8816302ba057c5ed8b9116d6093c5d98d2d04b2011a127c0d90102093c22a846b07760e6c64e424f81b202140408d531e8208461858210848b12741f0839f18c2091425384490a4e0eba122c0c1161203145cd8bd908aa031c5e6827b006602ec5a38059013e2f6c25d841502c6195210ece87062d07ae0fa82a683bb13bc634904e83370c7c6df415182a22dfa083cc5f01ca361207ec3d11ca5037e4ae849712d101e60718f4500f2037c077407980f20c7c12740df80f2130c7a2907b004a01e47a280de80f301e42b284e31e8a0c7c299852b063a03f47f081ed05aa3adc122819b0aca0b5475b84e3048a041c2bd419b9a420f12083c7530aa103f607e831f0a6614ac2b284e3063a0c541b08ea305a503f62b284e3063e14cc73d84750a560c5203ccf4501c61bcc077404f863e038c027807901de160418d4079809e038c00e864301d5013e6f981b5171203f41b183610c060c7c0cd8107064215540ee804f09a601e4639404f83ba107404e804f088e13bc2b481ea833706d430184d5033603f41858363020e16cc181832906c235a471285c4833703f41b18107036a180c1908b8906c2066c1408cde8337134c210809d00f3013c03c80c8820f03f418f837b15d903f6301831f2052362c10e81070ee606d40cd85f5057e0ab415782d101fa348414581dd19be16fa145c28b0852134a157c06500ce0c442af4107863e038c077801d0116041c1898fc91c0d087610e82ae85a30c7c58883131f920c7210ec31f01fe06d410e812e855f0c7c6cf831a8237388c07741178a562cc432682b303ea046c08b42a58baa0eac1968f9e850b07d4003427f83c2001a132c5e50b9229b20f7c1ef0051092e0838eab0209087e28684131c85086e01c805f081618ba00bc277002d0866069821198ee32720ffc5b518ad))) (q (ReplayFast.packedGroup 6 0xb45a3800517b6003c03d800100162f4c0248bd4801f011c5eb8031000a2f6c203802d168e00fc5cd80bd1612030c5e6804d0006128422a804b16d63d045e88279001d013616986d8807f011c5eb800517b6101c001809f010a12f40b1804d17a200fc5b5804b09421a8432b819702222f62025c00500962f6a026c00517b6011c5eb804d1df60dcc5e680bf16120e145ec404d800a2f6c0b1804717ae12f420382d10c9d00b60238bd7000a2f6c2038003013e021405a80b9016e2c245e68b9b006612f4016803f17a20e3c1b982791df6193c7c684cf0e9d00fe06d81631e820c0c22a8105094204343508657032d00b60238bd7000a2f6c05b8b9b097a02d404f8b6b1dc23eb4329861b005900165ec804d161202d45a38003007e2e6c0428005027e050406e8b90800b017c0268b09016a2d1c0018005007e2e6c040804717ae227c32b865d00a201bc1cf83a117a62f541fe8d5480a3011c5eb805f007e2e6c0018005010213040268b09016a2d1c05f8bcd00a21942040c16102be2f447a08b6a80df02d45a380030b8202040178bb301ae3a3202fc03f1736001400185c30b8202140868111160e2daa026c03f173600140238bd7011201345b58bd900be01bc5e9405f88b61baa026c003000a021406d810b05aa3d045e8803f173638d45ec804d027e3cca026c161008e1cdc5eb403f800a000c2e185c1010a02f4584804d010202240438ddd179a02146c38b47017a2c2400185c10062011c5eb8f050c2e19ac01f83fd17aa0e846dd854501ae00a464e81db176637145e440518006021c128825900a100fe0188f050c32189400180870dc600fc128805184aa2ecc5e481d1048d01360868b070cb100160238bd7000a102420280c517b900b658480311a11001600280030b8202040168473073e3a1c381402d80060c0c38140098c3a3422002c089010e02045e88009168e00145cd80bd1bba2f3413c800f02ce35d45c8400f961200ac02c8031013e18aa002cbd1030a001458480bf071e2f640028b09017e2f341b9827902c200245a3805908aa000c018804717ae021404084c1001e04340888b6b08d209ac5e98e8700720e6c09d400f80b2152c3a6874900a21cb2002c16100122d1c02c84550062011c5eb809f006600ac5ec84c1022a00147bf86170c3a18dc35f85bd06aa1cac3978de1172204fc6bd8b6a8013011c5eb80b5017202dc5848bcd17360dcc0b0804d17b1001626081151a323dfa001c031008e2f5c04f800f17b20024584805f168e02e405b8bcd1736130408a8003014a00140168f7f17a218741b981611e150296204840508062f745e98bd508ce38a2016c05f168e2f640048b09016e2e6c08a804717ae130405c8bcd001e0014687858f0b222f7428b8d50800b000c22a805f168e02dc5cd80091612003c0238bd7010200140168bb3014a2f4c3758b6b08d60862052c00308aa017c5a380b7173600245848bd9001e00c404f846916d6057c65f400397b20024584805f168e02dc5cd8115008e2f5c26080b9179a00cc0188085010202945e9840501962f7413d85910166003468786c316d6000c0168f311aa62ecc5e880d30421032e02f8b4717b2002458480b7173604540188d09008e2f5c02f8b4717b2002458480b71736045426080b9179a003c04f861d0b7a032c7be8bd0819702240428f8f09aa180c67240a5811201be1cf83e30791017e05280810112003c043805f173637745e68009161200c403786e304a2096412a8bb302f22f22037c0a501020224007808700be2e6c6ee80091612011c5eb8085021a19647e680d308d611a463b8c9d00de2f4a052c04707fe2f5a02fc009161200ac5ec800f0062011c5eb84c11efe045430c861d0c4218942de865d0e562e4402f806d87fa029202fc031008e2f5c04f806d086e100c157400980122f4c044839f07ca1482004c0b5168e016405e8b9b017e2f345ec800f008e2f5c04f808100120ff45ea8cef091a2e440a0815d00be04d406580cd1c8e2dac23581211ee1017e20280390982192c32486450cba18c43278f2f05320662004c04717ae101405e8b9b17b2003c01880851aaa1b1c36286b10d82189402f80090776115422d8b6b02423f3202fc0b5168e02f402f8b9a80df2f345d9806f1a0200fa05dcb91014b12345ea405f813e01b457e82ae801f011c5eb8bdb001e014e25c8bd8801f2f6c0298bd3001e2d1c02f8b9b017a01240058bd4809301240618bcd017a2c2402c8039008e2f5c2038031013e022404280810386154c5e483a104ea0fe42a280a50cde3374339861b1a0a38e4782816916d604345c880d90495029612a8275007208f40e28e3305a602940b4816d172203645b5405f8092016401c804717ae101c018809f0112058c05d8d6b0c5e3414361805f19ba10dc58483fd017e2f545e683eb028d02ee024804717ae101c0798b09017e2f3413a8bc901761b1436081c317aa0e741fe83ec83870e8410140bb8062011c5eb809f086e10ec1fe858f01762f52079c04717ae101c018809f00be1b1c1ff843680bf00ac018861b050101265ee8049179a02fc58480c3173600e4018804717ae021402f81cf01e61b1c361861b03863c14252810d1dc211547e641cf80922f340618b9b02c602fc584804717ae101c2ba81cf0db2128a0e7c031010a) (q (ReplayFast.packedGroup 6 0x65c32985bd0c36004c5d98e4d07ae2f62009c07704c609840c58bcd17920174793400b801a2d1c0a98b9b029e2e440ae813f001212dc0018bd70162065c329861b0016004c584824d1a11004e5eb800b17a610140068b4702a62e6c0a78b9102ba002425b8003027e02c40cb86530d9e2f6426783d300262dac09081811f9a1154245400b8002002c0248b08801700345a381531736053c5c8815d001212dc001813f17ae02c40cb86530c3634240058bd6801b002409f84b700622c240198b9b008e2f5c00580a100063c14006861d17b616f48034047808e2e440198b9b00622c240048bd900c6028409f84b70006000401a8bd307ae3c1430c861d0c4a16f40cb838502c22f6c5e8841b1eee0a245e4806b179900d61f084190069011e0198b9b00622c240348009096e000c00081310e56056432985f30c363c141e884d517b213441eb841b17a600d62268c610a4e21d2019c031027e00240a5819f035e2e44019804716d500ce00181650066131c5ed8bd91e6a18e43238f14806703340b28b09014200cc02c800317ae013431b803501ea1014201845517a62f541f18c74809b2f5c58480030c2e002c782403582ca000c31b86450d7e334c099827306b20bc41b28bd0806300240008031173606a40684031806a2f5c004803100022f6409f84b7000601245e983d3080a004c5b5812101a1004e0af8fad08b6004c327404987ca039402b403581ca317a018c0a701462f5c5cd81a918bd004e35686370776004c07a400d8162000c78286190c3a18942de8bcb0e5602ea004c00300922f5c5ec804d001a2f4c0048b6b005600d458480ad073e00c43ea80e701ca04bc4a5887f030a014424586cd0c1218dc30e86b71e0a3934146814880a3115422c83c9084a2f6a018c00d17a60e7c0248bd7006a2c240568bd9009a00245b5802b0006000426084b917362f6c2128177079211540188b910d6e31f430e8f051c9a2d1c5d9806102a6063465681ba806b01245eb8bd9009a00345e9800916d600ac63f8b9b09821d6c0af80b1006a0e7c118842d179a2f74059840904f6182a015c03500020f64584822d04623d9c02b8c7f17662f345ee80e51736102413d859102be0d7466a8b46801301345ec804917ae000400483d91612048402b400997b201245eb804d001a2f4c6a38bdb0972000c3ea8121091e2c2463a8bd900922f5c1ec800d17a60134001845508d22f6c25c87d50916047c304800917350036028845517b201245eb84050762013400180011be600ac5b5846f096612c404e8273001a2e6c63f8b09015a0ae45c880318296142a015cdf300a201345ec804917ae000402984c109722e6c5ed8c7f02ee00ac08f8cc309622d1c0e08031013a0d8410e405380a211545ec804917ae0f4c02680030faa122c09086090e622c22028cbd900922f5c1e9804d14ca116c5b5872717361304534404b88b6012c0908b6a809b01341e88bd900922f5c001800107d60f8c5848bd3005a2d1c69b8cd517360394260804b0fd900b60018f050c3a18842de865d005a115c22d8bdb16d61c9c5cd84c10e5635540368b90805b000c782861d0c12185c31b800f09162f5426084b917362f6c393848d005a2daa026c3d117b201245eb8003000211541f18bd3009a039407080d107522c243988c7d0c12122c26084b917362f6c69b817702962d1c5c8800f0d6e2f545b58067074e092a026c04907c62f4c22a83d117b22f5c001800119aa2d1c1f58b090e62003c63e860917aa122c26084b917362f6c0bb848d03762e4408f86b716d5012e22b845b17b6419c5b5404987ce00046678bd300722f640018bf701da11242258e8519be163c200841d17b62f545ee84570b5a16bc3918bcd168e09ec0078b0918fe00fc1168b9b16d62ecc0af835c807f048462f400f87ae003a016c6b71721003e68f8f048007000c5cd800f17ae00fc58486590e4e330c2ee802d0092360c38d404980062e6c0078bd7007e2c2432c8727198617740168001021a05cc069804902aa132c2638d8308da3c8c2ff8ce2809306e401d80ea808f2ed4393402d801e2f5c0018b9b1c32000408680031736003c5eb802d168e00fc584865902e601245e6804b0e4e330c2ee804680970f44050858f088610fc0e08e4906e218042fb83910b36372c2bb4049807e2c240018b9b0cb205cc0078bd7021a000402484430b5616c40dd8c5b038101260018b9b007e2c2432c8727001e2f5c02484c7041501260018b9b007e2c2432c8727198617740078bd7008f360c1ad403f801e2f5c0868c5e801f003c016c0031a6e2e6a015c153076600ec643400f801e0434000865901a22c22007c00f00061c9c5cd400f80062e6c0b9810d04d6157422a8003173605cc0078b47021a00040688031005a01940338bc917aa00ac09f81b901d60e041678fc280572c2401580a708562f2c1f8862717ba1ac47b38bd3049a3b7a018cb090056115421583a307420e7c74a8bd517a609343578c86805b05cc665821c801f043400080d1001e038c5a380a700062e6c584823500563dbc28386190c4a19643938cc3190e177409f8edb04f9003e086800101a22c24005c3d917b10016204840717ba2b9c5ed4003821a091458480d1000300142488001027e000c04280dc8003011c5eb800517b6014c01f8b9b017a) (ReplayFast.packedGroup 6 0xa41c8836102fd03161f18e1680430b5403889f10be2008430184c91c2e328c1cf83b31d0e0a9c1138452804317c44f880211d0e114c1c680dc804317c416a807113e200847e080c5197a03642888f790c0d036616a8d7516461252062c2d500423f0406c85f100e227c40de80f502a6031404b810302ea3de410b830e818b07047d78087018903d616a85f100e227c407a40d985ae0b544f8838b01ba036401440f59a6e0a9a06ece971f51036616a802107163f040de904705ae177417b812280e3036416a82d71c66038c06c85c305aa0b5c2b385dd13e215642af806500520e7c1d48eb318b2385c23980eb0206196c03884a70eaa159c2e185590abe196c12e80dd092a35d411680c881e708a40f940dd8b4a112206dce3d0ba2015a06cc5dd1c46036406d8567056e014a06dc9f11e9e391a06cc0e1003b007408085dd01ab0f8c239402585d6063a00ec01d01c612ac2958ef8803b008c00e8025195903465fc8c0f06e62e8a062cf7904d902e62ec906e807f0ccc01f40b79bfe1da2059ccfb192e2322021c57312f100fe29e80e3007e327c4958541007e010c3d88537016e00fc2fe8d3912ca25444b780b912d613944af4043807e02dc29785fd1a72327c2a0896512a2043407883b708fe03f47768b84807f14f4021803f0a6e2b3a021c03f193e010c29e80b30e3e235a059c03f0086327c29e80b709b213d405981e109f61bbc3458cf7130d02ce15985fd1b7e0d142a0852f193e34f463f84de80870b1c05b84d90e960b7a01fc541007e02dc29785fd1a72327c7298043016603140688aa30de2200a068cc9f0bfa34e4297858f007e394c02180b3018a02dc21a80d10fee12141cb40d1876e11dc60e40c594ca1f7453480f108f63bb45bb40b3808602cc072887c816703441188043007e0b1c05b80b318fe1554587890f0a6e0312059c0b30bfa34e423b80e51c7d034602180d10362069c43e85fd1a7214bc729858f003231c420b848e81a317f469c8c9f01a902ce2fe8d39193e02cc06880d58d3a04bc6e1849081a3010c0d085fd1a7204f2059cc7f0462010c297858f193e02cc1c783790e0611447ff40c58e7e2ae205fcc3f188e14345f540438b1e02e416d85370b02400201fc5370bfa34e464f89c1016e274c26c84f70dda1af42a089a7007e272c23b8fc4807f02dc64f89d309b217f427b86e50d9217bc2e38d39138215044d383b70a2a07f42c786ed0d7a02fc05b85fd1a72327c4e083b7008600fc1ef847f0f7902fe64f89d3017e07840f182350566236205fcc9f016e274c26c8e01131502ce1c783791a1500fe67e803f016502de06280bf016e14bc64f853701a2412c06a82bb01af125c47c40d58dde1a2c5f681e3192e2352068c9c51566241c065c2c703c636ba062c5fd1b7e362c0ba80bf1a7206da05fc53d017e02e605c85fd036a33f476984dd1d9902fe2c080b705b6150405dc537200102de07180b6817317f469c8c9f1dda354c0c080b2816f14bc4ba40b3836a17f426840ad815a08ac00340ad802a02b41a386cb0c06316c2d6856e815b08ac0a240a981c625e203bc2ff01ca01dc16583ad0c4501de17f80e901ca07c406780a900ee16dc4b2407785fe03946f987e7154e299458a8076815312042e587b119d21f0a053ccfb0f8502965b6850d1705028e57f889b16cd028605085411391028605083ad138502860728054813f13f44bb409d8e661a9437f84be810315041938537003501ee1a68c5880ef176c62085c50efa144a037c0e3067101b629e8a7280d73e6407583af0a0239ba034c53500ba0a9202fc32508e901761d6906280b3158c2cc405389d2094a028ca6b009b14dc53a852b04ca1c3c34289ed04fe33da025c00704be07b45914049892e2812023c53314e500fe20d8ecc806b0c1c50240338bca1c3c38a86750c2200c612d8df91b9900be1a6802d8c0a3162015ceed16e1003e0f08144801b001c1d5905c801703540a780ea8013007c032806703f6159c2af400587c6394a001cbf1174100065ec800b001212dc001800517a600345eb8d85168e00045ea802b005a2c24782800f0c3a115c22d85bd17b62dac263818117361cac6dc8b90805b00ac0028bd3000200345eb8bd900120fa401f8b6b08b635dc532402b800a2f4c005800d17ae36145a38bd9001212dc00183d107ae2c2401f8c7f045a08c45b58b9b17662f340af802f04b2050c3288bd10282414c5c84001801a2f5c0028bd317b200040168b0907ae00040068bd7005a2c240058d85168e00145e980031e0a18742de860917b2002425b80031e12122c5b5845508ae1c9c5ed848d005500b61f48a7d0a663ce2006c005001900ae5c8872b173500365e9802b00622c245ec83d3001a00b45a3403197a62f641e9804b07d62992015c42b0012129c009c63d099d00165ec800900020e7c0028b0907ca015c63f812116d601440098bd7099e00ac2538a64800b00145eb801387c2318420c800110ea149c2264005801a2d1c1cf800b001200141fe8bd5083e0f8c34883c8800b000c5ec83d91e0a188432e861d0b7a186431280a1001212dc21b84070812100c5ed8bdd17aa1234033828b17222f343958005173500360008cd5001700345a381531736053c5c8815d027e0024000800b006a004c0838b0880272f4c25b80030152)))) (q (q (ReplayFast.packedGroup 6 0x64c2f0856718ba039406787fb00cf14b43024065890203c416640638b96015405087b501d212044928ca712d50126024802f819e018402a802f14ee26a44f780e506a61cec3ef402f83e2151402f85cb0bca1c3c38686950d1a00bc46686e111b500be2f0819300aa07c401780550a5a27d44d78a7f01ca1a8c3f5406180aa017c0058e57019e246a02fc0e30349016679081fb028900a608680290a7e14cc80040298052180419e4029821a00a402c805f0a6614fc0308175057e0df42b58239052608d2030c53f0a66300c1a3900080bf14b429f82bf0c02017c7cb8c5b1bf612ac077405f8a66017c1be856b03f6007c0e981d10235017e15f823506020c242968533041a0d5c2e24059805214b429982bf0c0204346cd8dbf071e0d1c79081fb046a0bbc57a4029821a14fc29682bf040a317c02b8085011202f41c78e9b0561009605387b0803307344b5401380ca019c046808f1ab100460018a7d1aee000c1d783a314fa002c01089f1111200542b38c590ab2167c302400b801627c400980e1003200942b38c5900a600a4008805907163c4402f81e904c22c8c2af405f802627c40128c59001600640148df302ad00460108013001603a44f88019004a31642b380e100a600a46f985d91dea00440ab40598006002c00c85430042004c00589f10032009462c811700532ed430240258032000c074800b0042009477a83ab0bb2150a012c013023900664f8800301ca004c01280e901c2002c010853306823f640378019002a29d41b38bf118262c6c1ec85ad1821006603789f103f215ac6999015075e0e841cf85590b4a0062012cc7f00ae02d40ac400b81ca00842ea803f01d2000c00585fb1a6a3bdc29480688027039401080631d4203840a780130baa11cc1cf800b005232742f88060802703a40a780e100c6000c01080130bb2131444a82d903a237ac819856d1ded004e00980030a8600940a580e101ca00847508063000627c42b683ab03de036c0038208804b0394010806f029e0acc012822b04cd0096072802100de053c159814b13e233d41ca85f104561d9a009c2b701c215ac0a789f1004a38cc2b5814f13e209c4070806304da1acc0108c5d002634cc2cf8558802717e40f080e90262005411b8072801727c400187591fb5000e010805f078600842a080030026064c00580591cc6222202cc0e300be08ec005c0031be6411c03882b30015004e001801300b237cc823807183d2055a02cc3ad0006004c016ce631105004e00182b30026002e070800301c60ea402f802113e237cc0c88e690016052c01285f11f1633d42ef40259a0e09c2009c3ad1106000c1d486148007000c009802513e2159c0eb80e300be03840298df3208e090c76c855f084631a45da800b1965004e6bb84a71e022cd4009402581c6017c0b540038a820eb4016800311060eb407189f103f2008482380e115a200547df805880071504016807100be00840378075037a00941b3800280eb27c403883ad01c607e402f802100de411c0708fbf020a01640c88d7506ce2fc45d08b711826044440d40598ad6090c76c84f100b216747324071875a038c4f881f90ad6008402a8015208e090c76c857d0b3a39947c8402d8a8200844f88071005a0052038c0710a82038c0108ad701be1da4377868b19f6325c4c440718a820eb4071802103ee259c038849713060cd44e140718a1e26b202fc05f0ace0ea41d680e513e2039c03881f9195a090c0f486d680e3017c1d48df311e232b402f856701ca27c41218ed90abe0fd427085d903b9017e07282fe80bb038c16c4021810e01c4010805d00be1774298847080bf017401080710bba01d407f80d51932031402f83c081ab01d402e8d3d1e4a3f0203ac05d004201c42ee80dd00ea031627985c480eb021c03a83a901c200a41068087018a021c2ee80d5010e0ea4075810301da0874117808700ea01c41d480e1005217746778deb1d06177a076c2fd19fe0dd2075c071010e008406e805d1c4613cc7718c8f208e07641f582b305510376298808681b33a7c458408780ba00842ee8de280eb038c00e40619bd640ca02ec56d004227c47118fb10a06080402e401d803a03aa010c2d505ae00840308029073e3acc167807100160642039ca190d2625ea010c071205a177416a82d7004200a41cf847305f60c1403a82cf07523acc06c89f101ba03b402b8087045a01ca076c449003208d453581e11fc60b744f340dd8bba0b5416b802100520e7c239810308da12c415a402181b20b3c16b802113e23c9406e8df501d503760108e0a81b30b5403889f10ada07aa03ac07105aa27c415581f505aa01c44f882ab03c215ac16782d71c66170c2ee81f90cfe14f415b839f075209b42398db305f608b4076801914d629d483980f50b6a124a010c021161a0b546f985dd01b203742b68fc1037a411c3bb812300e903d653581ff14e901d60108d3901b203742b582d51be63f040de90471cda15b403880f50b12150c16a82d700520f1c03a857881eb03742b682d500e23de406c8df31f8239b40bb8d871bba099c0108d39037a411c2b582d70052170c2ee8fcb1aea12541d28f3a81bb03646f989f1004201c462e81bd18de06fc6ce8f791bba181a06ccdf305aa0b5c1678fc101d60acc6f982d5035627c4010831f05ae) (q (ReplayFast.packedGroup 6 0x17c0348029031225aa014c061010e064c042870f0066017c03480290ac6038c300868518b605147f880de8053038c18f80290f32242470785d280d3038c18f80850e1e1a140278ebb12ee02344704061810e064c042870f0dce387402f808700c2064c48e804f0299018602f8061006601a44704033810e00cc0c9406980d2021c076819280c301a4043819301c60214387804f019e01847018a05086603aa030c0870326021438a86110b2615c402f859704f6013c27a80ab01ae0182055c08703260c7c02f80850e2a1aec17883710bb6084c27480010a4a14c410383b10062198c33e82a101560f72034c0e3118e017e0438193010a1c3c373805f0e66038c0278068810f02cc06e80868167310c05940ed9c0a0212059c0dd010e02cc073c119010902ce07380dd010e179438786850165039e2e688d881bf281424b80ea81bb036c29680e701be1b9c07680df0e660372076ce1d188903ae46d8733125d039e075805f01cd03ae2b1905501be024c39980e7819e14b448d40df89ea1c3c042853f0075037607180938a5a033c4ba408781b6038c04980850e2a18444bc88c7010e033c29889748127039407489790f6224dc4a388c712560a7442e81870125036e02a80850e1e1b9c0a280d583c213fa066ce1f013d008e7318643035e180c1598e0d019a13440c186cb09ba411c2228dcb0046009c08e814f0bbd03360d7860303360acc7068379035e180c0cd82b31c1a1c0c186832a818b065400a806f09d5019e7a280e11dcd010601d8507000e00ee071806700aa0394033802f007629f46bb403b807600540338055005e0d9c7d086611be6178403780c5096e188c2f48eed0e1e1a140668e2d01260a5c0c28b7100822edc1168f5f0049010609f81e100822c6c71e8b51180e159c1a680da819b015400a885d0e6639d42b3807b069a16d40f080d4818b019c01880550076033407280e3018a2794654894681ab0ad44588271048203e2066c5cd1339031624487ce80cf038c01889d300ce25bc3b0848901ca203205ac06720d500ee01d819313a617342f280a78e1e380c506403b8076064c4b740a587563a1a050c4850061027621880308107078c6af406d81c625ba033c0e305e201540e440619566017c4834051959a15cc5674047958a08945634031806214bc0238a6c809b038c0774047809a011c0188f5116060d34809404d93da23cc071895105921cfc028404780ce0144018806d009a23cc0238a25006202743998a690d4a1bfc030401b864e006a026ca5d009a17d401887650ace29cc018852f0b0629b42a48b6e809b159c5374047807e00c653a803101c6011c53581f1010a1c3c373806914ea00c40238a6b03e2021438786850dce387467d89ea808f013403340338fe20212018c0e312a229d4018897d010a1c3c3428cfb13d900c653a80e30066029402380850e2a184438786750106001c0f080310141029627a805114ea038c14288ba814301e449c40338a6629d453980a5134e1734050800703c200ca052ca7501c6269c052870f0d0a029c00381e105c23f8a053c9a7000e07841708939129215fc41b40a594ea2bdc4d340a194ea269c2e685e501c6269c3878685014207840fa83188143001c53a4091814a2e2a046c00f19ed021e2e78946810b038c04380850bca172c2e485311551021e04285e50b9625940438aa50bd2188c07281b2810f17942e485cb010a024455440838106001a042c5e50b920084042891b01c625d462185a71591021604280911aee422453e40858042021c0508084810f023401085e90906121c050808720461e7402f880c81430244046c0210bd217942e485c70eea246c55d805f0906121c5648a6d1022001c63c83c0810f29ac02f88f2810b2ae402f890e8107078404186770e0200c47a2858f04a2021482e83a103a9021603c81e11cfe2d8c0b7408385821c4470d405d80ba087a03ac05d0c6501ce02e8df680e3017431740699c3a25da033c0e312a10196571875e807b038c01e4035806a25aa031c0a302220454577405d80c601743a3403d804200f2031c0e30e79014e2b3813900a604dc013851907ed01862fd808280bb1a5c32f40498db6004a017c049092e13d42f0819303e2018402a8011069a033c2b389b7140a179438787190dce1a5435484ff03c200bc51e8b87138900be27a802f0bc2064c0308055002234f477c89b70bca1c3c37384f709ae394402e85c480c3017c0c981f10a8a018447588d10b9a1794067870f0e1a1a5434686e11409018624b804980be064c0f88545009200bc47788cd11ea17342f2870f0d2a1c3434684830b9a23a446d8c5505ea3bfc58582cd0396057406686710c92156a024c02f09ea178480a80550bc200bc0c984f5002207c41a68e970092120c69e8ef90ace38cc69985590abe15c411b8061064628c403189f518aa26ba031c05503e201ec0c985e100cd018651389ef18aa26a2024c0cf032601540f885e100f6019c53f402f809200bc02a819300c211e424080e50f8d01860c98061005e015468d870f0d0a03a403184970031018e0c9802f00aa03a449f8761131d01260c98061005e0d2c519402f805e125c024806103e201540c9805f0bc224042b38c5d019e019c54f4049805e015402f8049092e018c032806901ca1e52034c1f100aa) (ReplayFast.packedGroup 6 0x8601080d30016162a010c0e500320032001c00300320eb4003853100be038c026401d80f22c7200cc00b0a6e17542a080e31ded002e005853700320384006401980fe002e0718047004200740058e45007e34d47bd400b808e008400e808d012600640128541064e14bc0ca800b185a11246718c29010e3082012c53b0bf23f6a010cdf30bc500662ee801909ae136426d8047007e00847bd852f0bf601f478b8d35012625dc38f89188033011c01f85dd0042023429e8f7b0a820c9c297807d003a34d40499009032a13dc377868b003200940508bf5185a027c4bb80430e69027e38f8cfb11c9024e07085dd00423e8c69983a107520a442f88fda811b3914023c0470042001c298804d00bd011e02384a70119011e0108047006902366718e16808f125c023800712d62814041c1e305b90136041800e804700fc071804d011a0c7c0068e0d06a21c0c0118131001e3b54019408d809a00fc35a800c8023004416f404d807e023411782ad057a00340118d9f02fa01341b7408d811a3d22041c083008101360728643063e1ad469084ad009902360d7803f0019018e03180a3171e043c59f403187b600c2043c3d3006102161ea803080f70f5c018407987b200c203bc47f006101b61db803080d311dc018402380461b4a033c0e3001d0036006849b0069004616482c70021014602881d6800f001c5684061800e206a02fc00715ad016600384ae80ab001c1da4053800e0b9a028c0071fdd013e0038f2c8097001c5f84049800e1dea023c007121901060038920807b001c52a403b800e2b6a01ac007153900ce0038a18805f001c558402d800e277a014c00713f5007e00388e2802b001c50a4011800e2622007c00712f5003600388b880132b64003c00700120034020853901690036003814503c2038c042870f0d0a0b8c0f3400b80a2011a003c00d002a0104003800b0bba139c00783af1df238cc1078028801f001c00680150de60102003c00d01c6003c142800703da019a007c00d0022007c7d38029001a004400f8fa70ace004c7d08661056a00540728041098601ec0078c5114fa2c5c741906718ca132424a80531f02183407980c8803f0054018800901ca007c14d806d077a2832014c009001e005402080850e2a18440188029005e00b44f188df1b8e282a017c041010a1c543088031001e038c00489791182371c4a0402d802a03b40204029802a0104042870f0d0a038c004895719f627ca00fc04b00190046006801f0bea0d34008800709c614cc29581ed062a025c04d84b503bd007e0068011001e178429985651a610036004800d141a0034004806d001a0ef400a80310012120c244807701ca0a0c3fc400d9d2237cc00640158052000c00f80770a72003c004853f0bd21c54308870f0dee00540718df3005a411c4bc897712ae3104084896c805b00a4001801f00ee14e400780090a7e17a438a86110e1e1bdc00a8df3208e31041de89f31412282c0848a06803f00b4014853f069a159c00983a901c2411c33f801e805314e400880090a7201b429c800f0012039401780290bc237cc7d0904707520384278824b006601bc1b38f63165a304c5b886850d4a0ddc088880c806700240538084805f00240078a4a805314e40088539001e0054042870f1be6002407187150c221bdc8238191188235d46d28029006600bc50480ed12ed00be0078015010a1c543088009044a00bc6e68a2a80670024567402f801e005404287150c221c3c37b8009044a04246e68a448053245447b89110212244a007c029005e003c042870f0d0a038c00c400f805200bc00480e3001e02143878685092e280c67d8956801f00a40198df3001e038c003807903da3a447734033805e00d40198858806b00bc0718838806703b4014402f80520c7c2c0804f05fd00a60178603161a01046f9802f0a72180c007826f005200cc0d78347058900ce0718058805300bc00780ad00520bfa017c041005b14e4008400f80120a1400780231075003e0078041000618a4004828501c605140f0802d00ee229c24c89e9006900b600482850059003e01780e5001e0a14042870f0d0a00240198cf700d900ce1428009141900be14280090ee200f2014c1af0c060d1c6cf8463067605ec3694011907600260088df3005200240a2834d03e200bc2b3803b003f090c3308fa1056a09a2008c0850e2a184438786e701c6004401484f5003e159c0738033006213dc26b8093015238442b88a7d0ab100ce00481450052007c2618df3208d007e042870f0dce13dc2dc80e31c3a37f44bb400981c600a427a81e1003e00cc0048d5709ae13e43688715010a1d0c2f24033805207a402a8033007713d4823803a80670784019401f81c607c4042870f0dce1a140664011805213d40088193010a1c3c373805f0092007c06a82b306d200f40d38ee501b2079200fc01f002200a4030805e8093017c01480110ace0124030c19309ea039401e405f828a07842da80e3028a07840088193010a1c3c3738029013e398c41c40118022036a02ac1e100aa00ce0ce8084802313d42f08029002200cc2c7834d00be00ec0f88567002618a42f28715208e184476c82431bae15c40f08595052e339a02fc0850e1e038c4af868519f627f2019ca9b0a5a033c5494029810e064c030803301c6))) (q (ReplayFast.packedGroup 6 0x24006801300161142002c001003e002400680050d3a02046d5804f034500160028eed000d004e02784d0800f0024000801f002216ec0688af500b50016000801f001200340638449089a013c26e4001800600bc002842b001200b4008800d01c60174729808b000e021c03c84c1163a08c41118bf9000200dc00980d106be307c0b1801706f2342c61040178b2200ac0394013806a0122003c0090022394c04580b1000a10ac016800d183a00e42028043046208b41118bfd177a0a8c00081c709de015c0868ef9000e342c7dd8c131cee2fd40b08cb0800f02642148379021630ac6098b7708be03da002c011005e000c00e8223000200dc025800701f608b4118802d001a014c2f882f108560024002808b01620084202808717fa2ef41518277002e065433180131a6601c40b18a7d05da30aa010c0b1006e0bc45fc8bb904ee005c3318a7d1832100c038815f02422dca00ec043000a007460e40078006020c017801101c6001c0478205004d0026004802101060164072806e8087021c0428b208043010c0018009005e00441bc806300520082031c02f18fd010e017804300c601e4008803318fe2c72031c0090017002c00f4043802200cc60e4009805e003434f8009005e004400f8127004f009c59080851a1a3072013c079010e343458e400980060234008802f005a038c034804300c6013c0418075004e030c05e8009042a0a1c11a4069805e00b404881ad00d23792048ce67005e00b4628408d805e003434f407b80f6023403c8087164d01ee5948c3100f630da046cb2b010a30ca045cba7010e2e8a013c027005a0eba044c0830891020601d8ae4805300a419f40078102001a041c427000d01fe014854e80fb00a450040758052095a037c029037d01a6014817080cf3f3c003406380522f92030c0291421017e0148b6080bb350c0034059805239b202ac6dd000d014e710800680a317b4003404f8bf6001a026c5eb000d012e2eb8006809300a451c404780520d9a021c0290379010601487ce807f00a44cb403d8052293a01dc337000d00660148018806b01a400d401f800e1504003852f0066001c6138035183601ec58f823117f614dc111822d14fa00045dd8c23003e00f400b803b18220a541478c2917e611742868f6a807b001c60d8c2700f62c7c01a8537044608b45dd8a7d1846007c04b8001038e3be41188bfb05e2049c5d2803d0006042a01ec0af00022dd4179815f052a0174614401f8052309c03d8b1f006a00f4178801f024a3594179401f805200f4178840b184e01ec58f823117f6000413b8035003e2e94057812116ea0bcc22d82b906da05ec5c9403d8052309c03d8b1f04622fec0008277006a005c331803b1822049c5d280af0436056c1b5403b84ee00ec0578127174900ee65d86630816086c03a816116ea04945d24035800e309c0088035183601ec58f8e3d00ae08c45a9853d044608b42778bfb00022eec04a8c28806b0044019401f805e010c001801f0e4e2e9200fc035003e2c7a01ac00701c600d45d2810d184e04445ba80031f9a3bb46a1808b010100d600380bd021a150402b401f822a309a005c0990112026c20d800a802b000c23280148037001c29e80e3140a00a44aa802d12d62ae45608d3d01ca3be47198a43089e1b7c487800300361b9c3b48e1d1576007c55e401b8052001c4018aa314861db43478fd70036272a019c003000900c61938006805f1504003402d8a6e001a015c96b138e032c55a4029807e001a012c5a90891008e000876f185e116480140219636304c03d8e53181d00660a581bc802314bc003400f80d23072004c00700120d2405d400d8a7a001a004c0070bf61d641614007801a001c00180e9006a0124017800f00660eb4299803b013a0394030802b00ee029467d8d910d12017c35d8018800f0034008800901c6003c0108033000e000c0178049208e33ec34486830da21a347eb802d18821da402f40098012016200fc5670045005663a848e8013038c007800700660024006813f00a2007a004c00900ce0054003801f804a0b7200ac021000e007c0148015013a1b7a004c00d01ca01840208007000600bc01a802b007601dc04e80310d721af437387070ed238742c9805f001215c42ed821307110086010803c8083010402c402b8042000c025836700a601bc01540418006003402080e5005e0124010803d00c200cc033813f0762001c67d86890d061b44308868d1fae00b401a805100761da402f85db162a14c4109809d1d950106019804100ce020c00340258082001c0f180668047000c2478971206100860118058803301b4018401181ca0182001c0e30005002e66f848e8007006400780190042000c1d780070016003407280b9002202dc02f40218a0e0064006802100060064072853301c2018401284e30aca0eac026857f18b6112402a8047071608cc110852b00be3afc1f985c108de0a7c1768753017e0244088811315f1013600c80610006002c037836700962dc431d8c1318fe04445d0404788920132012c01901ca018400185330042002c012804700de1124299804d80aa010a023c019000614cc0128055089203940308021008608cc282852b18b6013c0ca838b00c5010e5ba8c270226044458f8c7f17490096011801901ca14cc005852b0189) (q (ReplayFast.packedGroup 4 0x12dc005800700b2399c25b8008801700bc0058001096e011c00b8003002a006403d80251ea617dc2488bf71c55002e0018015003e006400640018006004c03f800b00ba0074017801f0002003603e80070022003c006805f00c200a403b806500462eac5c2804517cd002e017800a802700bc005801300ba000c551801b00270f9c0718013005a3bda00ec0030939006e023801b0022005c2668ded0041006e00d80470022000c661802f0066054403d8dd5003a015a00dc05d005e006a011c06d00ee2cca010c02f003201ea000c12b0001007e7778000803b04b400040198466000200bc0510001004e02680008017002c00981550002014478e40138002038c094804d00d5003e1178000801b0884000400b80020144071804d075e014c77a400980321242003c03b000100160188001805e000400f800d0112000c0028011007a0014024806d000e000400f8005009200442dd800f0035001e000801f001a3c0c0338013000e088c000801f018200140048011001a00fc005844d06f2106c2a34013800e088c000801f0182001402480110b760034226841d0836008a005c49f0025001e002800915ca2bd40204005801a00143818001003e0de42264005800a0034000801f00aa1122002c001003e0014060800d0872000400f80050182) (ReplayFast.packedGroup 0 0x280030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22624 : (runProg 6 (evenMask 217) (s22624,get4 s22624 0) p22624).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h63 h64 h84 h93 h102 h106 h108 h109 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u98 := (R (R (R (R u106 (R Z2183 u105 105) 106) u108 108) u110 110) u122 122)
  have u74 := (R (R (R (R u106 (R Z2185 u105 105) 106) u108 108) u110 110) u122 122)
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z440 74)
  have u34 := (R u98 Z1712 98)
  have good : Claims4 f s22624 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4887,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z935,(R (R (R Z5558 u63 63) u93 93) u127 127),Z935,Z935⟩,⟨Z1977,Z7704,Z1977,Z1977⟩,(R u126 Z3305 126)⟩,⟨⟨(R u71 Z318 71),(R (R Z5001 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),(R Z5735 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2252,Z3550⟩,⟨⟨Z535,Z5278,Z535,Z535⟩,⟨Z1378,Z6794,Z1378,Z1378⟩,(R u116 (R u98 Z2589 98) 116),Z3828⟩,⟨⟨(R u71 Z749 71),(R Z5422 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1640,Z7262,Z1640,Z1640⟩,Z2864,Z4742⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4925,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5594,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u71 Z2018 71),(R Z7753 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3359⟩,⟨⟨(R u7 Z335 7),Z5042,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1203 u20 20),Z5800,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R Z2423 u45 45),Z3613⟩,⟨⟨(R u74 Z574 74),(R (R Z5312 u63 63) u127 127),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨Z1426,(R (R Z6844 u28 28) u108 108),Z1426,Z1426⟩,(R u116 Z2647 116),Z3881⟩,⟨⟨Z790,Z5449,Z790,Z790⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z7444 u28 28),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,(R u116 Z2910 116),(R Z4785 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4950,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1053,Z5636,Z1053,Z1053⟩,⟨Z2064,(R Z7827 u108 108),Z2064,Z2064⟩,Z3433⟩,⟨⟨(R u71 Z367 71),Z5202,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1228,(R (R Z5851 u63 63) u127 127),Z1228,Z1228⟩,Z2472,Z3663⟩,⟨⟨Z654,Z5346,Z654,Z654⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6907 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u116 (R u84 Z2712 84) 116),Z4335⟩,⟨⟨Z809,(R (R Z5480 u63 63) u127 127),Z809,Z809⟩,⟨Z1793,Z7538,Z1793,Z1793⟩,(R u121 Z2957 121),(R Z4820 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4974 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,Z5677,Z1108,Z1108⟩,Z2210,Z3500⟩,⟨⟨(R u106 (R u74 Z473 74) 106),(R Z5231 u93 93),(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R Z6727 u108 108),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,(R u121 Z2535 121),Z3762⟩,⟨⟨(R u7 Z713 7),Z5384,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1584,(R Z7192 u28 28),Z1584,Z1584⟩,(R Z2771 u125 125),(R Z4542 u102 102)⟩,⟨⟨Z864,(R Z5509 u93 93),Z864,Z864⟩,⟨(R u98 Z1845 98),(R Z7601 u108 108),(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z3071,(R Z4852 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4891,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z943,(R Z5573 u93 93),Z943,Z943⟩,⟨(R u7 Z1987 7),(R Z7723 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3319⟩,⟨⟨(R u71 Z322 71),(R Z5010 u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R Z5740 u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2262,Z3568⟩,⟨⟨Z543,Z5294,Z543,Z543⟩,⟨Z1385,(R Z6808 u28 28),Z1385,Z1385⟩,Z2613,Z3833⟩,⟨⟨Z764,(R Z5429 u93 93),Z764,Z764⟩,⟨Z1646,(R Z7283 u108 108),Z1646,Z1646⟩,(R Z2875 u127 127),Z4748⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4932,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u84 Z1010 84),(R Z5601 u102 102),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2023 71),(R Z7762 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3380⟩,⟨⟨(R u7 Z339 7),Z5047,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1210,(R (R Z5810 u63 63) u127 127),Z1210,Z1210⟩,(R u109 Z2429 109),Z3619⟩,⟨⟨(R u74 Z584 74),Z5324,(R u74 Z584 74),(R u74 Z584 74)⟩,⟨Z1430,Z6851,Z1430,Z1430⟩,(R u116 Z2694 116),(R (R Z3971 u63 63) u127 127)⟩,⟨⟨Z797,(R Z5455 u102 102),Z797,Z797⟩,⟨(R u106 (R u98 Z1740 98) 106),(R Z7457 u108 108),(R u106 (R u98 Z1740 98) 106),(R u106 (R u98 Z1740 98) 106)⟩,(R u116 Z2916 116),Z4793⟩⟩,⟨⟨⟨Z163,Z4957,Z163,Z163⟩,⟨Z1072,Z5640,Z1072,Z1072⟩,(R Z2077 u102 102),Z3446⟩,⟨⟨Z386,(R Z5208 u93 93),Z386,Z386⟩,⟨(R u57 Z1242 57),(R (R Z5856 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2490,Z3696⟩,⟨⟨(R (R Z673 u10 10) u30 30),(R Z5352 u102 102),(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨(R u126 Z1544 126),(R Z6967 u108 108),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R (R Z2740 u54 54) u61 61),Z4421⟩,⟨⟨(R u1 Z817 1),Z5492,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1813,(R Z7568 u28 28),Z1813,Z1813⟩,(R u57 Z3020 57),Z4832⟩⟩,⟨⟨⟨Z247,Z4979,Z247,Z247⟩,⟨Z1124,(R (R Z5692 u63 63) u127 127),Z1124,Z1124⟩,Z2233,Z3506⟩,⟨⟨(R u106 (R u74 Z485 74) 106),(R Z5236 u102 102),(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,⟨(R u74 Z1322 74),Z6759,(R u74 Z1322 74),(R u74 Z1322 74)⟩,(R u121 Z2544 121),Z3778⟩,⟨⟨(R u7 Z720 7),Z5401,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z7211 u108 108),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R u126 Z2809 126),(R (R Z4618 u63 63) u127 127)⟩,⟨⟨(R u84 Z891 84),(R Z5525 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u98 Z1857 98),Z7615,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4856 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4897 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z948 84),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1995 7),(R Z7736 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3335⟩,⟨⟨(R u71 Z327 71),Z5027,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R Z5745 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z3579⟩,⟨⟨Z553,Z5298,Z553,Z553⟩,⟨Z1389,Z6818,Z1389,Z1389⟩,(R Z2634 u52 52),Z3860⟩,⟨⟨Z775,Z5434,Z775,Z775⟩,⟨Z1654,(R Z7322 u28 28),Z1654,Z1654⟩,Z2888,Z4772⟩⟩,⟨⟨⟨Z88,(R (R Z4936 u63 63) u127 127),Z88,Z88⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R (R Z5607 u63 63) u102 102) u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z2042,Z7777,Z2042,Z2042⟩,Z3386⟩,⟨⟨(R u7 Z343 7),Z5051,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1217,(R (R Z5816 u63 63) u127 127),Z1217,Z1217⟩,(R u109 Z2438 109),Z3645⟩,⟨⟨Z599,(R Z5331 u93 93),Z599,Z599⟩,⟨(R u84 Z1437 84),Z6864,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u116 (R u84 Z2702 84) 116),Z4014⟩,⟨⟨Z801,(R Z5460 u102 102),Z801,Z801⟩,⟨Z1765,(R Z7485 u108 108),Z1765,Z1765⟩,Z2924,(R (R Z4798 u63 63) u127 127)⟩⟩,⟨⟨⟨Z185,Z4962,Z185,Z185⟩,⟨Z1076,(R (R Z5649 u63 63) u127 127),Z1076,Z1076⟩,Z2081,Z3470⟩,⟨⟨(R u1 Z402 1),Z5215,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1270 121),(R (R Z5862 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2503 u108 108) u110 110),Z3729⟩,⟨⟨(R u74 Z684 74),(R (R Z5362 u63 63) u127 127),(R u74 Z684 74),(R u74 Z684 74)⟩,⟨Z1553,(R Z6992 u28 28),Z1553,Z1553⟩,Z2751,Z4458⟩,⟨⟨(R u65 Z845 65),Z5496,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,(R Z7588 u28 28),Z1818,Z1818⟩,(R u57 Z3033 57),(R Z4838 u102 102)⟩⟩,⟨⟨⟨Z287,Z4985,Z287,Z287⟩,⟨Z1128,Z5705,Z1128,Z1128⟩,(R (R Z2238 u105 105) u108 108),Z3522⟩,⟨⟨Z503,Z5249,Z503,Z503⟩,⟨Z1341,(R Z6775 u108 108),Z1341,Z1341⟩,(R u121 Z2551 121),Z3784⟩,⟨⟨(R u71 Z733 71),Z5408,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1606,(R Z7248 u28 28),Z1606,Z1606⟩,Z2825,(R (R Z4692 u63 63) u127 127)⟩,⟨⟨Z899,(R (R Z5535 u93 93) u102 102),Z899,Z899⟩,⟨(R Z1895 u45 45),(R Z7633 u28 28),(R Z1895 u45 45),(R Z1895 u45 45)⟩,(R u126 Z3201 126),Z4872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4902 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z999 84),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2010 71),(R Z7748 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3352⟩,⟨⟨(R u71 Z331 71),Z5038,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1191,(R Z5750 u102 102),Z1191,Z1191⟩,(R u62 (R u46 Z2364 46) 62),Z3594⟩,⟨⟨(R (R Z570 u10 10) u28 28),Z5303,(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨Z1421,(R Z6835 u108 108),Z1421,Z1421⟩,(R u116 Z2642 116),Z3864⟩,⟨⟨Z782,Z5439,Z782,Z782⟩,⟨Z1658,(R Z7407 u108 108),Z1658,Z1658⟩,(R u116 Z2905 116),Z4780⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4941 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,(R (R Z5624 u63 63) u127 127),Z1032,Z1032⟩,⟨Z2054,Z7790,Z2054,Z2054⟩,Z3424⟩,⟨⟨(R u71 Z363 71),(R (R Z5056 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,(R (R Z5842 u63 63) u127 127),Z1222,Z1222⟩,Z2459,Z3653⟩,⟨⟨(R u109 Z632 109),Z5340,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1443,(R Z6874 u108 108),Z1443,Z1443⟩,(R u116 (R u84 Z2708 84) 116),Z4099⟩,⟨⟨Z805,Z5475,Z805,Z805⟩,⟨Z1782,(R Z7524 u28 28),Z1782,Z1782⟩,(R u57 Z2946 57),Z4809⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4968 u93 93) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R Z5660 u102 102),Z1088,Z1088⟩,Z2196,Z3489⟩,⟨⟨(R u65 Z424 65),(R (R Z5221 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1282 u93 93),(R (R Z5871 u63 63) u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,(R u57 Z2509 57),Z3753⟩,⟨⟨(R Z702 u110 110),(R Z5368 u102 102),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1564,(R Z7018 u108 108),Z1564,Z1564⟩,(R Z2766 u125 125),Z4486⟩,⟨⟨(R u65 Z853 65),Z5503,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1836,(R (R Z7593 u28 28) u108 108),Z1836,Z1836⟩,(R u121 Z3058 121),Z4846⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),Z4989,(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,⟨(R u7 Z1137 7),(R Z5719 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2248,Z3545⟩,⟨⟨Z519,(R Z5263 u102 102),Z519,Z519⟩,⟨Z1368,Z6788,Z1368,Z1368⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3805⟩,⟨⟨(R u71 Z742 71),(R (R Z5416 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7254 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2838,(R (R Z4730 u63 63) u127 127)⟩,⟨⟨Z908,(R (R Z5539 u93 93) u102 102),Z908,Z908⟩,⟨(R Z1920 u102 102),(R Z7690 u28 28),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u126 Z3301 126),Z4883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4888 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z938 u20 20),(R Z5566 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1981 7),Z7713,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z319 71),(R Z5006 u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),(R Z5736 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2259,Z3563⟩,⟨⟨Z538,Z5279,Z538,Z538⟩,⟨Z1379,Z6795,Z1379,Z1379⟩,(R u98 Z2596 98),Z3829⟩,⟨⟨(R u71 Z751 71),(R Z5425 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1641,Z7273,Z1641,Z1641⟩,(R Z2872 u127 127),Z4745⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4926 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5595,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u71 Z2019 71),(R Z7754 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3372⟩,⟨⟨(R u7 Z336 7),Z5043,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1205 u20 20),(R (R Z5801 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R Z2425 u45 45) u63 63),Z3614⟩,⟨⟨(R u74 Z575 74),(R Z5316 u102 102),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨Z1427,(R Z6845 u28 28),Z1427,Z1427⟩,(R u116 Z2649 116),Z3923⟩,⟨⟨Z791,Z5450,Z791,Z791⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z7446 u28 28),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,(R u116 Z2911 116),Z4787⟩⟩,⟨⟨⟨Z141,(R (R Z4951 u63 63) u127 127),Z141,Z141⟩,⟨Z1056,(R (R Z5637 u63 63) u127 127),Z1056,Z1056⟩,⟨Z2073,(R Z7829 u108 108),Z2073,Z2073⟩,Z3437⟩,⟨⟨(R u71 Z368 71),Z5203,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1232,(R (R Z5852 u63 63) u127 127),Z1232,Z1232⟩,(R Z2479 u64 64),Z3689⟩,⟨⟨(R u46 Z656 46),Z5347,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u126 Z1539 126),(R Z6913 u108 108),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u116 Z2713 116),Z4352⟩,⟨⟨Z810,Z5488,Z810,Z810⟩,⟨Z1799,Z7547,Z1799,Z1799⟩,(R u121 Z2962 121),(R (R (R Z4825 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4976 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,Z5678,Z1114,Z1114⟩,Z2213,Z3501⟩,⟨⟨(R u106 (R u74 Z476 74) 106),(R Z5233 u93 93),(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z6753,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,(R u121 Z2538 121),Z3763⟩,⟨⟨(R u7 Z714 7),Z5387,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1585,Z7195,Z1585,Z1585⟩,(R u126 Z2800 126),(R (R (R Z4552 u63 63) u102 102) u127 127)⟩,⟨⟨Z882,(R Z5515 u93 93),Z882,Z882⟩,⟨(R u116 (R u98 Z1847 98) 116),Z7604,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4853 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4892,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z944 84),(R Z5574 u93 93),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u7 Z1990 7),(R Z7727 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3326⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5011 u63 63) u102 102) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R Z5741 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2264 u42 42),Z3570⟩,⟨⟨Z545,Z5295,Z545,Z545⟩,⟨Z1386,Z6811,Z1386,Z1386⟩,Z2629,Z3854⟩,⟨⟨Z770,(R (R (R Z5430 u63 63) u93 93) u127 127),Z770,Z770⟩,⟨Z1651,Z7286,Z1651,Z1651⟩,(R Z2876 u127 127),Z4749⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4933,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5602 u102 102),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z2030,(R (R Z7763 u28 28) u108 108),Z2030,Z2030⟩,Z3382⟩,⟨⟨(R u7 Z340 7),Z5048,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1212,Z5812,Z1212,Z1212⟩,(R u109 Z2431 109),Z3620⟩,⟨⟨(R u74 Z586 74),(R (R Z5326 u63 63) u127 127),(R u74 Z586 74),(R u74 Z586 74)⟩,⟨(R u84 Z1431 84),(R Z6852 u108 108),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u116 (R u84 Z2696 84) 116),Z3990⟩,⟨⟨Z798,(R Z5457 u102 102),Z798,Z798⟩,⟨(R u106 (R u98 Z1746 98) 106),(R Z7470 u108 108),(R u106 (R u98 Z1746 98) 106),(R u106 (R u98 Z1746 98) 106)⟩,Z2920,Z4794⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4959,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1073 u93 93),(R (R Z5642 u63 63) u127 127),(R Z1073 u93 93),(R Z1073 u93 93)⟩,(R Z2078 u102 102),Z3449⟩,⟨⟨Z387,Z5210,Z387,Z387⟩,⟨(R u57 Z1245 57),Z5857,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2500,Z3716⟩,⟨⟨(R u74 Z679 74),Z5356,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u126 Z1545 126),(R Z6972 u28 28),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R (R Z2741 u54 54) u61 61),Z4422⟩,⟨⟨(R u1 Z823 1),(R (R Z5493 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1814,Z7577,Z1814,Z1814⟩,(R u57 Z3021 57),Z4834⟩⟩,⟨⟨⟨Z268,(R Z4980 u102 102),Z268,Z268⟩,⟨Z1125,(R (R Z5697 u63 63) u127 127),Z1125,Z1125⟩,Z2234,Z3517⟩,⟨⟨(R u74 (R Z487 u66 66) 74),Z5240,(R u74 (R Z487 u66 66) 74),(R u74 (R Z487 u66 66) 74)⟩,⟨(R u74 Z1326 74),(R Z6760 u108 108),(R u74 Z1326 74),(R u74 Z1326 74)⟩,(R u121 Z2547 121),Z3780⟩,⟨⟨(R u7 Z722 7),(R (R Z5402 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z7217 u28 28),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R u126 Z2813 126),(R (R Z4670 u63 63) u127 127)⟩,⟨⟨(R u84 Z892 84),(R Z5528 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u116 (R u98 Z1860 98) 116),(R Z7623 u108 108),(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,(R u116 Z3106 116),(R (R (R Z4858 u63 63) u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4899,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z952 84),(R (R (R Z5583 u63 63) u93 93) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1996 7),(R (R Z7737 u28 28) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3337⟩,⟨⟨(R u71 Z328 71),(R (R Z5028 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5746 u63 63) u102 102) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R u109 Z2345 109) u110 110) u125 125),Z3589⟩,⟨⟨Z555,Z5299,Z555,Z555⟩,⟨Z1390,(R Z6825 u108 108),Z1390,Z1390⟩,(R Z2635 u52 52),Z3861⟩,⟨⟨Z777,Z5436,Z777,Z777⟩,⟨Z1655,(R Z7357 u28 28),Z1655,Z1655⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4775⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4937,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5618,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2044,(R Z7778 u108 108),Z2044,Z2044⟩,Z3388⟩,⟨⟨(R u7 Z344 7),Z5052,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1219 84),Z5838,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u109 Z2440 109),Z3647⟩,⟨⟨Z620,(R Z5334 u93 93),Z620,Z620⟩,⟨(R u84 Z1438 84),(R Z6865 u108 108),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u116 (R u84 Z2705 84) 116),Z4022⟩,⟨⟨Z802,(R Z5461 u102 102),Z802,Z802⟩,⟨Z1768,(R Z7491 u28 28),Z1768,Z1768⟩,Z2928,Z4801⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4963,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1077,(R (R Z5651 u63 63) u127 127),Z1077,Z1077⟩,(R Z2082 u102 102),Z3471⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z5216,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u121 Z1271 121),(R (R Z5865 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2504 u110 110),Z3742⟩,⟨⟨(R u74 Z689 74),(R Z5364 u102 102),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1554,(R Z6996 u28 28),Z1554,Z1554⟩,Z2757,(R (R Z4466 u63 63) u127 127)⟩,⟨⟨(R u65 Z847 65),(R (R Z5498 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,(R Z7590 u28 28),Z1823,Z1823⟩,(R u57 Z3034 57),Z4840⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4986,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1129,(R (R Z5706 u63 63) u127 127),Z1129,Z1129⟩,(R (R Z2239 u105 105) u108 108),Z3524⟩,⟨⟨Z514,(R (R Z5257 u63 63) u127 127),Z514,Z514⟩,⟨Z1358,Z6782,Z1358,Z1358⟩,Z2556,Z3786⟩,⟨⟨(R u71 Z736 71),Z5409,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1614,(R Z7250 u28 28),Z1614,Z1614⟩,Z2826,(R (R Z4706 u63 63) u127 127)⟩,⟨⟨(R u84 Z901 84),(R (R Z5536 u93 93) u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u109 Z1908 109),(R Z7647 u28 28),(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R u126 Z3203 126),Z4873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4903 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5587 u102 102),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u71 Z2012 71),(R Z7749 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3353⟩,⟨⟨(R u71 Z332 71),Z5039,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1196,(R (R (R Z5751 u63 63) u102 102) u127 127),Z1196,Z1196⟩,(R u62 (R u46 Z2368 46) 62),Z3606⟩,⟨⟨(R Z571 u28 28),(R (R Z5306 u63 63) u127 127),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u84 Z1422 84),(R Z6839 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u116 Z2644 116),Z3866⟩,⟨⟨Z783,Z5440,Z783,Z783⟩,⟨Z1659,(R Z7413 u28 28),Z1659,Z1659⟩,Z2907,Z4782⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4945,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,Z5632,Z1044,Z1044⟩,⟨Z2055,(R Z7791 u108 108),Z2055,Z2055⟩,Z3425⟩,⟨⟨(R u71 Z364 71),Z5196,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1223,(R (R Z5846 u63 63) u127 127),Z1223,Z1223⟩,Z2461,Z3656⟩,⟨⟨(R u109 Z638 109),(R Z5341 u102 102),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1461,Z6875,Z1461,Z1461⟩,(R u116 Z2709 116),Z4114⟩,⟨⟨Z806,Z5476,Z806,Z806⟩,⟨Z1787,(R Z7526 u28 28),Z1787,Z1787⟩,(R u57 Z2947 57),Z4810⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4970 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5661 u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2198,Z3491⟩,⟨⟨(R u65 Z427 65),(R (R Z5224 u93 93) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,(R (R Z5872 u63 63) u127 127),Z1288,Z1288⟩,(R u57 Z2512 57),Z3754⟩,⟨⟨Z705,(R Z5370 u102 102),Z705,Z705⟩,⟨Z1574,(R Z7027 u108 108),Z1574,Z1574⟩,(R Z2767 u125 125),Z4487⟩,⟨⟨(R u65 Z854 65),(R (R Z5505 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1839 u34 34) u52 52),(R Z7594 u28 28),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,(R u121 Z3059 121),Z4847⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4990 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5724 u63 63) u102 102) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2249,Z3546⟩,⟨⟨Z522,(R Z5265 u102 102),Z522,Z522⟩,⟨Z1370,(R Z6789 u108 108),Z1370,Z1370⟩,(R (R (R Z2584 u34 34) u52 52) u58 58),Z3806⟩,⟨⟨(R u71 Z745 71),(R (R Z5417 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1634,(R Z7256 u28 28),Z1634,Z1634⟩,Z2854,(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R Z915 u66 66),(R (R Z5540 u93 93) u102 102),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u46 Z1926 46),(R Z7692 u28 28),(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u126 Z3302 126),Z4884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4889,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5571 u63 63) u93 93) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1984 7),(R Z7714 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u71 Z320 71),(R Z5007 u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5737 u63 63) u102 102) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2260,Z3564⟩,⟨⟨Z540,(R (R Z5284 u63 63) u127 127),Z540,Z540⟩,⟨Z1381,Z6799,Z1381,Z1381⟩,(R u116 (R u98 Z2598 98) 116),Z3830⟩,⟨⟨Z758,(R Z5427 u93 93),Z758,Z758⟩,⟨Z1642,(R Z7274 u108 108),Z1642,Z1642⟩,(R Z2873 u127 127),Z4746⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4928,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1008 84),(R (R Z5597 u63 63) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2021 71),(R (R Z7755 u28 28) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3373⟩,⟨⟨(R u7 Z337 7),Z5044,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1207 u20 20),(R (R Z5806 u63 63) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R Z2426 u63 63),Z3615⟩,⟨⟨Z577,Z5320,Z577,Z577⟩,⟨(R u84 Z1428 84),(R Z6847 u28 28),(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2665,Z3939⟩,⟨⟨Z794,Z5451,Z794,Z794⟩,⟨(R u65 Z1698 65),(R Z7448 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2912,Z4790⟩⟩,⟨⟨⟨Z156,Z4954,Z156,Z156⟩,⟨Z1062,Z5638,Z1062,Z1062⟩,⟨Z2074,(R Z7843 u108 108),Z2074,Z2074⟩,Z3441⟩,⟨⟨(R u71 Z369 71),Z5205,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1235,Z5853,Z1235,Z1235⟩,Z2488,Z3690⟩,⟨⟨(R u46 Z661 46),Z5349,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u126 Z1541 126),(R Z6942 u108 108),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2719,Z4359⟩,⟨⟨Z811,Z5489,Z811,Z811⟩,⟨Z1802,(R Z7548 u108 108),Z1802,Z1802⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),Z4829⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4977 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1121,(R (R Z5679 u63 63) u127 127),Z1121,Z1121⟩,Z2214,Z3503⟩,⟨⟨(R u106 (R u74 Z479 74) 106),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,⟨(R u74 Z1317 74),(R Z6754 u28 28),(R u74 Z1317 74),(R u74 Z1317 74)⟩,(R u121 Z2541 121),Z3775⟩,⟨⟨(R u7 Z716 7),(R (R Z5389 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1600 u93 93),Z7199,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u126 Z2803 126),Z4594⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5520 u63 63) u93 93) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u98 Z1848 98),Z7613,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4854 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4893 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z945 84),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1992 7),(R Z7729 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3328⟩,⟨⟨(R u71 Z325 71),Z5023,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5742 u63 63) u102 102) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u109 Z2336 109),Z3572⟩,⟨⟨Z546,Z5296,Z546,Z546⟩,⟨Z1387,(R Z6814 u108 108),Z1387,Z1387⟩,Z2632,Z3858⟩,⟨⟨Z771,Z5431,Z771,Z771⟩,⟨Z1652,(R Z7287 u108 108),Z1652,Z1652⟩,(R Z2877 u127 127),(R (R Z4750 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4934,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5603 u102 102),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2036,(R (R Z7765 u28 28) u108 108),Z2036,Z2036⟩,Z3384⟩,⟨⟨(R u7 Z341 7),Z5049,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1213 84),(R (R Z5813 u63 63) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2432,Z3642⟩,⟨⟨Z589,(R Z5328 u93 93),Z589,Z589⟩,⟨Z1433,Z6853,Z1433,Z1433⟩,(R u116 (R u84 Z2699 84) 116),Z3997⟩,⟨⟨Z799,(R Z5458 u102 102),Z799,Z799⟩,⟨(R u106 (R u98 Z1752 98) 106),(R Z7479 u108 108),(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,(R u116 Z2921 116),Z4796⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4960,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1074 u93 93),Z5643,(R Z1074 u93 93),(R Z1074 u93 93)⟩,(R Z2079 u102 102),Z3454⟩,⟨⟨(R u1 Z398 1),(R Z5211 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R (R Z5859 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2501 u108 108) u110 110),Z3725⟩,⟨⟨Z680,Z5358,Z680,Z680⟩,⟨(R u126 Z1546 126),Z6987,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R Z2744 u54 54) u61 61),Z4441⟩,⟨⟨(R u65 Z840 65),Z5494,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1815,(R Z7578 u28 28),Z1815,Z1815⟩,(R u57 Z3022 57),Z4836⟩⟩,⟨⟨⟨Z269,Z4982,Z269,Z269⟩,⟨Z1126,(R (R Z5701 u63 63) u127 127),Z1126,Z1126⟩,(R (R Z2236 u105 105) u108 108),Z3519⟩,⟨⟨Z496,(R (R Z5246 u63 63) u127 127),Z496,Z496⟩,⟨(R u74 Z1331 74),Z6761,(R u74 Z1331 74),(R u74 Z1331 74)⟩,(R u121 Z2548 121),Z3782⟩,⟨⟨(R u7 Z723 7),Z5403,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1604 u127 127),Z7222,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u126 Z2816 126),(R (R Z4672 u63 63) u127 127)⟩,⟨⟨(R u84 Z894 84),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1893 u45 45),(R Z7627 u108 108),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u116 Z3115 116),Z4869⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4900 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z969,(R Z5584 u93 93),Z969,Z969⟩,⟨(R u7 Z1997 7),(R Z7738 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3339⟩,⟨⟨(R u71 Z329 71),Z5036,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R Z5748 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z3591⟩,⟨⟨Z564,Z5300,Z564,Z564⟩,⟨Z1391,Z6832,Z1391,Z1391⟩,(R Z2637 u52 52),Z3862⟩,⟨⟨Z779,Z5437,Z779,Z779⟩,⟨Z1656,(R (R Z7358 u28 28) u108 108),Z1656,Z1656⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4777⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4939,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1017 84),Z5619,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2047,Z7779,Z2047,Z2047⟩,Z3390⟩,⟨⟨(R u71 Z361 71),(R (R Z5053 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1220 84),Z5840,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R Z2452 u127 127),Z3649⟩,⟨⟨(R Z621 u45 45),(R Z5335 u93 93),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1439,Z6866,Z1439,Z1439⟩,(R u116 Z2706 116),Z4042⟩,⟨⟨Z803,(R (R (R Z5463 u63 63) u102 102) u127 127),Z803,Z803⟩,⟨Z1771,(R Z7502 u28 28),Z1771,Z1771⟩,(R u57 Z2939 57),Z4806⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4965 u63 63) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1079,(R (R Z5652 u63 63) u127 127),Z1079,Z1079⟩,Z2189,Z3472⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z5217,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u121 Z1276 121),(R (R Z5867 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2506 u108 108) u110 110),Z3750⟩,⟨⟨(R u74 Z690 74),(R Z5366 u102 102),(R u74 Z690 74),(R u74 Z690 74)⟩,⟨Z1558,(R (R Z6997 u28 28) u108 108),Z1558,Z1558⟩,Z2758,Z4478⟩,⟨⟨(R u65 Z849 65),Z5499,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,(R Z7591 u28 28),Z1825,Z1825⟩,(R u121 Z3047 121),Z4842⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u102 102),Z4987,(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨(R u7 Z1132 7),(R (R Z5707 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2241 u105 105),Z3528⟩,⟨⟨Z515,(R Z5261 u102 102),Z515,Z515⟩,⟨(R Z1363 u28 28),(R Z6783 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2560,Z3789⟩,⟨⟨(R u71 Z739 71),(R (R Z5411 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7252 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2832,(R (R Z4708 u63 63) u127 127)⟩,⟨⟨(R u84 Z903 84),(R (R Z5537 u93 93) u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u109 Z1911 109),(R (R Z7648 u28 28) u108 108),(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u126 Z3208 126),Z4874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4922,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1002 84),Z5592,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2013 71),(R (R Z7750 u28 28) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3355⟩,⟨⟨(R u71 Z333 71),Z5040,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1197,(R (R (R Z5752 u63 63) u102 102) u127 127),Z1197,Z1197⟩,(R u46 (R (R Z2370 u42 42) u45 45) 46),Z3610⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z5307,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1424,(R Z6841 u28 28),Z1424,Z1424⟩,(R u116 Z2645 116),Z3868⟩,⟨⟨Z787,(R (R Z5442 u63 63) u127 127),Z787,Z787⟩,⟨(R u1 Z1672 1),(R Z7419 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2908,(R (R Z4783 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4946,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,Z5633,Z1046,Z1046⟩,⟨Z2061,(R Z7793 u108 108),Z2061,Z2061⟩,Z3427⟩,⟨⟨(R u71 Z365 71),(R Z5197 u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1225 84),(R (R Z5849 u63 63) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2463,Z3658⟩,⟨⟨(R Z646 u93 93),Z5343,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6878 u108 108),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u116 (R u84 Z2710 84) 116),(R (R Z4311 u63 63) u127 127)⟩,⟨⟨Z807,Z5477,Z807,Z807⟩,⟨Z1788,(R (R Z7527 u28 28) u108 108),Z1788,Z1788⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4812 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4972 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R (R (R Z5662 u63 63) u102 102) u127 127),Z1103,Z1103⟩,Z2204,Z3495⟩,⟨⟨(R u65 Z430 65),(R Z5226 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6720,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u57 Z2515 57),Z3756⟩,⟨⟨(R u7 Z707 7),(R Z5371 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1578 u63 63),(R Z7033 u108 108),(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R Z2769 u125 125),Z4506⟩,⟨⟨(R u65 Z856 65),(R (R Z5507 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1841 u34 34) u52 52),(R Z7596 u28 28),(R (R Z1841 u34 34) u52 52),(R (R Z1841 u34 34) u52 52)⟩,(R u121 Z3060 121),(R (R Z4848 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4991 u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R Z5732 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2250,Z3547⟩,⟨⟨Z525,(R Z5266 u102 102),Z525,Z525⟩,⟨Z1373,Z6790,Z1373,Z1373⟩,(R (R (R Z2585 u34 34) u54 54) u58 58),Z3823⟩,⟨⟨(R u71 Z746 71),(R Z5419 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1635,Z7258,Z1635,Z1635⟩,Z2855,Z4734⟩,⟨⟨Z917,(R (R (R (R Z5541 u63 63) u93 93) u102 102) u127 127),Z917,Z917⟩,⟨Z1928,(R (R Z7693 u28 28) u108 108),Z1928,Z1928⟩,(R u126 Z3303 126),Z4885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4890,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z942 u20 20),(R Z5572 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1986 7),Z7715,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3318⟩,⟨⟨(R u71 Z321 71),(R Z5009 u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R Z5738 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2261,Z3566⟩,⟨⟨Z541,Z5293,Z541,Z541⟩,⟨Z1384,(R Z6802 u108 108),Z1384,Z1384⟩,(R u116 (R u98 Z2602 98) 116),Z3831⟩,⟨⟨Z761,(R Z5428 u93 93),Z761,Z761⟩,⟨Z1644,Z7275,Z1644,Z1644⟩,Z2874,Z4747⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4931,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5599 u102 102),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u71 Z2022 71),(R (R Z7759 u28 28) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3375⟩,⟨⟨(R u7 Z338 7),(R (R Z5046 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1209 84),Z5807,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u109 Z2428 109),Z3616⟩,⟨⟨(R u74 Z583 74),Z5321,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R u84 Z1429 84),Z6849,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u116 Z2693 116),Z3947⟩,⟨⟨Z796,(R (R Z5453 u63 63) u127 127),Z796,Z796⟩,⟨(R u65 Z1704 65),(R (R Z7449 u28 28) u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2913,Z4792⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4955 u102 102),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1070 u93 93),Z5639,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2076,(R Z7845 u108 108),Z2076,Z2076⟩,Z3443⟩,⟨⟨(R u71 Z370 71),(R (R Z5207 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1239 57),Z5854,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2489,Z3691⟩,⟨⟨(R u46 Z667 46),(R (R Z5351 u63 63) u127 127),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u126 Z1542 126),(R Z6961 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2735,(R (R (R Z4419 u63 63) u93 93) u127 127)⟩,⟨⟨(R u1 Z814 1),Z5491,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,(R Z7557 u108 108),Z1805,Z1805⟩,Z3018,Z4831⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1123,Z5691,Z1123,Z1123⟩,Z2232,Z3505⟩,⟨⟨(R u106 (R u74 Z482 74) 106),Z5235,(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨(R u74 Z1320 74),Z6757,(R u74 Z1320 74),(R u74 Z1320 74)⟩,(R u121 Z2542 121),Z3776⟩,⟨⟨(R u7 Z719 7),Z5397,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1601 u93 93) u127 127),Z7201,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R u126 Z2807 126),Z4614⟩,⟨⟨(R Z887 u20 20),(R (R Z5521 u93 93) u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u116 (R u98 Z1856 98) 116),(R Z7614 u108 108),(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4855 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4894,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z947 84),(R Z5577 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1993 7),(R Z7734 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3333⟩,⟨⟨(R u71 Z326 71),Z5026,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R Z5744 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z3574⟩,⟨⟨Z551,(R (R Z5297 u63 63) u127 127),Z551,Z551⟩,⟨Z1388,Z6815,Z1388,Z1388⟩,Z2633,Z3859⟩,⟨⟨Z774,(R Z5432 u102 102),Z774,Z774⟩,⟨Z1653,(R Z7289 u108 108),Z1653,Z1653⟩,Z2878,Z4769⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4935,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5605 u102 102),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z2041,(R Z7767 u28 28),Z2041,Z2041⟩,Z3385⟩,⟨⟨(R u7 Z342 7),(R (R Z5050 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1215 84),(R (R Z5815 u63 63) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2434,Z3644⟩,⟨⟨(R Z597 u108 108),(R (R Z5329 u93 93) u102 102),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1435 84),Z6855,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u116 (R u84 Z2701 84) 116),Z4002⟩,⟨⟨Z800,(R Z5459 u102 102),Z800,Z800⟩,⟨(R (R u98 (R Z1761 u66 66) 98) u102 102),(R Z7483 u108 108),(R (R u98 (R Z1761 u66 66) 98) u102 102),(R (R u98 (R Z1761 u66 66) 98) u102 102)⟩,(R u116 Z2923 116),Z4797⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4961,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1075 u93 93),(R (R Z5646 u63 63) u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,(R Z2080 u102 102),Z3469⟩,⟨⟨(R u1 Z401 1),Z5213,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1265 121),(R (R Z5861 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2502 u108 108) u110 110),Z3727⟩,⟨⟨(R u74 Z683 74),Z5360,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R Z1547 u93 93),(R Z6988 u108 108),(R Z1547 u93 93),(R Z1547 u93 93)⟩,Z2746,Z4443⟩,⟨⟨(R u65 Z843 65),Z5495,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1816,(R Z7584 u108 108),Z1816,Z1816⟩,(R u57 Z3032 57),(R (R Z4837 u63 63) u127 127)⟩⟩,⟨⟨⟨Z270,Z4984,Z270,Z270⟩,⟨Z1127,(R (R Z5704 u63 63) u127 127),Z1127,Z1127⟩,(R (R Z2237 u105 105) u108 108),Z3521⟩,⟨⟨Z499,(R Z5247 u102 102),Z499,Z499⟩,⟨(R Z1336 u122 122),Z6763,(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R u121 Z2550 121),Z3783⟩,⟨⟨(R u7 Z725 7),(R (R Z5407 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z7244 u108 108),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R Z2821 u102 102),(R (R Z4690 u63 63) u127 127)⟩,⟨⟨Z897,(R (R Z5533 u93 93) u102 102),Z897,Z897⟩,⟨Z1894,(R Z7629 u108 108),Z1894,Z1894⟩,(R (R Z3120 u108 108) u122 122),Z4870⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4901,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z997 84),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2007 71),(R Z7740 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3351⟩,⟨⟨(R u71 Z330 71),Z5037,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,(R (R (R Z5749 u63 63) u102 102) u127 127),Z1182,Z1182⟩,(R u62 (R u46 Z2362 46) 62),Z3593⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R (R Z5302 u63 63) u127 127),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨Z1392,Z6834,Z1392,Z1392⟩,(R u116 Z2640 116),Z3863⟩,⟨⟨Z780,Z5438,Z780,Z780⟩,⟨Z1657,(R Z7366 u108 108),Z1657,Z1657⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4778⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4940,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,Z5621,Z1023,Z1023⟩,⟨Z2052,(R Z7787 u108 108),Z2052,Z2052⟩,Z3422⟩,⟨⟨(R u71 Z362 71),(R (R Z5055 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1221 84),Z5841,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2454,Z3651⟩,⟨⟨(R u109 Z629 109),(R (R (R Z5339 u63 63) u93 93) u127 127),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u84 Z1440 84),(R Z6870 u108 108),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u116 (R u84 Z2707 84) 116),(R (R Z4046 u63 63) u127 127)⟩,⟨⟨Z804,Z5474,Z804,Z804⟩,⟨Z1773,(R Z7522 u28 28),Z1773,Z1773⟩,(R u57 Z2941 57),Z4807⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4967 u93 93),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1082,(R Z5656 u102 102),Z1082,Z1082⟩,Z2194,Z3475⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z5219,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u121 Z1277 121),(R (R Z5868 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2507,Z3752⟩,⟨⟨(R u74 Z695 74),(R Z5367 u102 102),(R u74 Z695 74),(R u74 Z695 74)⟩,⟨Z1559,(R Z7005 u108 108),Z1559,Z1559⟩,Z2761,Z4485⟩,⟨⟨(R u65 Z851 65),(R (R Z5502 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1827,(R Z7592 u28 28),Z1827,Z1827⟩,(R u121 Z3048 121),Z4844⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u102 102),Z4988,(R (R Z296 u66 66) u102 102),(R (R Z296 u66 66) u102 102)⟩,⟨(R u7 Z1135 7),(R Z5718 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2247,Z3530⟩,⟨⟨Z518,(R Z5262 u102 102),Z518,Z518⟩,⟨(R Z1364 u28 28),Z6786,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),Z3803⟩,⟨⟨(R u71 Z740 71),(R (R Z5414 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z7253 u28 28) u108 108),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2837,(R (R Z4726 u63 63) u127 127)⟩,⟨⟨(R u84 Z905 84),(R (R Z5538 u93 93) u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u109 Z1914 109),(R Z7688 u28 28),(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R (R Z4875 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4923 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5593,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u71 Z2016 71),(R Z7751 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3357⟩,⟨⟨Z334,(R (R Z5041 u63 63) u127 127),Z334,Z334⟩,⟨Z1202,Z5797,Z1202,Z1202⟩,Z2401,Z3611⟩,⟨⟨(R u74 Z573 74),(R (R Z5309 u63 63) u127 127),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R u84 Z1425 84),(R Z6843 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u116 Z2646 116),Z3875⟩,⟨⟨Z788,(R Z5443 u102 102),Z788,Z788⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z7440 u108 108),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,(R u116 Z2909 116),Z4784⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4947,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1050,Z5634,Z1050,Z1050⟩,⟨Z2062,(R Z7823 u108 108),Z2062,Z2062⟩,Z3428⟩,⟨⟨(R u71 Z366 71),Z5199,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1226 84),Z5850,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u46 Z2469 46),Z3661⟩,⟨⟨Z652,Z5345,Z652,Z652⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6880 u108 108),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u116 (R u84 Z2711 84) 116),Z4334⟩,⟨⟨Z808,Z5478,Z808,Z808⟩,⟨Z1790,(R Z7535 u108 108),Z1790,Z1790⟩,(R u121 Z2955 121),(R (R Z4815 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4973 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1107,Z5673,Z1107,Z1107⟩,Z2207,Z3498⟩,⟨⟨(R u106 (R u74 Z470 74) 106),(R Z5229 u93 93),(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z6722,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,(R u57 Z2518 57),Z3757⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5372 u63 63) u102 102) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1579 u63 63),Z7191,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R Z2770 u125 125),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨Z859,(R (R Z5508 u63 63) u127 127),Z859,Z859⟩,⟨(R (R Z1842 u34 34) u52 52),Z7600,(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,(R Z3069 u127 127),(R Z4850 u102 102)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4995,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R Z5733 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2251,Z3548⟩,⟨⟨Z529,(R (R (R Z5267 u63 63) u102 102) u127 127),Z529,Z529⟩,⟨Z1375,Z6792,Z1375,Z1375⟩,(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),Z3827⟩,⟨⟨(R u71 Z748 71),(R (R Z5420 u93 93) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1638,(R Z7261 u108 108),Z1638,Z1638⟩,Z2863,Z4739⟩,⟨⟨Z932,(R Z5553 u93 93),Z932,Z932⟩,⟨(R u46 Z1939 46),(R Z7701 u108 108),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u126 Z3304 126),Z4886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22624 ok22624)
