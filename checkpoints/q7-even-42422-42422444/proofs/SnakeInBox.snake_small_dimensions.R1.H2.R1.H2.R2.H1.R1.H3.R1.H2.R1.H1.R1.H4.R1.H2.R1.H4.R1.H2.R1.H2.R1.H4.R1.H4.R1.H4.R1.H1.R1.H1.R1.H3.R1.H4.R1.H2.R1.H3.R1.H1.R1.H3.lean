import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s41441 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195179) (lf 855785095276511268) (lf 57349)) (node (lf 15369347237) (lf 8486367048604578218008) (lf 15369347237) (lf 15369347237)) (node (lf 1153027620231151792) (lf 105565599039546) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6510223393) (lf 1103500665089097736) (lf 6510223393) (lf 6510223393))) (node (node (lf 106507) (lf 3408215) (lf 882809985938522174) (lf 106507)) (node (lf 1417261) (lf 8412535047308448284716) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 8486466149786613104704) (lf 48933166948361) (lf 48933166948361)) (node (lf 2040037) (lf 16844980256) (lf 2040037) (lf 2040037))) (node (node (lf 14161240211) (lf 1116987274916986924) (lf 14161240211) (lf 14161240211)) (node (lf 16174686353) (lf 100067638165556) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 981902372551442516) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 1130522265537675312) (lf 974947) (lf 974947))) (node (node (lf 12684796045) (lf 1026943867054456839) (lf 12684796045) (lf 12684796045)) (node (lf 12953526425) (lf 864791189650931766) (lf 12953526425) (lf 12953526425)) (node (lf 103971162662587912732344344) (lf 125358956118106) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17248952545) (lf 6493992579054663139336) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1335429) (lf 3473717) (lf 972878685722574886) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 1053925882802634776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15235375299) (lf 12482936890) (lf 15235375299) (lf 15235375299)) (node (lf 7181459491) (lf 1103490769752735756) (lf 7181459491) (lf 7181459491))) (node (node (lf 11611021453) (lf 3359079) (lf 11611021453) (lf 11611021453)) (node (lf 8707709976289488486540) (lf 900814489111822380) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 58829979607107) (lf 123158187999296) (lf 58829979607107) (lf 58829979607107)) (node (lf 129207851638955) (lf 134701180911652) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 12147925125) (lf 1026920777309929483) (lf 12147925125) (lf 12147925125)) (node (lf 12282388643) (lf 8855301945472603127860) (lf 12282388643) (lf 12282388643)) (node (lf 5704933397) (lf 1117015860944044116) (lf 5704933397) (lf 5704933397)) (node (lf 2056403) (lf 134705074077790) (lf 2056403) (lf 2056403))) (node (node (lf 1564831) (lf 15704342539) (lf 1564831) (lf 1564831)) (node (lf 9224227824150620029082) (lf 981884780365381686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794139) (lf 8855491120846208843872) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 7305766411889671651336) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 855785096081817648) (lf 4630618117)) (node (lf 1515687) (lf 8486511163792654336024) (lf 1515687) (lf 1515687)) (node (lf 1630279) (lf 9150593969139103825978) (lf 1630279) (lf 1630279)) (node (lf 195719848296484) (lf 134700107169812) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1695883) (lf 3539313) (lf 1695883) (lf 1695883)) (node (lf 12819243183) (lf 8634040091381441675308) (lf 12819243183) (lf 12819243183)) (node (lf 15906463885) (lf 981894675970031688) (lf 15906463885) (lf 15906463885)) (node (lf 1957999) (lf 1103492970520854566) (lf 1957999) (lf 1957999))) (node (node (lf 48930482233365) (lf 105558753935371) (lf 48930482233365) (lf 48930482233365)) (node (lf 9002839869819446395028) (lf 12080283700) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881991) (lf 16643981396) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130791) (lf 1130522266879852612) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422855203) (lf 7084360455804573614104) (lf 3422855203) (lf 3422855203)) (node (lf 35738356244511) (lf 8265123229802647207990) (lf 35738356244511) (lf 35738356244511)) (node (lf 794715) (lf 8855491124144743727206) (lf 794715) (lf 794715)) (node (lf 3326221) (lf 828759097855049740) (lf 3326221) (lf 3326221)))) (node (node (node (lf 319495) (lf 3490121) (lf 107764488208452) (lf 319495)) (node (lf 90068884478223274941366282) (lf 131951596797976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127008023044291) (lf 8265042170506912530496) (lf 127008023044291) (lf 127008023044291)) (node (lf 16040911015) (lf 1130534358689366042) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731940489) (lf 3383707) (lf 9731940489) (lf 9731940489)) (node (lf 11216124835161333678124) (lf 8634103141776224976940) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7449731143) (lf 9150566955237920948296) (lf 7449731143) (lf 7449731143)) (node (lf 1080995317913796814) (lf 134701583564842) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 50031738740763) (lf 131948912214027) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115288719541) (lf 8486529193584326639668) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106603545) (lf 126458199326806) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056427) (lf 1130534361910591562) (lf 2056427) (lf 2056427))) (node (node (lf 29140078338053) (lf 100065759117336) (lf 29140078338053) (lf 29140078338053)) (node (lf 864796144299262110) (lf 125356540198966) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 122610245099727) (lf 1130494775062216712) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178785) (lf 909828290133966874) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548869) (lf 3391789) (lf 1071957877390688292) (lf 548869)) (node (lf 99517413499013) (lf 900803493995544600) (lf 99517413499013) (lf 99517413499013)) (node (lf 4765294659) (lf 8486403096093294919738) (lf 4765294659) (lf 4765294659)) (node (lf 15101313240) (lf 1103512759717183496) (lf 15101313240) (lf 15101313240))) (node (node (lf 1155211) (lf 3277145) (lf 7969903271426765963326) (lf 1155211)) (node (lf 26941055082509) (lf 7379535393577343860780) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512069) (lf 117660629778496) (lf 13490512069) (lf 13490512069)) (node (lf 1974473) (lf 134706147213344) (lf 1974473) (lf 1974473))) (node (node (lf 46732801122323) (lf 981883680853491723) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959857203) (lf 8043618184630142189620) (lf 3959857203) (lf 3959857203)) (node (lf 5839151171) (lf 1053959967663112276) (lf 5839151171) (lf 5839151171)) (node (lf 679987) (lf 1130534360165761072) (lf 679987) (lf 679987))) (node (node (lf 103364428988556) (lf 1117015860944044039) (lf 103364428988556) (lf 103364428988556)) (node (lf 9150449853405433594008) (lf 8486367065097252634678) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 136903762043081) (lf 126458467762266) (lf 136903762043081) (lf 136903762043081)) (node (lf 3162371) (lf 7010510420318724866056) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3424567) (lf 8781505954281794551846) (lf 1597579)) (node (lf 12282355879) (lf 8043744270026546003992) (lf 12282355879) (lf 12282355879)) (node (lf 55530236715075) (lf 8855401027962940342330) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369789603) (lf 137998105182220) (lf 15369789603) (lf 15369789603))) (node (node (lf 1417357) (lf 3391851) (lf 1417357) (lf 1417357)) (node (lf 3288719403) (lf 963864884029325356) (lf 3288719403) (lf 3288719403)) (node (lf 99740291233317385788735498) (lf 9150611986836148224064) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224435015574619766954) (lf 1130534359360454692) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 12282224793) (lf 900822184887795723) (lf 12282224793) (lf 12282224793)) (node (lf 6863008549520194945170) (lf 8043681235024925491252) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48933972254741) (lf 1080989262411497556) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 1103490773108179006) (lf 1728691) (lf 1728691))) (node (node (lf 53330676293663) (lf 6641602569237720039448) (lf 53330676293663) (lf 53330676293663)) (node (lf 12685107381) (lf 1053942375477051446) (lf 12685107381) (lf 12685107381)) (node (lf 6107586587) (lf 131956428636256) (lf 6107586587) (lf 6107586587)) (node (lf 3383707) (lf 7305793433487435923464) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 1071957878195994672) (lf 9463472261)) (node (lf 12416491657) (lf 123155503644696) (lf 12416491657) (lf 12416491657)) (node (lf 56630687948871) (lf 8855464078357723643962) (lf 56630687948871) (lf 56630687948871)) (node (lf 15369543845) (lf 1130493676758532122) (lf 15369543845) (lf 15369543845))) (node (node (lf 927837191354318986) (lf 3506547) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 16040452267) (lf 8265123224305089069100) (lf 16040452267) (lf 16040452267)) (node (lf 15839346828) (lf 1080973869248577608) (lf 15839346828) (lf 15839346828)) (node (lf 62129856897103) (lf 1103500667102363686) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1261056275853246472) (lf 1008911878976176192) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 11437512784544503578662) (lf 117659824472116) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564384967) (lf 119861129461846) (lf 14564384967) (lf 14564384967)) (node (lf 16577781943) (lf 1103492972668338246) (lf 16577781943) (lf 16577781943))) (node (node (lf 11476967587) (lf 8264952076524132401176) (lf 11476967587) (lf 11476967587)) (node (lf 96111964126363120197550110) (lf 8855419040162426601526) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690034775) (lf 136354877866086) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260687) (lf 972878683977744396) (lf 3260687) (lf 3260687)))) (node (node (node (lf 79791760533807327459983364) (lf 3342667) (lf 108863999836230) (lf 79791760533807327459983364)) (node (lf 102815948431523) (lf 7379508371979579588652) (lf 102815948431523) (lf 102815948431523)) (node (lf 1035945575462789314) (lf 963875879145603136) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 131407143297191) (lf 137999849668640) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1204243) (lf 864774695634010123) (lf 1204243) (lf 1204243)) (node (lf 11216124835161333661712) (lf 126455380754476) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16040714443) (lf 9150593976835685220424) (lf 16040714443) (lf 16040714443)) (node (lf 1080995317645164718) (lf 1130534359763107882) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10404369013426501148682) (lf 688139) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12953526455) (lf 128654940913716) (lf 12953526455) (lf 12953526455)) (node (lf 48934106505241) (lf 9150666042126304673878) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056429) (lf 138003608223824) (lf 2056429) (lf 2056429))) (node (node (lf 10773132750418740527108) (lf 8264979098121896673304) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 35738356162593) (lf 128655075131446) (lf 35738356162593) (lf 35738356162593)) (node (lf 1008928926708973726) (lf 1130500272620437512) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3326241) (lf 101166075904032) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 286731) (lf 3178801) (lf 828755801064947750) (lf 286731)) (node (lf 8412526040113556504708) (lf 8486403077401597247512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13356277955) (lf 963872580610719802) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 1130493675819008012) (lf 1859683) (lf 1859683))) (node (node (lf 1155085) (lf 3318163) (lf 891820483728162884) (lf 1155085)) (node (lf 1351106279510409228) (lf 8486340038001930223660) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13490512009) (lf 8634058116775067467840) (lf 13490512009) (lf 13490512009)) (node (lf 61030076801067) (lf 1103478676735262756) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 10182981044251920580612) (lf 12080734260) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3691405347) (lf 102266661453876) (lf 3691405347) (lf 3691405347)) (node (lf 102157552558725185994768402) (lf 1026940568519524436) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007267) (lf 134703463465030) (lf 2007267) (lf 2007267))) (node (node (lf 4228128799) (lf 15301640199) (lf 4228128799) (lf 4228128799)) (node (lf 1414164371814629402) (lf 8265042165009354391606) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123709622395033) (lf 9150666044325327929434) (lf 123709622395033) (lf 123709622395033)) (node (lf 3227907) (lf 855785093397463048) (lf 3227907) (lf 3227907)))) (node (node (node (lf 873787397950750852) (lf 3440955) (lf 855785095679164458) (lf 873787397950750852)) (node (lf 11879637157) (lf 8634040080386325397528) (lf 11879637157) (lf 11879637157)) (node (lf 11953868501719538221060) (lf 8634058113476532584506) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15772442819) (lf 1103472078591655956) (lf 15772442819) (lf 15772442819))) (node (node (lf 647215) (lf 3244399) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 1035922479140995116) (lf 3154468903) (lf 3154468903)) (node (lf 14698504387) (lf 126456722931776) (lf 14698504387) (lf 14698504387)) (node (lf 1941739) (lf 134702523793446) (lf 1941739) (lf 1941739))) (node (node (lf 14429905055) (lf 1026922976333217803) (lf 14429905055) (lf 14429905055)) (node (lf 169328347856916) (lf 963869282075836468) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232775721031) (lf 1080990361923141716) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007221) (lf 138001460625470) (lf 2007221) (lf 2007221))) (node (node (lf 10625756950164884619280) (lf 774702704428941336) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12953559213) (lf 8043744286519220420662) (lf 12953559213) (lf 12953559213)) (node (lf 122610245066955) (lf 9150621013826612281444) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260681) (lf 891787498379329544) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 7969876242132420296752) (lf 10000375941)) (node (lf 1515697) (lf 125354526933016) (lf 1515697) (lf 1515697)) (node (lf 98531217821735768226848774) (lf 8855473085556978401338) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808136231) (lf 138001058578458) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288473613) (lf 3424633) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 9150566939844758159404) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465227) (lf 8265105225299742343240) (lf 5436465227) (lf 5436465227)) (node (lf 110620845065368920025317422) (lf 1130534359494672422) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14563877013) (lf 963880277192015879) (lf 14563877013) (lf 14563877013)) (node (lf 105015777091751) (lf 9150566944242804670516) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134471) (lf 9150593984532266614870) (lf 14430134471) (lf 14430134471)) (node (lf 206716307161176) (lf 1103500669249847366) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013854883) (lf 819738700702728216) (lf 12013854883) (lf 12013854883)) (node (lf 106115691405471) (lf 8486511180285328752694) (lf 106115691405471) (lf 106115691405471)) (node (lf 12913153249393756454942) (lf 136355548954736) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195157) (lf 8191327223218675843084) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10268778629) (lf 3260753) (lf 972888582535184458) (lf 10268778629)) (node (lf 129204361715875) (lf 8486313016404165951532) (lf 129204361715875) (lf 129204361715875)) (node (lf 44535120453701) (lf 1035933474257272896) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892581) (lf 16845832224) (lf 1892581) (lf 1892581))) (node (node (lf 1220755) (lf 1080947480969019403) (lf 1220755) (lf 1220755)) (node (lf 16174686383) (lf 131952938975276) (lf 16174686383) (lf 16174686383)) (node (lf 1071978770998051014) (lf 125357748158536) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 202317723713616) (lf 1130507971886301232) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 12550627475) (lf 1035947767908483083) (lf 12550627475) (lf 12550627475)) (node (lf 16711622839) (lf 837769591886659638) (lf 16711622839) (lf 16711622839)) (node (lf 53332287332377) (lf 8634085152666482901082) (lf 53332287332377) (lf 53332287332377)) (node (lf 2105533) (lf 1130534362850115672) (lf 2105533) (lf 2105533))) (node (node (lf 11611185315) (lf 8855274908481676066840) (lf 11611185315) (lf 11611185315)) (node (lf 106115691421873) (lf 7379562422871689527354) (lf 106115691421873) (lf 106115691421873)) (node (lf 1843297) (lf 1130507969201946632) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 108863999754272) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548899) (lf 3309873) (lf 882806693175001126) (lf 548899)) (node (lf 10846928735012479320070) (lf 963853888913047576) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13624729795) (lf 1035930175722389562) (lf 13624729795) (lf 13624729795)) (node (lf 6778806307) (lf 1103478675124649996) (lf 6778806307) (lf 6778806307))) (node (node (lf 1206988890464952330) (lf 3424613) (lf 972886377069412422) (lf 1206988890464952330)) (node (lf 97318390243469) (lf 864785692092792876) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564270217) (lf 8412724209487914467392) (lf 14564270217) (lf 14564270217)) (node (lf 1630363545428901930) (lf 1103489671851704356) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 12147925139) (lf 1008906378532012039) (lf 12147925139) (lf 12147925139)) (node (lf 12550840499) (lf 8043645206227906461748) (lf 12550840499) (lf 12550840499)) (node (lf 14698569923) (lf 1026943867054456916) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 16443179088) (lf 2023651) (lf 2023651))) (node (node (lf 6375858207) (lf 15435874315) (lf 6375858207) (lf 6375858207)) (node (lf 105015911276699) (lf 8855337975369133785142) (lf 105015911276699) (lf 105015911276699)) (node (lf 1117015867454570648) (lf 9150612004428334268512) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3293443) (lf 101164197216264) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3309887) (lf 972878685991010346) (lf 2483101701)) (node (lf 12416589991) (lf 8412697165899917639704) (lf 12416589991) (lf 12416589991)) (node (lf 15369576645) (lf 8412724206189379584058) (lf 15369576645) (lf 15369576645)) (node (lf 55531981545509) (lf 1103478675661520916) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1433745) (lf 3408241) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 11543412780) (lf 7449468967) (lf 7449468967)) (node (lf 129207314800843) (lf 9150666030031676768320) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177901) (lf 1103489671985922086) (lf 16175177901) (lf 16175177901))) (node (node (lf 117659959279768) (lf 12482723851) (lf 117659959279768) (lf 117659959279768)) (node (lf 99517816152213) (lf 1035926877187506228) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104419557713788998) (lf 1117021358502264916) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121147447) (lf 1130512371275055172) (lf 8121147447) (lf 8121147447))) (node (node (lf 10625756967207516176400) (lf 8633850929201975492632) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 1548461) (lf 8634040096878999814198) (lf 1548461) (lf 1548461)) (node (lf 1126021967331868874) (lf 128658162139236) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3195149) (lf 972852292208951304) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221666949) (lf 3260743) (lf 104465953325118) (lf 13221666949)) (node (lf 1400875) (lf 126454038577176) (lf 1400875) (lf 1400875)) (node (lf 127007083520195) (lf 131953878499386) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040911075) (lf 1130514567479771162) (lf 16040911075) (lf 16040911075))) (node (node (lf 5435957257) (lf 3539321) (lf 5435957257) (lf 5435957257)) (node (lf 62126769446957) (lf 8634085127377715462188) (lf 62126769446957) (lf 62126769446957)) (node (lf 5302214727) (lf 9150548940839411433544) (lf 5302214727) (lf 5302214727)) (node (lf 132507192090831) (lf 1130507971483648042) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 119307280490633) (lf 125351037141003) (lf 119307280490633) (lf 119307280490633)) (node (lf 12282388647) (lf 8634085131775761973300) (lf 12282388647) (lf 12282388647)) (node (lf 1777753) (lf 8855464093750886432854) (lf 1777753) (lf 1777753)) (node (lf 16712130777) (lf 1130534361642156102) (lf 16712130777) (lf 16712130777))) (node (node (lf 1351717) (lf 8412535036313332006936) (lf 1351717) (lf 1351717)) (node (lf 105015911309471) (lf 123157516910646) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025195727) (lf 134699301470216) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162395) (lf 1071957876316946452) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13490069641) (lf 3277139) (lf 130854232637520) (lf 13490069641)) (node (lf 8633859947400709554314) (lf 819749695819005996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453641) (lf 12885590080) (lf 44535120453641) (lf 44535120453641)) (node (lf 2040039) (lf 138001997414432) (lf 2040039) (lf 2040039))) (node (node (lf 1269907) (lf 837764092583575563) (lf 1269907) (lf 1269907)) (node (lf 106114751766673) (lf 8043600170231632674868) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396644407632502259728) (lf 9150639012831959007304) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17248952559) (lf 1130514568956166192) (lf 17248952559) (lf 17248952559))) (node (node (lf 120409073868947) (lf 1117012563684425818) (lf 120409073868947) (lf 120409073868947)) (node (lf 136902151184565) (lf 8633913996089433210934) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526963769417) (lf 8486529214475047567450) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153058959936815292) (lf 6493884492663606050824) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 125905692565667) (lf 7896071238244798824472) (lf 125905692565667) (lf 125905692565667)) (node (lf 141300197695665) (lf 8412580091001303466042) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332690018337) (lf 1103492968507588616) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260711) (lf 122058139484192) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 90117) (lf 3244331) (lf 882806693040783396) (lf 90117)) (node (lf 12148056197) (lf 8633941001194523066392) (lf 12148056197) (lf 12148056197)) (node (lf 1153027620231119024) (lf 900822185693216826) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 53332287299617) (lf 1130522262853320712) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 221195) (lf 3424599) (lf 7969876249829001691198) (lf 221195)) (node (lf 26941055131685) (lf 8633895976193365557292) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933703852041) (lf 8634040102376557953088) (lf 48933703852041) (lf 48933703852041)) (node (lf 1876169) (lf 134704670638112) (lf 1876169) (lf 1876169))) (node (node (lf 1220629) (lf 11543085063) (lf 1220629) (lf 1220629)) (node (lf 8855301943827497320592) (lf 7084387492795500675124) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5839167571) (lf 1008923970718318676) (lf 5839167571) (lf 5839167571)) (node (lf 974899) (lf 1103503966308384816) (lf 974899) (lf 974899))) (node (node (lf 10335977612) (lf 1026943867054456843) (lf 10335977612) (lf 10335977612)) (node (lf 16711688377) (lf 7896071254737473241142) (lf 16711688377) (lf 16711688377)) (node (lf 123709622509769) (lf 8634112174264247173210) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248952513) (lf 7969732104954111623176) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1597573) (lf 3522869) (lf 999900283486847014) (lf 1597573)) (node (lf 11745419427) (lf 1080947480969510936) (lf 11745419427) (lf 11745419427)) (node (lf 8338874188302428700867) (lf 8412679170193105797178) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 1130512367516958732) (lf 15504023779) (lf 15504023779))) (node (node (lf 11610988677) (lf 3424615) (lf 11610988677) (lf 11610988677)) (node (lf 8707709974640019669132) (lf 7896107278036934131756) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12175256455500754599946) (lf 8486529200181396406336) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9224444023324234498250) (lf 137999715794980) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 810731505810817156) (lf 1080963973643681799) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12282388627) (lf 9150449850652492824628) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 15033172052) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056371) (lf 138003608961118) (lf 2056371) (lf 2056371))) (node (node (lf 1826975) (lf 16107044875) (lf 1826975) (lf 1826975)) (node (lf 9224227824150619963546) (lf 1008906378532257846) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6376087627) (lf 9150639026026098540640) (lf 6376087627) (lf 6376087627)) (node (lf 3482023) (lf 855758701360300040) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 3473729) (lf 891813893100847152) (lf 2483200005)) (node (lf 1368201) (lf 8634085116382599184408) (lf 1368201) (lf 1368201)) (node (lf 47833655337027) (lf 123157785346106) (lf 47833655337027) (lf 47833655337027)) (node (lf 15369789637) (lf 137998642053140) (lf 15369789637) (lf 15369789637))) (node (node (lf 1433759) (lf 3359091) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 8855401020266358947884) (lf 16040468655) (lf 16040468655)) (node (lf 15906414733) (lf 1008916274136907848) (lf 15906414733) (lf 15906414733)) (node (lf 62129856929895) (lf 1130514568285077542) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 48929945329673) (lf 105562445086784) (lf 48929945329673) (lf 48929945329673)) (node (lf 9002857884217955877012) (lf 8043744285419708792884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653084887) (lf 8412697199984778100822) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712130775) (lf 1103503967650562116) (lf 16712130775) (lf 16712130775))) (node (node (lf 2886000675) (lf 7379508360984463310872) (lf 2886000675) (lf 2886000675)) (node (lf 35738356211759) (lf 8412697182392592056374) (lf 35738356211759) (lf 35738356211759)) (node (lf 745557) (lf 128658296356966) (lf 745557) (lf 745557)) (node (lf 3162383) (lf 855785093665898508) (lf 3162383) (lf 3162383)))) (node (node (node (lf 581639) (lf 3162443) (lf 972885284000301124) (lf 581639)) (node (lf 90068884532267570048622602) (lf 136349643374616) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 127008023109831) (lf 8486403099391829803072) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 134701180551200) (lf 16577781959) (lf 16577781959))) (node (node (lf 11879456909) (lf 774702701744422923) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914795126800) (lf 8855464070661142249516) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7449862223) (lf 119860189937736) (lf 7449862223) (lf 7449862223)) (node (lf 1080995317913796782) (lf 138000118448170) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 50031738707987) (lf 131950724382804) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416639157) (lf 8855464075059188760628) (lf 12416639157) (lf 12416639157)) (node (lf 66526963769431) (lf 8855491115348650704982) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056411) (lf 134704670638160) (lf 2056411) (lf 2056411))) (node (node (lf 55528894341157) (lf 7379535382582227583000) (lf 55528894341157) (lf 55528894341157)) (node (lf 864796144030826654) (lf 8855473083357955145782) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610245099679) (lf 1103475376321282056) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211553) (lf 101165405175834) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 155655) (lf 3440941) (lf 7969849213937586257956) (lf 155655)) (node (lf 125906229502117) (lf 7896107267041817853976) (lf 125906229502117) (lf 125906229502117)) (node (lf 5033730115) (lf 8633977048683239768122) (lf 5033730115) (lf 5033730115)) (node (lf 140752589668568) (lf 1130534357481406472) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 1269899) (lf 3359067) (lf 972881979022901310) (lf 1269899)) (node (lf 1351106279510458404) (lf 837764094328520748) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 110514274869385) (lf 8265123235300205346880) (lf 110514274869385) (lf 110514274869385)) (node (lf 2040009) (lf 138004682096672) (lf 2040009) (lf 2040009))) (node (node (lf 46732801155093) (lf 1026919677798285323) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187619) (lf 8264979113515059462196) (lf 3557187619) (lf 3557187619)) (node (lf 5839151123) (lf 1080981565829988436) (lf 5839151123) (lf 5839151123)) (node (lf 1666396739890462770) (lf 134702926594110) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12617678988) (lf 15033524320) (lf 12617678988) (lf 12617678988)) (node (lf 1531963) (lf 8855301946572114755638) (lf 1531963) (lf 1531963)) (node (lf 119311441666201) (lf 8855491117547673960538) (lf 119311441666201) (lf 119311441666201)) (node (lf 3187075) (lf 8781397851398063046664) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3522871) (lf 8781532975879558823974) (lf 1335443)) (node (lf 15503646887) (lf 8265105198911463276568) (lf 15503646887) (lf 15503646887)) (node (lf 55531042021443) (lf 117660227125306) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772475619) (lf 1103500665357533196) (lf 15772475619) (lf 15772475619))) (node (node (lf 253969) (lf 3441003) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 981879282807242796) (lf 3288719399) (lf 3288719399)) (node (lf 13893198019) (lf 125357211287616) (lf 13893198019) (lf 13893198019)) (node (lf 9224444022773874507946) (lf 1130496976098770982) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 14429708441) (lf 102260219002891) (lf 14429708441) (lf 14429708441)) (node (lf 1482805) (lf 8486403092794760036404) (lf 1482805) (lf 1482805)) (node (lf 5704818709) (lf 1117018059967332436) (lf 5704818709) (lf 5704818709)) (node (lf 9224480056518695862450) (lf 1130512370872401982) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 35736342700049) (lf 6715389545532692463640) (lf 35736342700049) (lf 35736342700049)) (node (lf 12685107373) (lf 1080963973643927606) (lf 12685107373) (lf 12685107373)) (node (lf 6107521051) (lf 136354475212896) (lf 6107521051) (lf 6107521051)) (node (lf 3178761) (lf 882780299124572168) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 7305766433879904206896) (lf 10000343173)) (node (lf 1515685) (lf 8486529178191163850776) (lf 1515685) (lf 1515685)) (node (lf 98530627489893313900199942) (lf 9150611983537613340730) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074083391570215076) (lf 1130494776270176282) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 8412697176895033917484) (lf 12819226791) (lf 12819226791)) (node (lf 129755929673868) (lf 1117002666804412488) (lf 129755929673868) (lf 129755929673868)) (node (lf 62129856897071) (lf 1103503965637296166) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1261056276323049480) (lf 1026926274868150283) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 1396180759832092722) (lf 8412697181293080428596) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 16577667287) (lf 8412724221582542372950) (lf 16577667287) (lf 16577667287)) (node (lf 16577650871) (lf 1130514570432561222) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013838499) (lf 8486313005409049673752) (lf 12013838499) (lf 12013838499)) (node (lf 11732412989545260630046) (lf 9150566945342316298294) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690034719) (lf 9150666053121420951658) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293455) (lf 1071957875780075532) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9740205138888510980100) (lf 3178833) (lf 972886383511928902) (lf 9740205138888510980100)) (node (lf 129204227498147) (lf 810742496564248620) (lf 129204227498147) (lf 129204227498147)) (node (lf 1035945575865450695) (lf 981890277923520576) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 9076870067985174806694) (lf 138000118136864) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812111379) (lf 1026904284635267083) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 9150638997438796218412) (lf 11879702701) (lf 11879702701)) (node (lf 14966972615) (lf 123158724870216) (lf 14966972615) (lf 14966972615)) (node (lf 1076488969238724782) (lf 134702523875376) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 85232590957989897410068490) (lf 1026938369496236043) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115288719513) (lf 9150666023434607001652) (lf 106115288719513) (lf 106115288719513)) (node (lf 66526426882073) (lf 131955757547606) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056381) (lf 138004682096720) (lf 2056381) (lf 2056381))) (node (node (lf 10773348927599370608674) (lf 8412553050711841521688) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 175926223028272) (lf 9150666024534118629430) (lf 175926223028272) (lf 175926223028272)) (node (lf 1008928926708908190) (lf 134702523547656) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178789) (lf 101166210138144) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548875) (lf 3211569) (lf 828759099599880230) (lf 548875)) (node (lf 1368103) (lf 8633977029991542095896) (lf 1368103) (lf 1368103)) (node (lf 13624713411) (lf 981886979388637242) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 1103473177566429196) (lf 6913040483) (lf 6913040483))) (node (node (lf 9887652990688889487364) (lf 3514795) (lf 7969885260326791331908) (lf 9887652990688889487364)) (node (lf 97318390292645) (lf 8633913990591875072044) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270277) (lf 8855419045659984740416) (lf 14564270277) (lf 14564270277)) (node (lf 61030076604459) (lf 1130500274499485732) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10182981059645083369476) (lf 100061195714567) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3691405331) (lf 7379562419573154644020) (lf 3691405331) (lf 3691405331)) (node (lf 14698602707) (lf 1053962166686400596) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 138001998348358) (lf 2007251) (lf 2007251))) (node (node (lf 6375612447) (lf 15301640203) (lf 6375612447) (lf 6375612447)) (node (lf 1414162721943142426) (lf 8412616117599299239990) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136904298930329) (lf 131956025983066) (lf 136904298930329) (lf 136904298930329)) (node (lf 3252619) (lf 882806691161735176) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1089541) (lf 3473723) (lf 882806693443436586) (lf 1089541)) (node (lf 12416508069) (lf 8855401009271242670104) (lf 12416508069) (lf 12416508069)) (node (lf 11953940559313576148996) (lf 8855419042361449857082) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15772442787) (lf 1103473178103300116) (lf 15772442787) (lf 15772442787))) (node (node (lf 81605370723245044590002182) (lf 3285391) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 1053936877918912556) (lf 4228243499) (lf 4228243499)) (node (lf 15772246211) (lf 8855491103254022799424) (lf 15772246211) (lf 15772246211)) (node (lf 15906726061) (lf 138001058676774) (lf 15906726061) (lf 15906726061))) (node (node (lf 100066162573458) (lf 1053944574500093963) (lf 100066162573458) (lf 100066162573458)) (node (lf 1387137825643986964) (lf 981883680853753908) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 65427317907527) (lf 1117019159478976596) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023543) (lf 1130525565012131902) (lf 2023543) (lf 2023543))) (node (node (lf 10625756967207516225560) (lf 7895981166252251250712) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1581245) (lf 8265105215404137693238) (lf 1581245) (lf 1581245)) (node (lf 122610245066907) (lf 126459138850916) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293449) (lf 7969885227341442498568) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 8191327243009885143088) (lf 11074117765)) (node (lf 1450121) (lf 8634112137980363456536) (lf 1450121) (lf 1450121)) (node (lf 98531217821735768159698950) (lf 126456320278586) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400242012121219142) (lf 1130507970409906202) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 5435957261) (lf 3449251) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 119858310889516) (lf 1450033) (lf 1450033)) (node (lf 5436465223) (lf 8412679177889687191624) (lf 5436465223) (lf 5436465223)) (node (lf 13503521126143666798638) (lf 1130500274902138922) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 12416393353) (lf 1008916274136809479) (lf 12416393353) (lf 12416393353)) (node (lf 12819308727) (lf 119858847760436) (lf 12819308727) (lf 12819308727)) (node (lf 14967038151) (lf 123159664394326) (lf 14967038151) (lf 14967038151)) (node (lf 25233924214) (lf 1130522267014070342) (lf 25233924214) (lf 25233924214))) (node (node (lf 12013887651) (lf 7896026202248525037592) (lf 12013887651) (lf 12013887651)) (node (lf 106115691372719) (lf 8634085132875273601078) (lf 106115691372719) (lf 106115691372719)) (node (lf 12913153249393488019486) (lf 1103458883646619656) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3227925) (lf 828753600833699860) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13490004101) (lf 3293521) (lf 1071967774337515594) (lf 13490004101)) (node (lf 129205167055019) (lf 98967589650476) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933166964805) (lf 1053947873035190336) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175128777) (lf 138001460477984) (lf 16175128777) (lf 16175128777))) (node (node (lf 10403094675) (lf 10200743947) (lf 10403094675) (lf 10403094675)) (node (lf 12953460909) (lf 136350985551916) (lf 12953460909) (lf 12953460909)) (node (lf 62127843434569) (lf 8634112164368642523208) (lf 62127843434569) (lf 62127843434569)) (node (lf 202317723713584) (lf 1103489672657010736) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 14698111123) (lf 1053962166686400519) (lf 14698111123) (lf 14698111123)) (node (lf 136901614297241) (lf 7896044233139708969014) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526426865737) (lf 8855446081551400173658) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007277) (lf 1130534363252768862) (lf 2007277) (lf 2007277))) (node (node (lf 12148056227) (lf 102264782405656) (lf 12148056227) (lf 12148056227)) (node (lf 106115691389105) (lf 864793388674187322) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338129) (lf 1103489669972656136) (lf 6510338129) (lf 6510338129)) (node (lf 3162407) (lf 111063023042592) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 891813892429758502) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 1008889885857841176) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14161600707) (lf 1053944574500307002) (lf 14161600707) (lf 14161600707)) (node (lf 7181492323) (lf 1130500272888872972) (lf 7181492323) (lf 7181492323))) (node (node (lf 9731940485) (lf 3457381) (lf 8191327257303536304202) (lf 9731940485)) (node (lf 6936768500368374268044) (lf 7896071249239915102252) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 972888033719779464) (lf 8486511185782886891584) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1630361895557480490) (lf 1103490771363348516) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10268876933) (lf 1008906378532012043) (lf 10268876933) (lf 10268876933)) (node (lf 12148170915) (lf 8265006135112823734324) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 1035951066443415636) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 16845832272) (lf 2023635) (lf 2023635))) (node (node (lf 1302683) (lf 1080992560946429959) (lf 1302683) (lf 1302683)) (node (lf 105015911211163) (lf 9150485880549023481910) (lf 105015911211163) (lf 105015911211163)) (node (lf 1117012018962432152) (lf 125359358771296) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3318163) (lf 972878683709308936) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 1071957877793341482) (lf 4630585349)) (node (lf 11879637129) (lf 8634058094784834912280) (lf 11879637129) (lf 11879637129)) (node (lf 13490495621) (lf 8486511182484352008250) (lf 13490495621) (lf 13490495621)) (node (lf 195719848542276) (lf 1130500273425743892) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1695889) (lf 3441009) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 8043744281021662281772) (lf 7449600047) (lf 7449600047)) (node (lf 129207314768067) (lf 131954281152576) (lf 129207314768067) (lf 129207314768067)) (node (lf 1941733) (lf 1130511269750145062) (lf 1941733) (lf 1941733))) (node (node (lf 117659959279762) (lf 12483387450) (lf 117659959279762) (lf 117659959279762)) (node (lf 101716973625493) (lf 1053941275965423668) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110882003) (lf 15704342612) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986798679) (lf 134703328395332) (lf 7986798679) (lf 7986798679))) (node (node (lf 1335331) (lf 9150359763266782461976) (lf 1335331) (lf 1335331)) (node (lf 1564735) (lf 8855401025763917086774) (lf 1564735) (lf 1564735)) (node (lf 1126021967331868826) (lf 9150666049822886068324) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3244301) (lf 101164465258508) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221798021) (lf 3293511) (lf 972881985465417790) (lf 13221798021)) (node (lf 58827831877675) (lf 8855491081263790243864) (lf 58827831877675) (lf 58827831877675)) (node (lf 118211393167559) (lf 136351925076026) (lf 118211393167559) (lf 118211393167559)) (node (lf 15504007367) (lf 137999044706330) (lf 15504007367) (lf 15504007367))) (node (node (lf 3288604689) (lf 3187075) (lf 3288604689) (lf 3288604689)) (node (lf 62125695672337) (lf 8855446056262632734764) (lf 62125695672337) (lf 62125695672337)) (node (lf 6375989323) (lf 117661166649416) (lf 6375989323) (lf 6375989323)) (node (lf 132507192090799) (lf 1130511270018580522) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 119309428007061) (lf 125353654517844) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819292327) (lf 8855446060660679245876) (lf 12819292327) (lf 12819292327)) (node (lf 53332287348821) (lf 125358687682646) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249018073) (lf 134703731048522) (lf 17249018073) (lf 17249018073))) (node (node (lf 29140078338083) (lf 8633895965198249279512) (lf 29140078338083) (lf 29140078338083)) (node (lf 7084410014100092207262) (lf 8486529194683838267446) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025195679) (lf 137997836353544) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195163) (lf 828753601236353050) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13490135177) (lf 3391829) (lf 999917876880851032) (lf 13490135177)) (node (lf 8633913991695816810634) (lf 7896026213243641315372) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 48933166964745) (lf 8043744292016778559552) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892553) (lf 134703730999328) (lf 1892553) (lf 1892553))) (node (node (lf 1466515) (lf 94563637493771) (lf 1466515) (lf 1466515)) (node (lf 132503030833297) (lf 8264961099116549947444) (lf 132503030833297) (lf 132503030833297)) (node (lf 12396716465226540187664) (lf 128656283091016) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175194289) (lf 134701986218032) (lf 16175194289) (lf 16175194289))) (node (node (lf 8043618172539877081226) (lf 14630469639) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416622745) (lf 8855274924974350483510) (lf 12416622745) (lf 12416622745)) (node (lf 53332287234073) (lf 8634103167064992415834) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249018097) (lf 101164196823048) (lf 17249018097) (lf 17249018097))) (node (node (lf 125906229436579) (lf 8043645190834743672856) (lf 125906229436579) (lf 125906229436579)) (node (lf 869299194305118384) (lf 8486367067296275890234) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 53332689952801) (lf 1130514566271811592) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309863) (lf 130854232637472) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 101166076264484) (lf 155653)) (node (lf 15369412773) (lf 8855301930079440338968) (lf 15369412773) (lf 15369412773)) (node (lf 1153027620096901296) (lf 8043681238323460374586) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 141302345490649) (lf 1103503963624030216) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 352267) (lf 3490135) (lf 891817185193279550) (lf 352267)) (node (lf 26941055131661) (lf 8855256905078282829868) (lf 26941055131661) (lf 26941055131661)) (node (lf 12101460469257547055112) (lf 8855401031261475225664) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16712081609) (lf 134705073340448) (lf 16712081609) (lf 16712081609))) (node (node (lf 29138736029715) (lf 11543085067) (lf 29138736029715) (lf 29138736029715)) (node (lf 1466419) (lf 837768492375031860) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 1026938369496236116) (lf 6107603027) (lf 6107603027)) (node (lf 811091) (lf 1130525564072607792) (lf 811091) (lf 811091))) (node (node (lf 12617728148) (lf 1080987063388209159) (lf 12617728148) (lf 12617728148)) (node (lf 136902151184537) (lf 8265006136212335362102) (lf 136902151184537) (lf 136902151184537)) (node (lf 136904298930391) (lf 8855473103149164445786) (lf 136904298930391) (lf 136904298930391)) (node (lf 17248821441) (lf 8781388844198808289288) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1204363) (lf 3359031) (lf 1071957877524906022) (lf 1204363)) (node (lf 12282290339) (lf 1116976278525345816) (lf 12282290339) (lf 12282290339)) (node (lf 1613893) (lf 8486466146488078221370) (lf 1613893) (lf 1613893)) (node (lf 15772459235) (lf 1130514566540247052) (lf 15772459235) (lf 15772459235))) (node (node (lf 1155205) (lf 3457383) (lf 1155205) (lf 1155205)) (node (lf 8707709976289488437388) (lf 8633977040986658373676) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12175328513094792527882) (lf 8634103152771341254720) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9224444023324234498218) (lf 1103500666968145956) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 12282175635) (lf 1116992772475125814) (lf 12282175635) (lf 12282175635)) (node (lf 12550824099) (lf 105565196386356) (lf 12550824099) (lf 12550824099)) (node (lf 5973385285) (lf 1035953265466703956) (lf 5973385285) (lf 5973385285)) (node (lf 1859795) (lf 134706147819630) (lf 1859795) (lf 1859795))) (node (node (lf 14966841503) (lf 16643981323) (lf 14966841503) (lf 14966841503)) (node (lf 9224218816401005428890) (lf 1026920777310175286) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6376087579) (lf 128657893703776) (lf 6376087579) (lf 6376087579)) (node (lf 3514795) (lf 7969849198544423469064) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 101166881570864) (lf 4630683653)) (node (lf 11879620745) (lf 8855446045267516456984) (lf 11879620745) (lf 11879620745)) (node (lf 56630151028807) (lf 8486529196882861523002) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369789605) (lf 1130534358286712852) (lf 15369789605) (lf 15369789605))) (node (node (lf 1695903) (lf 3391859) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 9150548925446248644652) (lf 11745452199) (lf 11745452199)) (node (lf 15839346884) (lf 1026930672914825288) (lf 15839346884) (lf 15839346884)) (node (lf 62129856929871) (lf 134701315129382) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 48930482233353) (lf 963875879145439239) (lf 48930482233353) (lf 48930482233353)) (node (lf 9002857885867424645268) (lf 8265105214304626065460) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14967054551) (lf 8634058128869695373398) (lf 14967054551) (lf 14967054551)) (node (lf 16712130743) (lf 1130525565414785092) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422871587) (lf 810731501447970840) (lf 3422871587) (lf 3422871587)) (node (lf 35738356211743) (lf 8486484158687564480566) (lf 35738356211743) (lf 35738356211743)) (node (lf 794709) (lf 9150666050922397696102) (lf 794709) (lf 794709)) (node (lf 3211535) (lf 909828289194442764) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1122313) (lf 3195211) (lf 1071964475802632260) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 6715425585324827770924) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 963883583378350274) (lf 8633977051981774651456) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 15503777959) (lf 137999715434528) (lf 15503777959) (lf 15503777959))) (node (node (lf 11879456905) (lf 837753097467133963) (lf 11879456905) (lf 11879456905)) (node (lf 91882494649641645491191824) (lf 9150611975841031946284) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 13893198023) (lf 8634085142770878251080) (lf 13893198023) (lf 13893198023)) (node (lf 8855513644349823500462) (lf 1130522265135022122) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10404224882845061103626) (lf 136348770959444) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 101717107974297) (lf 125356405981236) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287348761) (lf 9150639020528540401750) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056379) (lf 138003205521488) (lf 2056379) (lf 2056379))) (node (node (lf 55528357404677) (lf 837753099212242968) (lf 55528357404677) (lf 55528357404677)) (node (lf 860289795624386718) (lf 126456051843126) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1008928926708973774) (lf 1130496974085505032) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244321) (lf 972878684917268506) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548871) (lf 3457325) (lf 8781505953182282924068) (lf 548871)) (node (lf 125905692565637) (lf 8043681219631762702360) (lf 125905692565637) (lf 125905692565637)) (node (lf 5570601027) (lf 8855337977568157040698) (lf 5570601027) (lf 5570601027)) (node (lf 17181712606) (lf 1130488178260787212) (lf 17181712606) (lf 17181712606))) (node (node (lf 1400971) (lf 3162463) (lf 8191327250706466537534) (lf 1400971)) (node (lf 1351106279510458380) (lf 7896044227642150830124) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14564270279) (lf 8412697187890150195264) (lf 14564270279) (lf 14564270279)) (node (lf 1117024664420122824) (lf 1103473179177041956) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 46732801122309) (lf 12080021511) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557187603) (lf 8486340042399976734772) (lf 3557187603) (lf 3557187603)) (node (lf 6107586627) (lf 1117010363385823316) (lf 6107586627) (lf 6107586627)) (node (lf 2023669) (lf 138001461477438) (lf 2023669) (lf 2023669))) (node (node (lf 1302559) (lf 1053967664244621323) (lf 1302559) (lf 1302559)) (node (lf 34638576050203) (lf 105565330604086) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762043033) (lf 9150639022727563657306) (lf 136903762043033) (lf 136903762043033)) (node (lf 3195139) (lf 6494019600652427411464) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3359035) (lf 8781541983078813581350) (lf 1597587)) (node (lf 127005875298467) (lf 8412679151501408124952) (lf 127005875298467) (lf 127005875298467)) (node (lf 55531042054213) (lf 8265123232001670463546) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007363) (lf 1130534357749841932) (lf 15504007363) (lf 15504007363))) (node (node (lf 385055) (lf 3457387) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 1008900880974118956) (lf 4228259887) (lf 4228259887)) (node (lf 14698537163) (lf 8634112159970596012096) (lf 14698537163) (lf 14698537163)) (node (lf 16175177963) (lf 1103478676869480486) (lf 16175177963) (lf 16175177963))) (node (node (lf 14429905049) (lf 963872580610506763) (lf 14429905049) (lf 14429905049)) (node (lf 29140480991253) (lf 8855337974269622157364) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544182333624451366932) (lf 15301640276) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2040053) (lf 1130514569895690302) (lf 2040053) (lf 2040053))) (node (node (lf 53330676293657) (lf 6862963498122637312024) (lf 53330676293657) (lf 53330676293657)) (node (lf 1548475) (lf 1116992771199762486) (lf 1548475) (lf 1548475)) (node (lf 52232909840411) (lf 8634112179761805312100) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 7969876220142187741192) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 7969849220534656024624) (lf 11074084997)) (node (lf 1351817) (lf 8634103130781108699160) (lf 1351817) (lf 1351817)) (node (lf 98531217785703672605851654) (lf 125356808634426) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 1130496975293464602) (lf 1892455) (lf 1892455))) (node (node (lf 1140957193) (lf 3375481) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 8634058105779951190060) (lf 16040452263) (lf 16040452263)) (node (lf 15839297676) (lf 13422461000) (lf 15839297676) (lf 15839297676)) (node (lf 61030076833871) (lf 1130525563401519142) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10268876937) (lf 1116998270033264704) (lf 10268876937) (lf 10268876937)) (node (lf 1396180759362289702) (lf 8634058110177997701172) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 122609976631495) (lf 8634085150467459645526) (lf 122609976631495) (lf 122609976631495)) (node (lf 1117028512710705334) (lf 134703462613062) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 15235063971) (lf 8855247886883911794712) (lf 15235063971) (lf 15235063971)) (node (lf 106115691405495) (lf 119858981978166) (lf 106115691405495) (lf 106115691405495)) (node (lf 52232909938767) (lf 131957099724906) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326223) (lf 7969849200743446724620) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9740205143286557491204) (lf 3211601) (lf 1071965575314260038) (lf 9740205143286557491204)) (node (lf 129205167038635) (lf 7896017206044386557996) (lf 129205167038635) (lf 129205167038635)) (node (lf 1035945575865442498) (lf 1008911876090396736) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16711999717) (lf 138000520839200) (lf 16711999717) (lf 16711999717))) (node (node (lf 3422724115) (lf 1026904287253135384) (lf 3422724115) (lf 3422724115)) (node (lf 106114751783085) (lf 128654404042796) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714439) (lf 8634103157169387765832) (lf 16040714439) (lf 16040714439)) (node (lf 1974385) (lf 138001058758704) (lf 1974385) (lf 1974385))) (node (node (lf 12550660251) (lf 14362435670) (lf 12550660251) (lf 12550660251)) (node (lf 136902151184567) (lf 131953475846196) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287332425) (lf 136353804124246) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105589) (lf 1103503968992739416) (lf 2105589) (lf 2105589))) (node (node (lf 10773348923200854310916) (lf 8486340027006813945880) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 175926223028256) (lf 131953610063926) (lf 175926223028256) (lf 175926223028256)) (node (lf 1008928926440472734) (lf 138001058430984) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195173) (lf 91264834125856) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286739) (lf 3244337) (lf 7010555472807673069606) (lf 286739)) (node (lf 56628540137507) (lf 9150485864056349065240) (lf 56628540137507) (lf 56628540137507)) (node (lf 14161584323) (lf 1008908577555513402) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 1130494775330652172) (lf 7181475939) (lf 7181475939))) (node (node (lf 1206973497100812292) (lf 3375461) (lf 972885277557784644) (lf 1206973497100812292)) (node (lf 97318390292621) (lf 8855274919476792344620) (lf 97318390292621) (lf 97318390292621)) (node (lf 119310502109321) (lf 9150566950839874437184) (lf 119310502109321) (lf 119310502109321)) (node (lf 1630363545429098570) (lf 134702523777060) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10268876947) (lf 100061195714571) (lf 10268876947) (lf 10268876947)) (node (lf 3959840787) (lf 864790090139303988) (lf 3959840787) (lf 3959840787)) (node (lf 14430134467) (lf 1080983764853276756) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 134703731900490) (lf 2007219) (lf 2007219))) (node (node (lf 4228112411) (lf 15301959780) (lf 4228112411) (lf 4228112411)) (node (lf 103916399583387) (lf 8486403093894271664182) (lf 103916399583387) (lf 103916399583387)) (node (lf 1117015867454570696) (lf 136354072559706) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3260675) (lf 891813890416492552) (lf 3260675) (lf 3260675)))) (node (node (node (lf 872488965) (lf 3211583) (lf 891813892698193962) (lf 872488965)) (node (lf 11208532105) (lf 9150548914451132366872) (lf 11208532105) (lf 11208532105)) (node (lf 13490495683) (lf 9150566947541339553850) (lf 13490495683) (lf 13490495683)) (node (lf 8634112179769926238370) (lf 1130494775867523092) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1187979) (lf 3309935) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 1080958476085788716) (lf 7449468971) (lf 7449468971)) (node (lf 15772377291) (lf 9150639008433912496192) (lf 15772377291) (lf 15772377291)) (node (lf 16175177957) (lf 1103486373450989606) (lf 16175177957) (lf 16175177957))) (node (node (lf 117658348617874) (lf 1080966172666970123) (lf 117658348617874) (lf 117658348617874)) (node (lf 169328347742228) (lf 1008905279020630068) (lf 169328347742228) (lf 169328347742228)) (node (lf 103367511432038939215151174) (lf 15435874388) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147495) (lf 1130534361105285182) (lf 8121147495) (lf 8121147495))) (node (node (lf 10625756967207516225552) (lf 8264916047727113371672) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12685058221) (lf 8412679167994082541622) (lf 12685058221) (lf 12685058221)) (node (lf 122610245001371) (lf 8855491123045232099428) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326217) (lf 8781541966586139164680) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 891817192172601406) (lf 13221601413)) (node (lf 1515657) (lf 8855473066865280729112) (lf 1515657) (lf 1515657)) (node (lf 113812943986883) (lf 8855491099955487916090) (lf 113812943986883) (lf 113812943986883)) (node (lf 13208400242012121219110) (lf 1130511268944838682) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 2214731785) (lf 3473785) (lf 2214731785) (lf 2214731785)) (node (lf 35737416622125) (lf 8412724198492798189612) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376005711) (lf 8486466154184659615816) (lf 6376005711) (lf 6376005711)) (node (lf 13503521126143398363182) (lf 134702523826218) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14563877001) (lf 13422362631) (lf 14563877001) (lf 14563877001)) (node (lf 12416639143) (lf 8412724202890844700724) (lf 12416639143) (lf 12416639143)) (node (lf 16577716439) (lf 8486529212276024311894) (lf 16577716439) (lf 16577716439)) (node (lf 206716307161176) (lf 1103503967784779846) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 15235113123) (lf 8043600154838469885976) (lf 15235113123) (lf 15235113123)) (node (lf 106115691372703) (lf 8855446061760190873654) (lf 106115691372703) (lf 106115691372703)) (node (lf 12913148743045081579550) (lf 1103463281693196296) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3277077) (lf 101165002522644) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10268844169) (lf 3342673) (lf 118759604551760) (lf 10268844169)) (node (lf 129205167022243) (lf 6863008545114027376684) (lf 129205167022243) (lf 129205167022243)) (node (lf 40136939708425) (lf 1080969471202066496) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974503) (lf 134703328296992) (lf 1974503) (lf 1974503))) (node (node (lf 12013707411) (lf 810742494416699403) (lf 12013707411) (lf 12013707411)) (node (lf 11879686289) (lf 819754093865517108) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192777) (lf 8855473093253559795784) (lf 62128917192777) (lf 62128917192777)) (node (lf 202317723467824) (lf 1103490772168654896) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14698373275) (lf 1053962166686400523) (lf 14698373275) (lf 14698373275)) (node (lf 12953526453) (lf 8264979114614571089974) (lf 12953526453) (lf 12953526453)) (node (lf 48933972287513) (lf 9150593986731289870426) (lf 48933972287513) (lf 48933972287513)) (node (lf 2007229) (lf 6051162634893771505672) (lf 2007229) (lf 2007229))) (node (node (lf 15369281699) (lf 7379562404179991855128) (lf 15369281699) (lf 15369281699)) (node (lf 141300197744817) (lf 8043645209526441345082) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510338081) (lf 1103490769484300296) (lf 6510338081) (lf 6510338081)) (node (lf 3211559) (lf 12348686368) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 909828290939273254) (lf 1138821)) (node (lf 10847144912192639614982) (lf 1026904284635758616) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15235342531) (lf 1080966172667183162) (lf 15235342531) (lf 15235342531)) (node (lf 6913024035) (lf 134702523580428) (lf 6913024035) (lf 6913024035))) (node (node (lf 11611021453) (lf 3506533) (lf 8781650096957661364312) (lf 11611021453)) (node (lf 8707709976289488486564) (lf 8633941012189639344172) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663051) (lf 8855446067257749012544) (lf 1663051) (lf 1663051)) (node (lf 131407411962059) (lf 1130512369127571492) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 12147957909) (lf 1008906381418037302) (lf 12147957909) (lf 12147957909)) (node (lf 12148170899) (lf 8412580087702768582708) (lf 12148170899) (lf 12148170899)) (node (lf 981902380672499858) (lf 1053965465221333076) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023603) (lf 134704671424600) (lf 2023603) (lf 2023603))) (node (node (lf 12819095707) (lf 1080992560946429963) (lf 12819095707) (lf 12819095707)) (node (lf 102816351084699) (lf 109963377180726) (lf 102816351084699) (lf 102816351084699)) (node (lf 9150593986187843141784) (lf 8634112177562782056544) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3326211) (lf 1071957875511640072) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 7969849217236121141290) (lf 1409392645)) (node (lf 1450151) (lf 119856968712216) (lf 1450151) (lf 1450151)) (node (lf 15369543813) (lf 8634085135074296856634) (lf 15369543813) (lf 15369543813)) (node (lf 195719848542244) (lf 134702523645972) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1302667) (lf 3457393) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 8265105209906579554348) (lf 11879702699) (lf 11879702699)) (node (lf 8634058124478159274122) (lf 136352327729216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906676909) (lf 1103490771497566246) (lf 15906676909) (lf 15906676909))) (node (node (lf 1253401) (lf 900825483422728199) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759972) (lf 1080962874132299828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 1117024657037197396) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798647) (lf 138001863278660) (lf 7986798647) (lf 7986798647))) (node (node (lf 2617548835) (lf 94568200896536) (lf 2617548835) (lf 2617548835)) (node (lf 35738356244535) (lf 9150548930943806783542) (lf 35738356244535) (lf 35738356244535)) (node (lf 1126021967331803290) (lf 131956697071716) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3260685) (lf 828753600296828940) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7231862348606289805445) (lf 3342663) (lf 1071961177267748926) (lf 7231862348606289805445)) (node (lf 58827831894059) (lf 128653061865496) (lf 58827831894059) (lf 58827831894059)) (node (lf 127007486189767) (lf 900825484228100160) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577847527) (lf 1130522264061280282) (lf 16577847527) (lf 16577847527))) (node (node (lf 5436088337) (lf 3219847) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446929) (lf 9150593961442522431532) (lf 62126769446929) (lf 62126769446929)) (node (lf 7449731147) (lf 8265123239698251857992) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994831) (lf 1130512369530224682) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 972878684850651272) (lf 128649974677515) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 16577454263) (lf 9150593965840568942644) (lf 16577454263) (lf 16577454263)) (node (lf 48934106603593) (lf 8634112172065223917654) (lf 48934106603593) (lf 48934106603593)) (node (lf 16711884985) (lf 138002265931850) (lf 16711884985) (lf 16711884985))) (node (node (lf 55528357404707) (lf 8855256894083166552088) (lf 55528357404707) (lf 55528357404707)) (node (lf 864796144299327662) (lf 8634103147273783115830) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 123710025162959) (lf 1103472077786349576) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244315) (lf 828755800259641370) (lf 3244315) (lf 3244315)))) (node (node (node (lf 900803498022609028) (lf 3490133) (lf 1071975470918910040) (lf 900803498022609028)) (node (lf 8633913990596238000266) (lf 8043600165833586163756) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 48933703852101) (lf 8265105220901695832128) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175112393) (lf 138002265882656) (lf 16175112393) (lf 16175112393))) (node (node (lf 1728659) (lf 981879282806915083) (lf 1728659) (lf 1728659)) (node (lf 12953460881) (lf 8412535051706494795828) (lf 12953460881) (lf 12953460881)) (node (lf 12396716473473078771728) (lf 131954818023496) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 141303419363505) (lf 138000521101360) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10403094669) (lf 14630469643) (lf 10403094669) (lf 10403094669)) (node (lf 16711622837) (lf 102266795671606) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769369) (lf 8855464095949909688410) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249018081) (lf 74772159660040) (lf 17249018081) (lf 17249018081))) (node (node (lf 12148121765) (lf 8265006119719660945432) (lf 12148121765) (lf 12148121765)) (node (lf 9445602264933595545776) (lf 8633941019886220738618) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6510288977) (lf 134699301863432) (lf 6510288977) (lf 6510288977)) (node (lf 3326247) (lf 828753601907441700) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 286725) (lf 3375405) (lf 972878685588357156) (lf 286725)) (node (lf 15369281669) (lf 105563317338136) (lf 15369281669) (lf 15369281669)) (node (lf 1597507) (lf 8265042167208377647162) (lf 1597507) (lf 1597507)) (node (lf 140752589668568) (lf 1130525561388253192) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 614411) (lf 3227993) (lf 7969885257028256448574) (lf 614411)) (node (lf 24741897609229) (lf 100067101294636) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502125765) (lf 9150548936441364922432) (lf 119310502125765) (lf 119310502125765)) (node (lf 2040049) (lf 138003608223776) (lf 2040049) (lf 2040049))) (node (node (lf 46730922074131) (lf 98961684070411) (lf 46730922074131) (lf 46730922074131)) (node (lf 3691421747) (lf 7896044232040197341236) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 1035945568885194836) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 1103512762401538096) (lf 811059) (lf 811059))) (node (node (lf 12617728140) (lf 1080987065200279648) (lf 12617728140) (lf 12617728140)) (node (lf 16711622809) (lf 8412580088802280210486) (lf 16711622809) (lf 16711622809)) (node (lf 123709622509721) (lf 9150621008329054142554) (lf 123709622509721) (lf 123709622509721)) (node (lf 1157561459784024256) (lf 828753600028393480) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1335435) (lf 3408183) (lf 7969849215037097885734) (lf 1335435)) (node (lf 15503515811) (lf 10201235480) (lf 15503515811) (lf 15503515811)) (node (lf 46734143692867) (lf 8634040099078023069754) (lf 46734143692867) (lf 46734143692867)) (node (lf 15369789635) (lf 134699570298892) (lf 15369789635) (lf 15369789635))) (node (node (lf 11610988677) (lf 3359083) (lf 11610988677) (lf 11610988677)) (node (lf 1433647) (lf 109962706092076) (lf 1433647) (lf 1433647)) (node (lf 12175328519692063694858) (lf 8855464081656258527296) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 9224444023324234301610) (lf 1130525563267301412) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14429659283) (lf 12214255623) (lf 14429659283) (lf 14429659283)) (node (lf 12550824083) (lf 900818887158333492) (lf 12550824083) (lf 12550824083)) (node (lf 5973385237) (lf 1053967664244621396) (lf 5973385237) (lf 5973385237)) (node (lf 1859763) (lf 138004682702958) (lf 1859763) (lf 1859763))) (node (node (lf 35736342749209) (lf 16644137080) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953559227) (lf 1035927976699134006) (lf 12953559227) (lf 12953559227)) (node (lf 6107586635) (lf 9150666047623862812768) (lf 6107586635) (lf 6107586635)) (node (lf 3547567) (lf 8781505937789120135176) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 972878686393663536) (lf 4630814725)) (node (lf 1450149) (lf 9150593950447406153752) (lf 1450149) (lf 1450149)) (node (lf 56630687899719) (lf 8634103149472806371386) (lf 56630687899719) (lf 56630687899719)) (node (lf 125909316706469) (lf 137999044313114) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695919) (lf 3424627) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 117659287601196) (lf 12819226795) (lf 12819226795)) (node (lf 13557596300) (lf 1053952271081701448) (lf 13557596300) (lf 13557596300)) (node (lf 62129856929839) (lf 137999850012710) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1261056276323049492) (lf 963875879145439243) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 1499191) (lf 8412679166894570913844) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 9150566962934502342742) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 1130534361507938372) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422904355) (lf 7896017195049270280216) (lf 3422904355) (lf 3422904355)) (node (lf 34638576148511) (lf 8634058111277509328950) (lf 34638576148511) (lf 34638576148511)) (node (lf 1826911) (lf 131956831289446) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 101164465651724) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9739988966106397196292) (lf 3244363) (lf 909835988728627270) (lf 9739988966106397196292)) (node (lf 102816082665643) (lf 6862999537914772619308) (lf 102816082665643) (lf 102816082665643)) (node (lf 1035941177416278210) (lf 109964048269376) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 131407143526599) (lf 134701314785312) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 96766755176584) (lf 864774695634010119) (lf 96766755176584) (lf 96766755176584)) (node (lf 11216124835161333678096) (lf 125355869110316) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14966972619) (lf 8855446071655795523656) (lf 14966972619) (lf 14966972619)) (node (lf 1080995317913600174) (lf 1130525563669954602) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10404368998033136959498) (lf 688135) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 136901614297269) (lf 126455917625396) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526426882121) (lf 128657222615126) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105595) (lf 134705073340496) (lf 2105595) (lf 2105595))) (node (node (lf 55528894275589) (lf 7896044216647034552344) (lf 55528894275589) (lf 55528894275589)) (node (lf 1581121) (lf 8855491097756464660534) (lf 1581121) (lf 1581121)) (node (lf 8265145767599913156766) (lf 1103478674856214536) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3277089) (lf 7969885237237047148570) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 155659) (lf 3522861) (lf 8781532974780047196196) (lf 155659)) (node (lf 125906229436549) (lf 8265042148516679974936) (lf 125906229436549) (lf 125906229436549)) (node (lf 5033746499) (lf 109963645616186) (lf 5033746499) (lf 5033746499)) (node (lf 17181712600) (lf 137998104789004) (lf 17181712600) (lf 17181712600))) (node (node (lf 1663115) (lf 3277151) (lf 8781623061066245931070) (lf 1663115)) (node (lf 1351104630041640972) (lf 8043618180232095678508) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 119310502125705) (lf 8486484164185122619456) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925227) (lf 1130494776941264932) (lf 1925227) (lf 1925227))) (node (node (lf 10182836929063844724740) (lf 12080021515) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3959873587) (lf 8855274923874838855732) (lf 3959873587) (lf 3959873587)) (node (lf 6107586579) (lf 14362001492) (lf 6107586579) (lf 6107586579)) (node (lf 2056437) (lf 134703329247300) (lf 2056437) (lf 2056437))) (node (node (lf 2214846491) (lf 1080989262411497483) (lf 2214846491) (lf 2214846491)) (node (lf 1414164371814629418) (lf 900819986669961270) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136904298930377) (lf 128657491050586) (lf 136904298930377) (lf 136904298930377)) (node (lf 3219847) (lf 7010555456314998652936) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597603) (lf 3391803) (lf 8781559997477323096102) (lf 1597603)) (node (lf 1035927981531652258) (lf 8486466127796380549144) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 55531042021381) (lf 8412697184591615311930) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504007331) (lf 1130488178797658132) (lf 15504007331) (lf 15504007331))) (node (node (lf 647199) (lf 3539307) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 1026915279752036396) (lf 7449485359) (lf 7449485359)) (node (lf 15772278987) (lf 8855473088855513284672) (lf 15772278987) (lf 15772278987)) (node (lf 15906726117) (lf 1130500274633703462) (lf 15906726117) (lf 15906726117))) (node (node (lf 14429905043) (lf 981886979388424203) (lf 14429905043) (lf 14429905043)) (node (lf 169328347856932) (lf 109963242962996) (lf 169328347856932) (lf 169328347856932)) (node (lf 1761367) (lf 1053968763756265556) (lf 1761367) (lf 1761367)) (node (lf 2007269) (lf 134702925742142) (lf 2007269) (lf 2007269))) (node (node (lf 10625612834976808763408) (lf 7379472332187444281368) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12953559221) (lf 12214501430) (lf 12953559221) (lf 12953559221)) (node (lf 12765570287405265141786) (lf 8855473108646722584676) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227913) (lf 8781532959386884407304) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 8781505959779352690736) (lf 13221568645)) (node (lf 12416589961) (lf 8855464059666025971736) (lf 12416589961) (lf 12416589961)) (node (lf 98531217821732469624815622) (lf 8634112156672061128762) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029808365639) (lf 1130500273828397082) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 2214731789) (lf 3408249) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 8855419034664868462636) (lf 16040583343) (lf 16040583343)) (node (lf 1695823) (lf 8043744296414825070664) (lf 1695823) (lf 1695823)) (node (lf 61030076833839) (lf 1103512761730449446) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12416393365) (lf 12885426187) (lf 12416393365) (lf 12416393365)) (node (lf 12416639155) (lf 8855419039062914973748) (lf 12416639155) (lf 12416639155)) (node (lf 14967038163) (lf 8855446079352376918102) (lf 14967038163) (lf 14967038163)) (node (lf 2039929) (lf 138001997496390) (lf 2039929) (lf 2039929))) (node (node (lf 11476983971) (lf 98966247473176) (lf 11476983971) (lf 11476983971)) (node (lf 106115691405487) (lf 8412724203990356328502) (lf 106115691405487) (lf 106115691405487)) (node (lf 105784551419033653416149022) (lf 136355146301546) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178773) (lf 7969885229540465754124) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740205143287027277830) (lf 3244369) (lf 111063023091786) (lf 9740205143287027277830)) (node (lf 102816082649251) (lf 8264952087519248678956) (lf 102816082649251) (lf 102816082649251)) (node (lf 1646665) (lf 1026926274868314176) (lf 1646665) (lf 1646665)) (node (lf 15504023753) (lf 16443179040) (lf 15504023753) (lf 15504023753))) (node (node (lf 5570207763) (lf 1053925882802143243) (lf 5570207763) (lf 5570207763)) (node (lf 12953460911) (lf 9150666019036560490540) (lf 12953460911) (lf 12953460911)) (node (lf 16040845519) (lf 9150611991234194735176) (lf 16040845519) (lf 16040845519)) (node (lf 62129856716849) (lf 1103486374122078256) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14698143899) (lf 1026940568519524363) (lf 14698143899) (lf 14698143899)) (node (lf 12416639129) (lf 136351522422836) (lf 12416639129) (lf 12416639129)) (node (lf 66526963769429) (lf 8412724223781565628506) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105581) (lf 1130525566756962392) (lf 2105581) (lf 2105581))) (node (node (lf 10773348927598900822020) (lf 8633913979596758794264) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 175926222913568) (lf 136351656640566) (lf 175926222913568) (lf 175926222913568)) (node (lf 1004422578034032798) (lf 1103486371437723656) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3227941) (lf 107764488110112) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548883) (lf 3260721) (lf 855785095410728998) (lf 548883)) (node (lf 56628540203047) (lf 109961363914776) (lf 56628540203047) (lf 56628540203047)) (node (lf 15235326147) (lf 1026922976333430842) (lf 15235326147) (lf 15235326147)) (node (lf 6778806339) (lf 1130496974353940492) (lf 6778806339) (lf 6778806339))) (node (node (lf 9887652990688889487364) (lf 3391845) (lf 8781623064364780814404) (lf 9887652990688889487364)) (node (lf 95119232770189) (lf 102266124582956) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490495625) (lf 119859653066816) (lf 13490495625) (lf 13490495625)) (node (lf 1630363545429098538) (lf 1130507971080994852) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 99516071190675) (lf 100064886947894) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282405043) (lf 7896071253637961613364) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 14630469716) (lf 14430134419) (lf 14430134419)) (node (lf 2056439) (lf 138002266783818) (lf 2056439) (lf 2056439))) (node (node (lf 6375596059) (lf 1053968763756265479) (lf 6375596059) (lf 6375596059)) (node (lf 105015911276715) (lf 8633977046484216512566) (lf 105015911276715) (lf 105015911276715)) (node (lf 1008925627905540248) (lf 8634103170363527299168) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3285391) (lf 909828288926007304) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 3277119) (lf 101166478917674) (lf 1409359877)) (node (lf 1368229) (lf 117657945423896) (lf 1368229) (lf 1368229)) (node (lf 15369543875) (lf 119859250413626) (lf 15369543875) (lf 15369543875)) (node (lf 1876069) (lf 1130496974890811412) (lf 1876069) (lf 1876069))) (node (node (lf 1302673) (lf 3375473) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 1116987273641623596) (lf 4228243495) (lf 4228243495)) (node (lf 120410416439491) (lf 128655746220096) (lf 120410416439491) (lf 120410416439491)) (node (lf 1974509) (lf 1130507971215212582) (lf 1974509) (lf 1974509))) (node (node (lf 117659959230610) (lf 12482723847) (lf 117659959230610) (lf 117659959230610)) (node (lf 101716973740181) (lf 1026919677798547508) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104422856315822162) (lf 1080992560946430036) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 8121147479) (lf 1103490773510832196) (lf 8121147479) (lf 8121147479))) (node (node (lf 87046201075363972919787536) (lf 8412490000317058220056) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1548469) (lf 8486466144289054965814) (lf 1548469) (lf 1548469)) (node (lf 120410684874907) (lf 9150639028225121796196) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178765) (lf 8781559980984648679432) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074183301) (lf 3227975) (lf 909831590682116158) (lf 11074183301)) (node (lf 828759099600830600) (lf 9150620972045170425880) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 118210990497987) (lf 128655343566906) (lf 118210990497987) (lf 118210990497987)) (node (lf 13208400238163494748198) (lf 1130512368456482842) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 3288473609) (lf 3506553) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446959) (lf 8486511174787770613804) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449747535) (lf 8634040106774604464200) (lf 7449747535) (lf 7449747535)) (node (lf 13503516619794991923246) (lf 138001058709546) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14564139161) (lf 13422362635) (lf 14564139161) (lf 14564139161)) (node (lf 12819292339) (lf 8486511179185817124916) (lf 12819292339) (lf 12819292339)) (node (lf 9076798002144061571270) (lf 8634103164865969160278) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 25233924184) (lf 1130525565549002822) (lf 25233924184) (lf 25233924184))) (node (node (lf 8338730055520019054755) (lf 8264961083723387158552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105015911309487) (lf 9150593966940080570422) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025195735) (lf 1130488177992351752) (lf 123710025195735) (lf 123710025195735)) (node (lf 3490073) (lf 972878684514615316) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110511187435657) (lf 3195219) (lf 122058139484240) (lf 110511187435657)) (node (lf 6862972516324592599178) (lf 7379517379178834346028) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933703852103) (lf 1116998268757901376) (lf 48933703852103) (lf 48933703852103)) (node (lf 16711999689) (lf 134703462531104) (lf 16711999689) (lf 16711999689))) (node (node (lf 14161191059) (lf 810742500255236140) (lf 14161191059) (lf 14161191059)) (node (lf 16174686381) (lf 7896026217641687826484) (lf 16174686381) (lf 16174686381)) (node (lf 62127843385361) (lf 126457259802696) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194349) (lf 1130512369932877872) (lf 16175194349) (lf 16175194349))) (node (node (lf 120409073901723) (lf 1080983764853276683) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115288703129) (lf 8412553067204515938358) (lf 106115288703129) (lf 106115288703129)) (node (lf 66526426865689) (lf 123159932829786) (lf 66526426865689) (lf 66526426865689)) (node (lf 1941693) (lf 6272523563778688778248) (lf 1941693) (lf 1941693))) (node (node (lf 99517413499043) (lf 864774696976515096) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557171377) (lf 8265006138411358617658) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332690018385) (lf 1130512367248523272) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227943) (lf 118759604551712) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 101166210482214) (lf 1204357)) (node (lf 10847144912193109417990) (lf 1035911484024717336) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14161633475) (lf 1116994970223018042) (lf 14161633475) (lf 14161633475)) (node (lf 7181459523) (lf 1130507969470382092) (lf 7181459523) (lf 7181459523))) (node (node (lf 1187981) (lf 3539301) (lf 1187981) (lf 1187981)) (node (lf 8707655931444491223180) (lf 105564659515436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 58829979639883) (lf 9150593972437638709312) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411765419) (lf 1130514568150859812) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 99516071190661) (lf 1026920777309929479) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550856883) (lf 8486367063997741006900) (lf 12550856883) (lf 12550856883)) (node (lf 5704933445) (lf 1080987063388209236) (lf 5704933445) (lf 5704933445)) (node (lf 2056419) (lf 138003206307928) (lf 2056419) (lf 2056419))) (node (node (lf 14966579355) (lf 1117021359777448042) (lf 14966579355) (lf 14966579355)) (node (lf 9224227824150620029098) (lf 963870381587464246) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1117015867454455960) (lf 126458870415456) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3350935) (lf 7231979435594699227144) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 8191327239711350259754) (lf 2483134469)) (node (lf 12416508041) (lf 8412724187497681911832) (lf 12416508041) (lf 12416508041)) (node (lf 1026930679425286276) (lf 8855446063959214129210) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1603336999258325028) (lf 138001058529300) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1433739) (lf 3482023) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 8412679162496524402732) (lf 11879702695) (lf 11879702695)) (node (lf 13624713357) (lf 963880277192114248) (lf 13624713357) (lf 13624713357)) (node (lf 1941677) (lf 1130512369261789222) (lf 1941677) (lf 1941677))) (node (node (lf 18143619751945) (lf 900825483422728203) (lf 18143619751945) (lf 18143619751945)) (node (lf 9002857885867424759956) (lf 1116991671688134708) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384979) (lf 16107044948) (lf 14564384979) (lf 14564384979)) (node (lf 7986667575) (lf 1103500669115629636) (lf 7986667575) (lf 7986667575))) (node (node (lf 2885984291) (lf 6715425574329711493144) (lf 2885984291) (lf 2885984291)) (node (lf 35738356244527) (lf 117659958689846) (lf 35738356244527) (lf 35738356244527)) (node (lf 1126020317460381850) (lf 136354743648356) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293453) (lf 828755799320117260) (lf 3293453) (lf 3293453)))) (node (node (node (lf 73735) (lf 3457353) (lf 891820490707484740) (lf 73735)) (node (lf 90067113590792198824411146) (lf 9150666008041444212760) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 127008023060679) (lf 7896107289032050409536) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 1130525562596212762) (lf 16040911047) (lf 16040911047))) (node (node (lf 5436219409) (lf 3416479) (lf 5436219409) (lf 5436219409)) (node (lf 11215908654132681342992) (lf 123156845821996) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6375989319) (lf 8412697192288196706376) (lf 6375989319) (lf 6375989319)) (node (lf 131407411994799) (lf 1130514568553513002) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1269787) (lf 128652189450324) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 123157382692916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882133) (lf 9150621006130030886998) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445854497302812229816) (lf 1130525565817438282) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 55528894275619) (lf 9150404799263056248856) (lf 55528894275619) (lf 55528894275619)) (node (lf 864796144299327646) (lf 8855464076158700388406) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123710025162911) (lf 1103473177297993736) (lf 123710025162911) (lf 123710025162911)) (node (lf 3277083) (lf 891813891624452122) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1138699) (lf 3359063) (lf 7305793463174249873470) (lf 1138699)) (node (lf 8633913991695749628042) (lf 8264961094718503436332) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535120437257) (lf 8412679173491640680512) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974501) (lf 16442327072) (lf 1974501) (lf 1974501))) (node (node (lf 12013756563) (lf 1053936877918584843) (lf 12013756563) (lf 12013756563)) (node (lf 16174817457) (lf 8855256909476329340980) (lf 16174817457) (lf 16174817457)) (node (lf 101553901350691461298454544) (lf 136352864600136) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1153054011731837104) (lf 1103500667773452336) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12684845197) (lf 14630871130) (lf 12684845197) (lf 12684845197)) (node (lf 136901614280857) (lf 7379562420672666271798) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526426767385) (lf 9150612001129799385178) (lf 66526426767385) (lf 66526426767385)) (node (lf 17249018049) (lf 6272631650169745866760) (lf 17249018049) (lf 17249018049))) (node (node (lf 11611185285) (lf 8412580072309605793816) (lf 11611185285) (lf 11611185285)) (node (lf 1153027620231151800) (lf 8855301948771138011194) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6510288929) (lf 137997836746760) (lf 6510288929) (lf 6510288929)) (node (lf 3162411) (lf 8781397866791225835556) (lf 3162411) (lf 3162411)))))))
set_option maxRecDepth 524288 in
private def p41441 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1843b28761043245040dd8ed3058e09fa8cac249232e45e475782b900c21d948b88e1b22a6020476991952332467c8cd80b307ca02fc89fce6d031e44fc72751a18aa617ba8cfc1c301020ae403087630ec21f143e3878f0f2620043fb821b0ca23bdc8748ef90d2609841438e9304963bb28ccd1991c354676027807ca32b45e4757917122a63b4c0e18e1b0492465c15c8061068e08643fb87930f8e46548cdc081031a466a8caceaf22e2454c76981c3057201841a382190fee1e4c3e38e1b0102465c8ca919b816646660678e6ca32f1d8c3b084dd09c23be48748ef6a32b464c727818f1cd9464e045913ea32343a47ab518f9cae43a472c42e585ca02ca8c2d18509ae37fa8c6c09305be462e3dc918991ba204a8c3c8cb0f8d4616157917f1bfe02cc37782e58f960b9440cc79b1031460e004844ca303020c0428e4ca2ff037c06b8dfea2f30b2c3b587670eca06841f083e506a210128b5c067226f02cc89b87aaa2b3090476b47df91661f7a12ec76b0ece1d9405b912a84931dac3b487650ec209748ac808904924484165916b053a073c13f516ba2423c9c8a3c76507e60d441ee5121a28e09748908f0903420b043b282f307c144861248ea91da206f48ac808904ba0a043b587690eca1d84169829d058e09fc0158e451cc2020c890879701b63a2a899c557026944861639159011245ac267912f019206947b94797855601843b280b3227a1f1c1f3879307ba1fdc1a38218849306841244299a2661fca124ce8b053209247054299a2b2097414b8ee922f20b2c76882991e120aa4042876522420f741f3879684930924793517d85be439410c517b91b61fca8bcd15904ba0a648bbc76b0ece1d948aac3e522aa0f828bac8dd0fb5456612e917105821d948ac917383420f828acc25d22b245c63b587690eca1d8415082a5011a0b1c8b6516b84ba1dac3b487650ec202d405b80b907c20be48b582a122df0a948b6c1c904fd45ae050825ca1971d8c3b090e9097e3d647a38f6b00c6134c204847122ce3dcc27385eb0bde17c429790caa2d3236c429516789a6018c0cb80b30f861f1c3c5879310d6215c27c85c9089545963ed916391ba1f1212ec25d1e4d45863f081b0a2bf1fcc46d87e0a2bb44dc3f0425d84ba455e0d091458eca0d4c1f24e45833a449a12ec25d22a63ba4042876501860a9c16582c11da23c241418ea906a60f741f38e8b0f2e092470547978f2e04f409f8e45102f03c4099479781b6451403081af0fc21f943f3878b0f261e5c3e187af102e02cc03782e709e63daa899c8db0f551f463f188dd0fa109768a391531dd202143b2876112062a5c576825d034245741f39157018e44ca8aec76522420f728adc8e11185455e8ab915987e63c9a8abc3e722a63ba43b28a970ec22bb412e8903228e02147849157034a3dcc745912f01b644f28abc7650ed61d9c1f2915586d210128a9c7650ec245260469148a2a302240458186a1a7023c8695133858244cc784514f8f361fea454c8df1151453606e81aea2971fec059879b0f9544fe3b28763227d4526163827aa28f3a2c8a2c18d0eca1d8c0c78e612287022c89f51418386086289fc0f902f544ce8998e8aa27b0b7c89dc0b32273204489bc8db0f8544d63b1876101be0b7c408878b0f8602cc26884d3225944ce3b180db05be204440b878b0f2e1f0c3f380b3225e3dcc2f585f1036944c61238404a25f1d8c3b084df09b644b67ac90e91ec122f605b80b907c91e8e3d188bca25710141f05129840a439a893c7650ec64496045817aa24713ac303512186a63c9a1efcacb0b862aba1eec3df01860f72415c7650ec20b3c37580c507c11e9e3d3882aa2034404416511f876643da3d2c7a511ad447604f84cca237109426651198e6a1d4287ed0fd1059445e18491158eaa444e1989111919e207646f881ca20f1cc488347a191a21e8442083eaa21f0b4c1f5510d876e1de2885c73b2213111c29a5107862e0cfa882c7450e5a1dfc1b6875e907b072c01847a98f5220f21bfc3ad023a0dfa881c7a9107a0fb2412c8e110490dfe396831906fe0cfa880c8e1103543fe1838330918f231c38547d78f4a1f5a445c8e1111543f647088cc90ff238443f50fb8eca0e841d1832504f1207e469881e8def1bdc3bc50f9805600b431a50f7813e061a87ac71f0e2242da879c2c704ed43c616e81ab07dd43be16282788a1f141428784310036212446d8788a1db1ac425a84c4a1d70e84870808d03920b1c13c50e9811e139420c84bca1cf1cc41ba83af067943963f990e391b620421d2c76507560e92870c7650749437e27581a30aa6179a86ec4670e8e119286dc46721b3196c331872aa1af0ea418c833c839b030401841cb8396073439550d589ca1192869c4e70979434627780c8a19f134427e488d91b62232866c7610eca315a865c44b219313e4863c853218b236c43550c385861ba2860cdfb0b5a381a2f4c41108cd17962f480c50bc942fe10781fb006142f635f87210e2642ee1dc8778a1731c8438990b787661de285ac2c904f542ce0e78276a1631d4c31e90af919e225e46f8896a15b03dc0808184a1571cdc2b587549a9f42ac68f855f1a9d42ae2b1856f1a1542a639c8754a14f1c0c19750a585b21bd2851c30f077a0e3a850c1cf058a08ba84fc2d90515) (q (ReplayFast.packedGroup 6 0x1d8c37f8f4f1b26316406f81610f2d1e4e124865104ba0abc3b487670eca0a0c74e824d0dfe3d3c8bf84d70dde1e4c12d8c588f27070c03087650ec61d846c58c55239e05843c580b310221f1c173879307ce1fdc1ee8347228147363b187611c96396432890e91cad25ce67a81a12326460412e917904921da43b387610d26473472589730506392412591d10dfe37328e8c76b0ece1d8416c8405196d25ce0d091930386018415787650ec209843ff88010f161e3c40887f522820d1c1ee83e705be035c57689731bad098e3e187ff04c2098c0df81611d1e02cc12680d71bc147361248cf50d2616ac8e651cf8f861ffc059816104c947363b187611b1d472e7a791c71ed1472631e915b8e16456c44a4cf58342464c8c082db0492097415791790eca1d8c3b08eab1c9a01843288edd21d2471c8e58edf1dce13740cb85ad01661f0c3e287c70f161e3c3c9881110ca1fdc67a8219068e0f741f382e7230f1b0c6c74cf58ec21d8c3288edd21d23b7c26e918685b706848c9824904ba0abc8bc87630ec233d487491c705b645547558ee71c9a3b7c27181a1238e3b9c2d68197010e01848e480b32397037c77151c9810e01843e287c70f1e1e4c43287f70436461e00c84a2a2ab1d943b0808d058e09ec8aa897383421dac3b487670eca093412a829d058e44aa16dc1a119ea471c8c9824904ba0abc8bc82db11621a4c6488e4b12e63b32648c08500c2070c8d482610fea265e46e880092e709248bc825d19ea068416d88b10d26137412c8085055e1dac3b487630ec2065c2d68973159a0a74125824d132e02cc3e387931d661fdc8d4499781ae37b2458c0850342471c3b0876321d2464c72c8ec31ebe065c0e184e323950b6e04291c70ec21d8c8749193055e0a0c45886ef05b20b6c4cb8e591d863d7c0cb80612352138c8a5499ba30e1fda4cbc7630ec21a4c7b4899700c247344b9499789ba1a4c7b480850ed61d9c3b18761132e1e4c3fb91a91c963a3c2d6824b080a32424cbc7c70166065c0c98e469163471c8c982af2392137434986d111621e4c3fb89971d9a01848d449978ec61d844cd8675132e473c6c1499b8ec61d844cd8d8b239f46a48e6c5ad1c95472604291c70ec21d8c8749193055e39647618f5f00c246a427181970fee1e4c3e391c90165471e27591a699eb45e438f87170cd633d48e387612366096c6e151c7a39a02a48e351cda2f21c5c38f866b15d1472e3cb91c981b639f28e3c1a1232646e63b5818699eb45e48da81a12326092412e82af19ea455476e8de509c2035c8dc8e17006a385c72691811cd647160c780b3012a46fe3e188db0f6d46e667a917922aa379476e91bf22e311e477151558eca1d8404682c704f646e48b84cf583421dac3b3876522aa33d28d9c76518a537063b58dc100fa05340c24dc18ed60124025818899eb092476e84e10342464c8c08dc122f246d438b871f0cd6097415787690ece1d943b186ff1dc6037c3778d8518a233d48d9847708e202e47728edb02aa46726e0c1a123261dac6e081869b8b00d43cd806b04361eac00c878b10a611326e0c46f22f206848c9825d049237148df917f1b81470e26e84e11e95460e42e879f81661e7c3e6479b8fe61fec3c5879b0f56216c8c151bfa2f246e48da87170e3e19ac0d09193049246fc12e51c18f8e02ca8dfc7690ece1bfc8d751b9811206843b28761058e09ec1f2829706a6095a8d7d17f055e1d943b191811c9a3b747718de509c21bbc6c28c5102c2469605987c30f8e1e2c3c987ab10ae460e8c1806a9b8b02248bc87170e3e19ac0d09193049209743b4876701c201ec8d291b90dfe46bc6e251bd9196215a8d9c1a123261d941f083e507ce0d1c17388110f161f0c3f980b3043e46ca8ddc29704f5371603d8a5504aa12643458dc51a6215dc78f51af88de46d40d082af0eca1d8439087170dde3d3c77184e1058e12648d7827f0aae00ac09a51b988de37028dbc7fb1122216a6e0c085236a1c5c38f866b055e1da43b386ff236246dc8d487f30fee1e2c3c988110f8e37043778f4f1cb63da42708197016537063b287611b82314412d82e2a36f021415787650ec23b1c7258ecd09ae1bbc0cb8dc118a202cc12d87cb10320b8a8dac06100c63afa8d8c085055e1d943b187612362135c3778dc11b0a314412d82e310221e2c3e187f3016646a48d9c1611c9546c63b18ec71e9e46a427091b0a34b469412e51b18ff61e6c42d844d08a2103c2978f5d09ce17ba8d7c1a10eca3b8c7638f4f058e0f94064834709ce087c7ae87fb081e1e6c42d844ca35b086c8d5c1bb04fd46a60e1821aa34b037c06d8e80a33f037473651958bde469c2978ef7227f1944207845284bb097489f8de901aa39b289fc2551dd909760d09195011245e47578249233e4694769825d018e070c15c80610ec61d848c98e4f227e086c3288ef721d23be434991a71e0a16b46c751a78ec6468289fd197057201843fb87930f8e44fc059425da2f23abc1249195234a3b4c0e18089233e465c15c80610eca1d8c3b0871f0e2e0f841f28369068e097410c80c923261fdc72787930f8e02cc0cb8f0509d6139c3358ef71df219443498c4f02c2360a8d2c76b0ece1d948aac2c722a9468e328844ca33f1d943b08083010a393c7699127058e466e015827ea333) (ReplayFast.packedGroup 6 0x46ac09e852f068e04da94dc4e3252e063402f808301661f1c465885723464a4c3e488b3111e1f0c46d87b7018602f43b08765253616b476f827b24920a049398e24a53706342e885fb1dc6464c061876b2492061a949c0c5018602f402f87630ec21d9424e84bd005e101c209827f1db63aac94d91e0a347138c94b818d00be020c05987c511ba21943ed81a10ec61c7c38b8761252643a433591a2a537194493251a3817a03143b187610342138c0c6805f010602cc3e288dd0fb6219494984bd080e43a43e388cb10ae4a6c7348e811cf211e48d1529b83461d9c30687610ec60684271818d00be020c05987c511ba1f6c432929321d21f0c46d886b0eca4a6c1c68c53188617ec88986511d8d4a6e7988f2b0bf611e427c52938106138c0c6929b1e5a16b43499292a5371d8c3b2838d0b4a30da94cc69318614a5e06a929581b23a028a5d14b04354a4e2549291802e059a947c7630ec213742709256a4ab495405950e5a1ca087a946c0c50ec2030c922528b8572017c06b80b30f861f1c46d88cb10221fdc173821b0d8633d2944c2ab018a030c3b086eb0dce1934376821b21cb4394173528784fe39aa942c46708de01aa462c8df118a1c2a941c7630eca49641de8c36a5031d8c64b527580be49d293fd1d9102949f613d828124e5438e06180bd0ec21d940dd81c321c549ee06a927980be01ba93bc52f0be2179293ac03900cd49ce01a8092a4e31934375526f9dd20a4c754526d812638528b5c05f22d549ae15982a91de119a633486eaa3af1d8c3b091d6a4c3138c930912ea4d30aec774526787d20b9a932c4750899498e2fd84fea4c30314061876124bf198437551ab818602f43b08765228208648d58e6aa4bb138c897499b9336087a92dc6fb1d1549663b18bcca4af39f48748e78a4ab1f2441bc8b3106d494e73582931cc94576059915d036d387e14080931c3d494626d80b2a2db0b049035163803602cc8b1878c900b22444024e938ec21d947498ed3011a45b2881c353220538de71b8ee51dce03c4927524da49a3982149c1c90525493e0d18545026949361c68ee8909b232c426524b81e247a242ec83b10b9492604487610eca0a5413d52478586491637d86e6a48746fc05952418f8a02ca8b2c38d016645940b250c58166431427c523f816613fc862d0c50f8548f6769838d1de148ee046922685271d843b2808d052609f291cd1db035d48de8ec87baa46b0e3412f523385820f82918c08504bd48be15e827ea44f1d843b29226905f237c417522d90ea20ec3e0522b900a22443df522991a221023cfc79f10e9489e0e782c504fd48964488798a44722cc3e447a58f4a21f2881c76507e60f72416d1031059234646988d0a4431f2c059521fa326394243dc8df10f548761848330a257464c895521984aa37c28ffc2411e1945ce1198f0ca1c709fc76c50cda43243323ffc7ff21c60b7a895d17322561dac3b3840123fd486e05482a4a3ff47fc723520380c21d843b29141043246ac72651ffa25645cc7278e530ec20fa465b512ba2e644ac8f58e4ea2e747fc90191fb0ec21d9457682f322e5480e86687230e2e464c729921b05e648641289202a4371d8457652198ec248641de8cb6a4331d845f45217978e170c5d447a987d61ea44165215a2220cba909c6ed0dc544ae8fd819d225645147765211a326394a907c309065d4836786823304723a5c1418ef0a417444c79652099e5a137479a520581161d843b29204a40f06741f2520584fa09ec01580c3224d47fe8ff919305021d9c3b487610eca3934046827b057a0b247278e611cb61bfc3778dcca3ff464c90091fea40708f41af5201849639428ffce490506393c1288e50a327066c8c951fd8122062a8fdc2cf05820972895c19d0ed61d9c3b282d304ba0b3c8a2912aa3f339343498e58a18343046eb51eba3d60b4c12e82cf0ed61d9c3b281a1225547de32f86eaa3eb1d848f651f385520aac75551d789be136c8eb51f181e639128f5d1eb059e1d848a291ef818a47b637586750dcd47a60d091e885cb1d8437186eb0dda133c17251eb85a609728f4c3530265479e0c68e6b031e464c72651e584c202cc8b18800a3c7236c3ff51e18ec61d8476f90e91db91e5e04682c70eca1d8413d827f050206ec3cb51df933645028eec8cb0fed476e3f291d991961eba170c06105c1475e76190e91d7d475606f80b2a3a7238441651d1882613328e7c0810512025a8aac0c507c9444e3b1876121d23d3a67ac761196d25ce8888752916309546ed478b9002462417142e1806e019a16dd1130ea509768bc915504b9098e76186511e95097616d81a12326092412e82af22f21da43b387630ec2460467a8973239a0b8476190e9236a3afc270878b04c61b0c37f88b0a27723743dc48b18eca1d8c6c98c5904b605843c9d13b05c5098e8bc825d0f1609243c982628f17037c7634263849245e43b0876321d23afc27091b504ba0abc3b4876711620b8c408878b04c61bfc6c548b185063a3c1258eb28f271bbc76342e1849245e40d0919305b625cc8e68cf5230209743b1876105c243a4458878f85063a7c1258f1685c3092432881c300c2097415787650f26473c13087ff10021e2c3c788110fea45041a383dd07ce0b843778f4ea39f092432886cd0d8609743b487670eca))) (q (ReplayFast.packedGroup 6 0x3b340e482b709c63a9a94dc44b00d214bc09e8134a52b1bb41735293a486024a945c09f01914a263b2808d0ec20b2413f802f0ec613a425e52878c9a452a942c05f0ec21d9473e8edf1eba03540469227059209fc23c8ec303920adc74f84e3816600e42714233a52e08ca8a3d1471dad49a625191e0a4cb1a4c25347cd8f9a02ca906d20d24c944b63b187612259499676c82b51e69498605984e38f86236c3d5806a8467138c11e8232a47f44ac8fc8e60a41b0acc934520b807611d403551d78bf648fa8e1c86b09f546968a38f22a2b3476443746698ec219a2250c2b3071a005c00c816b09420992119c23309c609047764e6580be46923cfc38d180108ce8c984e30f3e45e491d8e731cd6391c1c6879f09c648ec3b587690eca39c41198e65053a0a0c54b4e37a1d23d7a67ac5ab18611e7e27191790f3e0fa48ff479f8f3e138c062876101861b9c8bc87670ed6100471b8cf52476438c8c99181031a017c8ac91351ed545668c984e3247646040c6805f227a1d843628cb699eb0b6467a82d90eca3004271923b04b6456271bc7670ed6138c3cf9179080238dc65d923b07d2483476c4e3789c648ec062876101861e7c373917921c61d9c3b5840119760fa479a8e3709ae1374270920a9c6f464c271923b2302063402f87928f3f138c91d876b0ece1da43cf91790802438c71b8237053945ce8e18f5909b23d8271bc4e32476475c09e813f028a499471b9261050645ca932c1a31e65475e37684e32476475c8b9526187d22a7a8ebc05f0072019c3d788cb102a0b8c93382831db1468e3e180b2a2e7138c0d18ea704663c8a3cfc4e324c21bb48c984e3247646040c6805f22f2438c059879f0f86236c408926722e5438e93582ad1db11e7e05987930f86236c40892671db20a0c74b44e3a326063406280c300be1d840d181a109c61b9c37691a30f3e392c7348eb71d9a475c04180d501661f0c46d881121c6499c75750e3a51a138a3cfc0c30ec2138c0d180bd00be1d94871879f1d0e03549468f0507d24a240dd81c304fe3b9a3cfd1a3018a030c3b084e30dd619348c9818d017a017c3b187650f3e391c06a913924ae09fc01781bb097a452c0438e58a4af4604726918f8386452a89cc7630ec2136c26f918e8f3f468c06280c30ec2138c375864d031a017c3b180830f3e44e494a914b09b6137c92b5139818602f43b087650376070c943479f81aa020c87191a3018a1d8406184e30dce1bb40c6805f251a49943cf80b307d244e41735265818a030c3b086eb017a1d9426d84df24b60fa494481bb038609fc8f0525b8cbe3bda3cfd19309c64a1404186c1018a1d8406186e724b6468c0c6805f0f3e4992942d28d1c9d496e92d8e6ca4cb03143b080c309c61b9c37686eb251a197c77b8efd0bf611e427f51ab871a30b2871d1a3018a030c3b084e30dd619340d081a3031a017c9088e7321c63ccc04180d522961d8c3b084db09be3cb48748f2aa34703143b080c309c61b9c0d080bd0eca468c15b82ab05623b648b38ef0a34703143b080c309c61b9c0d080bd0eca3adc15982ad1d563abc8b3c2f704f5138e0d084e3225f44bc15c82bb1d6d44be76882b71e69138e94b81a10346464c0c680c5018602f402f876b0ec61d9c3b0876509c63b447308e8b1e6a3dcc897808301661f0c3e388db11961eac3f587f722ce3ba413f827b005e06ec0e48281097a3aa47b0803924ea16b48a5821900d607b40a2864d068e11bc31b8f271ee24a0c3ae92810d1a0bfc2005167a3263984041818d00be44bc05987c511ba1f6c06280bd0ec61d841c6816502d2005c2d68f6121d212f47ac84131e8e11d48b38f6a89c74a5c0d081a323261d8c3b084e31d9a3ccc72f91a31dce0e348d584dd09c246468c88f5ea357468c77381c32326397c041818d018a02f402f87630ec202cc3e287c711ba232c400885704ca1a4c7af90e9097a3d5c20384130ca249947a251a3a326397c041818d018a030c05e805f0ec61d843b2827f005e06ec0e484bd1d4e3d7c01c84dd229602cc32686510f863d5c46d925289c74a5c0d0818d00be1dac3b1876709c646ac20091a3250a020c05987c71196215c949928b1cd23adc761929b1d5d4a761f48c96a5174a2c3b3876b0342100406180bd0ec61d843b281bb037a438c13f8e931cd63b7c94dc3e90b5a325a945c4e3031a017c04180b30f9222cc44787c711961fdc3b3876b034210048a582190ca20d1c94e929b251639f42d69282a53b1934271818d018a030c05e87610eca3cb47958ed90b5a09fc017846d0a5e175294dd28b07d24a6c941528b8106138c3b18c9725164a6e2d68ef8a50b1d9c3b581a10802138c8c9818d018602f43b087651c96394c7238e4f1c9a0fa413f894f03764a2a8d1c7670ed606848d5840109c6464c0c680852346392c7298e471c9e070c1f4928aa357138c94b9193031a031405e805f0ec61d848d5912b1c964a148c08e4d23f202cc34990e9097a1f1c8e68e57080e104c4658e5510ae4992942d193031a031406180bd00be1d843b2827f249200bc0dd8e0d010200d4059914b0f86193432888db1cae494e3d59284a357138c94b818d018602f402f87610eca020c05987c30f8e1f2446d88cb11661eac42b87f7111e468c949929b1cd239f473592530b5a09fc93a85d50056) (q (ReplayFast.packedGroup 6 0x4b463b0925ea59b017c943518f89d613bc7ac478f9d3a0acc041819500be02cc3c785ab231e1f0c46d886b1eba11e411e8ef925971bbc27d524780be002403551bb8be213fa8c7c78f08823a741598083032a017c2d58ec304c6463a3c7c5a50ec21e3c8dd8f6109de497a8ddce9d0566020c0ca805f01661f1c46588570f8a237440087db0b4a08cc3b184a1259a031c16685ef0a5e46ec225478fa48e3a741598083032a017c05987c511ba20041c692cb1d863be40e1878f04bd4b2e74e82b30106065402f80b30f8e232c42b87c511ba20043ed87c311b621ac40882590776169411987630ec212849369277259617bc168852f08a6193437086ed1dfa499c74052cd9d3a0acc041819500be02cc3e388cb10ae1f1446e88010fb61f0c46d886b0b4a128493692caa48f16943b092cd1ec213bc92352cd9d3a0acc041819500be02cc3e388cb10ae1f1446e88010fb61f0c46d886b0b4a128493692cb05863daa965c23300be1d8c3b092770bde14bc229864d0dd63daa93bc4ef1ed549b602f876308f2112c93b84f89d3b06542d2808324da127474e917125124b2c89684d722254b2e27084d31ed545c624e91e11d77134c7714e9d8ec608cc27385ef0a5e023c3b084bd0826101c01790e90776017c3b29171244e4a2413f912f057a02cc3e187c711b6232c3d5885724163aec74e8ebe9d77017c225845308ea194475d51718ec608cc27385eb0be2023c3b084bd0826101c24e91e11db645c423a885311b621ac27c8ee2a4db169411991a5259a4b2c15d81950b4a020c119805f01661f0c3e388db119621ac42b926d24763b7c968923b00be1d8c207823d1dc63b4c377847909fe49dc22551718466017c3b185ef0a5e45c4225526da596169411992d324da4b662d592ada38e3d2a74ec08d0f8e232c3fb87c311b620443d582bb0466017c3b087651dee4ab4140827d005606ec0e482191d3a0d1c93a813d02654ab615d82df07d239e2936c2bb0106065402f80b30f8e232c3fb88570f86236c3d58233088238d476182630436087c00c8007068e114c033852f255938d6041805f01661f1c465885704661d8c207926d1c6a031c2f7852f089611e47634e35811a1f1446e878d0f86236c3f587ab0106017c3b0876504f609fc1408021005606ec0e48e8f0072006c03381e901d604f419581231c6949b6207808d00be02cc3e388cb10ae08cc3b187610eca1944229852f0bde031c13f81bb22953846046808300be02cc2d282330ec21d9415e8293249209ec13f8281037638448e3926ca5af1504307526d8f86236c3db808324e6388a708c08300be02cc3e188db0f6e384401c926d25ab017c9644e118f86236c3db808324e63842969c2bb0106065402f80b30f8e232c42b82331dbe3aac96792d1a38e3b72967c65125463b8a965c5a5234a08cc7b092cb259b471c8b952cb9dd2023491383bb225e0654041823300be02cc3e187c711b6232c3d588571c5a4b1e8e38f589c5b103c71691bb88f23daa716c08d0466017c3b187610eca112c035852f006a00e42f78e2d1d52031c8dd526f8f8e232c3fb87c311b61eac774808d244e3b441dd912f0466017c3b0876524de0af40de927504fe086409e802b068e04ca8d2c76109de469492fc2cd24bd46961198f45254e46948e392bfa57a3d2c2688f4ea57b13642698f5ca54f0ab415b8eaea34b08cc27781950106017c3b080b30f8e232c42b87f7234a471c76e91ad059249c28fbc761059247da8d6c05f0ec21d9475f8edd011a0b248d651a58ec608cc27785ef0a5e017c3b09285081e114c225864d08f21bac1648ee29e8b13bc732c761248d16963b187611e8a169495390e91eae399496392bf1e664af47b991a5056a1384041805f03864b26328914aa57f4b1c0418195071a4afa963c0d91ed14afe7b992bf1e0a3da4962c7670ed21d9437786ff18b14afe3b0876321d24b147b98f5709c20ad402f80b30f86236c3d587c71196215c3fb823d1ee60ad47ab84e10466017c76681c30ca208842268451068e00242978069255b04f409c4e659e8a16947b987610ec64a9c8748f5709c2023c0418ee7244e3b3415c8651255a4afc79981951cc94ab62d28ee701ae4ab415e8f049ccb4b143b0876321d239947ab52c58ec21d8c8748f5708f23da2961c66b258319446275249857a49228d2cecd234a45e294fc2330eca0b0494f83e0a57f020c119805f0ec21d940469227058e3b3413f83e5057206ec1a382190ff622443e580b3257b063c74346d38dde1b4c95dc47925721b0c27d52b988f2017c22885c909f14ade79583e107e63c4a95ac2330eca4abe75b92af07c14ace1a383e4a563104c07184cca55f0fcc7594f3584923cd2905c05f1eb2482c7a352ad81ae033406c8ee31dfa492471452538ca2399274fc05f0ec21d94046922704fe3b0c01781bb03920ae474f80b300721f0c8a588db0c9a494c13152a980be45027a2c7630ec21694953808f21d213a425e8f57080e104c7a2803b08ea4aa47b452aba3b2200a954c08300be036426992a9054e0b3c799819524c14aa626980d90ec21b9c37586ed0c9a13ec86392a4a54f16942d58f5ea547134402f840f25454a9602f92a388f21132950d1410fe61e6c94ac8db0c9a204494a86e2a53f0fcc7914ea780be1d843b2922704fe) (ReplayFast.packedGroup 6 0x1c8a542fb8ec21d94046827b05f6032222ec2630442020c02f87630ec2030406384cf08ba3ccc795819721d213b4796912f1e6a02cc3e187c511b623743db88650946002470f92651db1387e3b087652492387c13d445d899e098c110808300be1d8c3b08765032a46ac89780b30f8a2374432916721d211742ea8f6f871a30da2eac76909464ad48f0445d84c6017c11091ab099e020c0ca912f0166459c11987c511ba1f6c3e488b3111e4b6c22e848308de1f1c46587f7080e00642ea852f08d2193410d45d5832a133c2ea8f6f0a924ab296dc195099e4a4676685d10bf639a222ec7610ec6088492f92911b1e338c22e8d890d861a246c952918f8a237443284cf0442020c251912ca4bf1f0c46d87ab248d459e06380c104421d8c38f87170ec21d947ac866b186e363c6c4838d0d863b748b38d92a357065426780c70182020c3b0876509d213b47a58ebf056e02cc3e187c511b623743db87db1002219425180090942388e76e924904f6388c140809684c708843b1871f0e2e110492f8e650cd6098c75b92c71e69098e92f8e65225e134c041805f032a02cc26984791cca1f1c46588570f8a237443287db0f86236c435819504421d8c3b091ab04c6023c25e840709f6461c952426388f2134c220822101064a4495282630ca212a47668e690d86498a8d5c7670c1a08843b187651ee63a2c93785fb23554a46110808325214b16220844b08a2101c207914704c63d8292fc44104421d8c38f871724be3adc9628f35259f19ac963c6511b114b1606384d30442020c3b084e91e5a103c95e92af25454af642a92b391ba2194251525f89a6020c02f8195256644bc05987c511ba1f6c95e852f0442057c119876b0e461c5c92f813b026a0d7c961c14f03094af63e388cb10ae1f1446e87db032a11e426982210106017c948844aa56f017c3e287c711ba232c3ed88570b4a112a959c4e9032a134c041805f0ed24acc05982b3056e3aac95ad24909914ace27480c709a61d843e287c711ba232c3ed88570b4a4a94957c64d0df61b8a956c7230e2e497c09d813502ae0d7a92fc195010603a40b345a5832a08840418017081e05ac1c6928484434a5c2d282330442479a92dc089030d45de167823322ed479e3b185eb0bde1d9c8ddc5450c1d4396119805f0ec21d9416783e107ca1b9c37583e7068e1bb4326865f24b6439475f51b3a38e3caa8d8c089099138d623c84d300be38d415382cf05923b6475b81c32362112c203840f228e3cb28d8c76110a6216c46d889110d61fec27f821b0dda193437051af86b60f9271ac4d30ec21b9c37586ed0c9a38d28a3c7630ec2432e04784bc9c6b114486384fe893f21ac27c4221893e169427584ef04423cac12e8233018e1d9424f85a509d64adc110c49f0b4a13bc1108f3104ba08cc0638765093e088479887b987c20fcc78d4221893e169427382210f7245e42d58f2c8f73169427787670ed2088437f849f1e6a1ee415a847909ce13ac267808302be017c38f87170ec21d9433590cb0d2638d4059816118ad432e119805f1df2098c8d84e358f8e232c42b87c311b621ac23c805f0ec6103c951844b0ca214bc75785e50dde46ea110c23d093e16943dc84e7018e08cc3b282211c6a3cb41f083f31e2d38d62d284ef0e2e13ac38f866b093e3cd406382330ec21d943498c4f0ca24aba110c49f0b4a13bc79a87b9056a139c26780c7010608cc02f876502c202cc3e388cb10ae1fdc95a81c30ca24a8c11092b31e591ee624f87b91c6a48ec8bc8ed89c6b169427787670ed21ee437f8479093e3cd427384eb099e031c060815f0e3e1c5c3b087650cd6383c13d82811c2a05848d98651258a3aba70ace110106017c71a8ef90dde1e4a708c2af05723aba707c05f00ca3b4c7558651235d1ee624f87b92476451c76c47b9893e16942778f3509ce13ac267808300be1c7c38b866b0f7238548658e0f24923aac15c92cf23ce460a707ce11031e383a865c7690122132270ac26323651ee624f85a5099e031c04182330eca058486587b91c22492476c83e107e63b5a708c49f0b4a13bc79a84cf1c2e384470a50cb893e16942778f3509ce133c76f8ec31c230ae470847b9806a103c04a87bb0f72232c46e885710da49b224fd297093d3d0615f80c88f1f3d747b586930f1d3a7673592491c1d38a671492491dc51e3e220871f0e2e1d843b292c31d8d127e24f878f1d393cf63b084d724be44b274ec08f0ec61d842d284e7097a104c8748f39080e444c01d805f08fe01ac3d688dd1096170c218478f8f1e169424f84e71d3a0acc3b084e109a6432c92f87f3811e1d8c3b084e7097a104c203802d0fe5390e23d84751e811fce15980830466017c7638f3d038600ec23a806b0f56236c3c487f30036450407583471c8604cc0a78f1aa19708cc041815f0ed6432c0c34f5388fe13e23c7c49f011e1d8c3b085a509ce12f420990e9046617ac20385ef0a5e3a741598083032a017c05987c311b621ac3e388cb10ae1e3c2f88545222639e67a9848309f11e3e02f926d089611d479e449f8b4a08cc3c792bd093e4ab2334c2cd0cd1127e2d28e9d0f1e4af41c684dd093e08cc2678e791cca4b1a73cc233238e0eec3b587670ec21d9477b8e7908024b661f48bfca5a701bc8ed81b68f1f1694119878f25b1)))) (q (q (ReplayFast.packedGroup 6 0x384489042e98ed21dac11c8761018e03043b2815f08f20b94271827b04fe072415282810882020c02f80b30f861f1c46d88cb0f5621ac42b82e91c1e13c470a8e2d1ec1383e23c8441097e13ec377920a89c7110438b871f0cd61d9c3b486ff1c1e3ba2174ceaf1d263c240de92d485cb031c23c82390466017c3b0876509de0b9405681971c6e3b3478283e107ca0f9c1a382e925423b9a174c0c701821d843b2827f04f606ec140917c85cb13bc0638239010608cc02f876509c60f941a382e51d9a3c1415580b323be3cca172c23905d2096417291f30f5f0ac475742e585d208cc063876509c60f941a383e107ce13a411c808300be02cc3e388cb0fee1ebc17292a91d850b96041805f01661f1c46588570f8a23744328221081e4a8c254864d05ca096c92f47af818e455c77642e98eca031c11984e307c20f9c27480c108f208e4041805f0ec23a5c13f827b005606ec0e482811e6638ec1558ec31d1e00e403587ab0f5e236c4658853102a4a8c174864d242538ee0638239010608cc02f8ef91d26103c01c806b0f56236c42987890896006c297853101d63c0471d815102693cce3b080c701821d9423c823307c20f9c74b827b0502017c05987c711961fdc89e8ea78466031c3b283e5068e03048cc8eae9d2f017c3b08ed31d560aac0598e1f252a1f0a271c4ef018e030423c822101061d8c3b0876509c63b3479982b71d4e387c773864d071a1b8c342c6891809138e27480c7018211e411c808300be1d843b2927d24da09fc0e485331d6e3bc474b82ab09c514ce360847904720884041805f0ec61d8495392850166103c3e282fb256e237432685330a62219437184a90c361a5c4538ce311c21a1446687511b2949f627480c708f208e4041805f0ec249be93580b30f860bec46d864d10d61b8c37684faa4db13a411c8221010608cc02f8ed31db20ab405987c5256e237429785310fb63b969568ee4a4d313bc7b4526581664acc3e24f738ec61d843b28f571dce3dcc874838d25323d7a131c089011e132211cc263057e08cc3b291af04713c4e2768f12a4bf1d8c3b28c36a4a748ec3b18765186e17441c685fb1cd5479e0b5800500d517ce2f985d0a36702cc3e288dd0fb6200443284a09c6f06540cb8f32847308e4131923b1dae3c343dcc2210b4b1d8c3b28f6e847308e413142fb8f8e232c42b87c511ba1f6c95192a50b4a3cb2131c23304c60bec26787b91cca092492e84e123951ee626784d323ce3a7a17dc7b905f6098c11991e71c6d0bee17d87b984c61d9416082330f710bee17d82630eca0b0411983e107e638dc8e38f129c6f46cc3b3860d1c6e4a7a8d9c23305821d941f083f31ce138de11087631c5317ec6bb42fb84c608cc160876507c20fcc17d818f1ce10bee17d826304921d94160823307c20fcc759823304c60b043b283e5068e020c02f82b90ca2266a17dc23304c60b043b283e107e60bec78d499b933602ca17dc26309da1d94160823307c20fcc17d8f1288bb0ac48a042fb84c613a43b282c104660f841f9845d1e2e103c951822101064af2131c2631e62098c11082331c52133c17d8e651c6e471c889d11322e538de2708f6a85f7133c3b18761236649747b984e109ba38dc17d51b3899e39927b2c145036138a61318e2904421d8c3b28f6f044208cc3b1897f1eca032415e8ee29ecb057c3b58e7981c6061a714c19504c60884041805f0ec61d843b280c1018e39e489780b30f86236c3db8c37071a3b8c93e8e28894312842514e79818e06541318221010608cc02f84e909da3d747638f4f081e0adc05987c50f8e237446587db10ae1174226845308f614bc9568f6488bb1d8495742639cf2117475b8263044208cc9298e651e6a46cc3b1871f0e2e110496752538442020c27584ef09ce3cac79a8f2d0ca2103c95e92a2a48f21548d5c8dd10c9117622e8e79899e134c26b84d11cca44b222ec26304661d8c3b3845d0bde17ac732912f25ae39e28c8c08d057a032273cc763046617bc2978e650106065402f80b30f8e232c42b8e230f86236c43585eb0be2151473c4e2380be11e4962445d832a098c041805f09d613bc273912f01661f0c3e388db119621ac42b845d1d7e3b0c207926c88bb020c0ca805f01661f1446e88650f86236c3db84e709d6031c06082210ec21d9422e8479231e3d2c25384a30d260024711445d8106065402f80b30f8a237443287c311b61eac27784eb09ce088422e8f4b0bab491c251445d8106065402f80b30f8e232c42b87c511ba1f6c3e188db0f560884119845d071a05ac0748017000a4a6a22ec083032a017c059925324dd098e110808300be1d8c3b0826308ba3a7c2ea8f331d6e3cac0cb90e91e5a399489780b30f861f1446d88dd0f56219425184070032491c23791aa9d3f1d8c3b084d509a246422eac19508ba098c11080830466017c732912f01661f24459888f05f64a443b0876321d2020c0ca805f016608843b28e9f24be3dbc3e288dd10ca088404185d4a4bf11bc041819500be101c00c91aba50e119a74fc7c511ba1f6c0ca82210106497c74f9167871a05a274fc7610ec643a43e288dd10ca0654110808324de49a415e84a31d3d0bee3b1871f0e2e1d843b28f590cd6362461b8d8f0d860e346c98edd057a0bea70fc05f01661f0c46d87ab00d6) (q (ReplayFast.packedGroup 6 0x5a6041816885f706540c78e7285d30ba411c926b05ca0014110876b0ec61c8c38b87670eca3b1c79881c3032a0e3425382831d46092c1af83fd25062fd2174c2e5000a1d843b28ec71dc63cc415b808d059209fc13d819503760a0425342e5800a08e477e4005847208cc00284cf0162134c26b84d11d3e44b479e90e5238e0b9426b84d309a244b426782210ec61d843b28f2b1e96023c25e928922e2104c1c68f3908fe1a12172c4d31d3e08cc8e384d109a6135c8968761099e1b9c16491e10dc208843b187651e560e3461984f30cf63012002c239000a097411c87670ed2001437f822105d219cc00282fb24764834041805f04420b9411c87670ed21bfc17485d5032a02cc3e288dd10ca20043ed835085f7128417482390ece1da400286ff05ca0884119876305f6138c8d08e3689c7001417482390ece1da437f82210ec6138c002912f0106017c05987c311b61eac11082e504721d9c3b486ff05d20bec250912d0a6601ac237848308fe3dc47a384110a921192299c08300be02cc3e288dd10ca088400484a289430ba411c87670ed2001437f82e50442128491d920d0baa065429945d58ec61d8479a8f2b1db21bbc8748e968a67020c02f80b30f9222cc447923b04721d9c3b480050dfe0b94110853309d6494c7b945338ec61d947ac8edd0dde0e3461944a185d208e43b38769000a1bfc172822105f613ac71b87610ec60884172800504721d9c3b486ff05d20bec874912f018e0304041805f0eca128479a8f2d0dde362c3c98693050209ec76c44a18442001411c87670ed21bfc06380c10ec21d94250827f04f606ec14084a70ce63b42253c08300be02cc3e388cb0fee088489e8219068e4a0a250c08300be02cc3e288dd10ca20043ed82390ece1da400286ff05ca08843398351a25a128477442fb8ce63d62174c2390ece1da400286ff05ca08843b187611de23bdc7848e3b21d23be417d84a71e0a0ba41a844a78466469a1a8c1950106017c15d80b30f96224445a87c91166223c3e288dd10ca1f0c46d87ab0442174436a84f50ba90bee11c808d244e3abc15d81950442020c02f87630ec21d94063827f0376452c174cd8f0d86364a002c2e504661d9400282cf07ca0ba496883511e250ba611c82e905f643948f982ab23ee3afa17dc2330eca0b3c1f283470106017c27784ed1d7e3d5c15581970f2e02cc8ef8edc85d33bdc27691f70cd243943d78ed2800b0b9411c82210106017c174800524764b4487184ef09d213b471b8f4b1e5646cc76e400585ca0ba4119876305f600140ca8e3723423caa002c2e505d20bec110808300be1d8c3b080051e563adc87491f705563cb476c80b303861f1496688dd0dc21f6c43286ed0f26129c12d8168800b08843b187651ede020c02f82e505d20ab405987c711961fdc17d85331dba001432f846f08fe119c2088eda8a671d8416491f70dd619348d642fb8442020c02f87610eca030406384ef09da38dc75f8f2b056e02cc3e187c711b6232c40887f705f6193437186ed0f260b9c140928304f60d1c8a08edc85f73afc02f91a923590ba611c82210ec61d9477b84ed23ee38b2172c23904421d8c38f87170ece1da422082e90dfe0b948bc91210cd619cc9638eae85cb08e43b3876905d21bfc11082e5247638ec17d81950ce63cd217dc2e905ca48ec9068221047238ec23c808300be02cc3e188db10d63a4c17482e524764834041805f01661f1446e87db0f86236c3d5822104721d9c3b486ff1c7611e417d838d1d1d0bee3b18e0e85cb08e43b3876905d21bfc17282210106017c89782fb0166065479a86731de10bee89787670ed21bfc23c87c30f8e236c46587ab10ae1fdc71182fb0a6619ce3778e108a6714bc119805f1da201ac0378007027a08641a3813885f7110438b871f0cd61d8c75792c71e110ba6172847904421d8c3b082e9059e1b9c375867319c50ba617292d104661d8c17481951c6e17bc2f5852f0be238d2174c4790472020c119805f05d249ac05987c30f8a1f1c46d88dd11961eac3ed88570fee3a3c1c68eb7228201ac0378347001204f4225852f02710ba611c82e905f64a9c1558eb685f70ba417284790106017c3b080b3000a4a24164927105f50016041805f01661f1c46587f70f8a23743ed87c311b620443d582210ec23aac76c8e1f00d6193400280070dc205ac10c86ed077a0b9a174c2391de23b4c94482c9234a14cc78242e5847208843b187670ed21d84172923b05d245e437f8e3b1c2a065471b8f351db2139c3778e979e5a1a4c6c54e15844208e4172923b05d245e471d920d08f2020c02f80b30f861f1446d88dd0f5621ac3ed8e151d1e0e34749d2cb1e693a3e110808300be479a71dc7630eca38b691e8c369c2b1d9c3b486ff0ec63b4c707cee909c71bbc6c942e985ca031c119876509de0ba48d78e3685d30b9406382330eca46bc27480c708f208e4041805f0ec249bc27482e5247608e4110808300be3b647698edf055a103c93242e588f208e411087670ed20b9437f84e305d2065479a8e110dde383c7784e118ec6364a707c05f1d5e3a9c328879a85d308e4172825d04720b9427182e908f2096411c84e30442383c2d28eb69c1f020c02f80b30f8a23743ed87c311b61eac110815f1c3e01ac32880051e6a49340b544e3a25e) (ReplayFast.packedGroup 6 0x395401d847525350b860028e6109c2393c06b87670ed2139c72d86ff1cbe1b4c339417b89d24b42057c7610ec601bc87480050466017c0bd80ab015e1a1427385ef228e14bc20384132326151472a8e571c8600ec3d7806a82f71d843b1806f21d20014460809700de464c95382e1093a001402f8e611c9e392c8e684e101ae495c0bd91470826395423a8e1f0f36004410d417b800a3984270849d239a392c3b0876321d21c5c38f866b09ce05ec72d8bf512e10b863b0876321d20014119805f09d24a248a3802d0826449c72a8e4f1cae460401d847501ae01ac3d588db0f8602cc2698e5a80df01bc36a84bd00de025c8979193000a08cc73087b91c9e396472b8e4b010e137417091c70d090b8606b805f01661f0c3e387c911b6232c45987ab0fee223c06b80050f2603c471782e1027e391a3c9c08d000a017c3c9927500ce3924019803b039200c42088e548f27001411991c71cbe017c09e8133026a0d1c29785490432174c72e80070af601aa25ec06f097a1b5691d91930f7119a61f481ae8be73be476986931e1112f60378097225e464c2209173000a398472c8e4b097a064472344bd8ca2021c0028e4f01ae017c8a581bd240239220bdc08d000a017c3b08765018e09fc0dd914b04361a143cd84790da901be0bd92d100de05ec04b9193254e001411987631cb2395c72591a1000a395c8fb8e4d038644ac0438e4f01ae017c3b187610eca1a1472f9139259a1b84376879304b6168c61b406fa32605ec0028e5925a2103c26c8097000a393c06b82330ec612f42f7806f0a8a3972037c763046617bc297800500be11ec225885311b61eac03781451c8d12f60028e4b23ea0b2472681c309b2021c15680d700be1d8434280b322961f0c32688db0dc221ac3768e5b08f213ea0bdc097232605ea110d26b21c63b4a0bdc00509de1a1494b84ed099e031c7278e591cb6395c1568668812f0014908822104661d8c3b48761012e05ec91d82bf0fe61ee404784bd25623d020bdc097000a08cc3b187610eca17cc6e2808f21d212f472b802d02f537161108097232608cc3b087650f72023415e827b180b0bd406445f3844244bc04b80050466017c3b187610eca17cc2f7852f180a127404784bd005e00b420391271cc2392c8e684e108a6216c44887fb245e001402f91a91c99301604b8763046617cc2f7852f044244bc8c9844122e6001402f8e611c9639643dc8651081e0a4c2298e4910b606f444887fb043517ce38b82210e3e1104335912f012e0014119805f0ec61d8434285f3093a023c25e802d080e104c8938e551cc2473423a84e1089a266442b88cb0f8e4a5c05945f38be608840028685225e464c06c844122e600147308e4b1cb219442ea47f38ed61d8c3b287f28f73001491f46d5818e0304002912b04661d8c3b0876524ee139c72d8f5d02f61a4c015827f1dc5025e04b85f3800a1ee204bc23d000a17cc36a8685044244bc04b46d5818e0304002912b0466463c8e384e70daa1a4c7a54097a326036426780c701820014895805f0ec61d843b28e571cc243a48fc8e590526492413d80871c92383414080b3007246fc04b45f38442464c06c84cf000a44ac02f8e610576301491d918123f2139c3428e5f01661f0c3e387c911b6232c459886b10ae223c95d85f2980b001473082bb08f2110406c84cf22561d8c38f87170cd6392c3288c0523f2139c5fa8d88980b001402f92491b8a38325fac0051cc2392c32884410e2e1c7c33582bb01b2133c02f86851cbe266405987c30f8e236c465886b10ae4ae24cdc76904c5219615b8eaa8443088400292108fe7022c0bd80f310ca0322110d2971cca0014277868509da13a4267822105660b0c4cd87f30f71266e00288c1a326395a3f9c0050cd2464c72c4221844248ec3f9486581c6062a3f9c005232639323d7c44b0f2f45a43d542219cca08841618005018213a427784ed0f5e1b543cb8685056e133c16180050cd21ee68c98e5a8dab001411987630ec21d9472b86d51db91ebe00282330ec61d843b28e4b0daa3aaa3cbc00504661d8c3b087651cb23b7c36ad19b02f51a160cc91931cbd19a6043847900be1d842ea80b30c9a1f0c37188db0dda470a2eac05f010e460c95142fb9d6e3cd43b1871f0e2e1d843358f2b0ca2360a172c8c1108e21141f74239885a345a110c0cd01aa3a72002d2970472001412e82e5000a1d8426782cf23d9001611087630eca0bec7b780048a670fa45fa400585ca14cc00287630ec2482479a90e909c2444a299c2fb05ca001411987630ec23cc42998f4f21d23d7426d91ca8a670b9426792d1000a136426f8f5d0fe63da2271d28325010bee1728005047208843b587630ece1d8417d835109c6138426e911308024a3c87484a71e59138e3b587671e6a100474584a787d24a02250c36f06bd0d468cb8f0885f70b941748ed91d76478424e84db234a3b9a174c4cf251247dc95f42e584720b9412e82e5047245da172c00505f6020c02f82e504720ba491d90e301661f1446e87db06a23cc4110808322cd0d4691d8ee285d3001417487b91e610ba60028f31000a3b1c00282fb0106017c174912f05ca08e411087630ece1da43b08ee30dfe3dac1a891871c210d4604680b30f86236c40887610eca266c8a5834703764a0c13e828105bd))) (q (ReplayFast.packedGroup 6 0x394204bc09723fe01ba04bc7670ed60a4c200806f24761d9404b8ef91cfa3b7c1f4879e857f104421f409780de0a4c3b3876b0802090c91d80051bd214cc04b82e8852701bc00282f100de0014168829300de08ec91d80050ec61d843b28e0b1bca1a4c1c68cf4852701bc15f8761052613bc922429380de001414982f1847637c2168c23b1bf50a4e037823b05e1088604690b480df01bc728800504aa375a037c06f02d7054c786416185921baa0a9c005243102ce275866a815f0a24068913c80df02bc03792a702c2054c7618ef91cfa01841f480db0166068c7af415382c2068c3b3876b00de10040578005044237a47578e6d06a23c14030815282c31d9c03780af254e065404180050ec605846fd8ec31df239f403083e901b61a140598f5f2372012407085a5099e0bea059ce7d032a020c92e80b30f86236c3f081b50bf63d720b0c7670ed601bc20080af02d6058411091b9052639c400288b085274a9c1f482931da21d9c3b486ff0be63b1a149c0db07d2065404187630ece0a4c26e82d1009203842d282fb80c202343b08765018e09ec140913c85a3065404180db00c2137405987c71196215c1f480050ec60b442f7852f238e44fc6fb42d1811a00143b08765018e09ec140918485270fa40ca8083000a1d8c3b38e0b009203842d28061011a1d843b280c724ee09ec140913484431d9c3b5806f0802088414984e31d0d0a4e3b3876b080216ac2534221800a1d8c6ed90c1253905863b3876b08024a9c0ca8083000a1d8c6f48eaf1cda0d44784806102a63c140b0804901c208842d2425fa36e086e030821a84430184736808d0ec21d9406384eb04fe3bf477b81bb01ba4b220b0c061032a020c3b18e1b019e02cc3e388cb10ae0584063919482c302343b587690ec21d948b7827a82a74a9c0ca80830ec616b40b08c9702a628f40d681ab0ba202cc911888e82d71d9c3b5806f080202bc953819501061da4168822105260ba48dc808901c2032427586ff236a1b4c1c682fb0b9e1f1446e87db1002097c00a85ab02d5097e12f826505061a4c1268ea88da73ba47358ee307d217ce3778cba85f71e3c7a742e9800a1d843b28e0b1bca376c349838d25b10a4e03787670ed610048dc82930a6508863b187610eca17cc91e8cf4815f02bc3b282c90ec2023413d828100de4a9c0ca808304423b0c77c8e7d00c20fa406d82e9227908860378761015e0b248f787690ed61d8404682c90eca09ec13f81c9054a06ec14092a7032a020c00282e9044213bc06480e10daa37a2110c7670ed61004953819501061d8c36986d501c20324276860d236a0bec7638e6904423b3217dc083032a4a9c17d87c711961fdc3e188db10221d8410d864d0dc61bb42718e8701b6499a36ac0051bc2376c8bf806107d244f2369c7630ece39b478285ad0c1a38a477e40af815e03143b080c323d91a1676f838d1df21dac3b38765080239f41f48c008ce71f240594533800a1d8c3b28de51bd2376c860838d0a65173e26891d489c716b412a81618ed61c8c38b876706be0ff427140af82c21d8c3b380af01c2012414984ef0b4b17ac2f7860f0b0e160c03e42fb85f63bf47408f6901b6494217dc4d10166037c8cf429381c21dac38b87690e4206146e084c501e2053424a848b226508861f485ad0bf6322a0b0c0051bca0e343b18767044213bc2f591bb0bdd01be3b0876500de02f4061818d02c2394c72c8e4b010e018415b928d247e3984149924904f613747248e0d050200fc94980cf1c8d058617d8160897b033c8e242fb80de068c12982f1800a1dac86085a51bca49240c342e18b22183a110c7670c1a00143b187652182381c6ff8ddb0bf630b20b0c00505c101be0379249015f1da4264406f8e3e1c5c3b0876500de02bc91f81951c6e3cb475b8ed91e6a471c349866b1e560bec3288161189d02be0578e531e8a1a12057cf451c6d01be110806f015e48fa127c2ef019108ce17880c8815f094c00287630e3e1c5c3b087651bc237c46fd8e0b071a1a4c61890c1238e19ac9608df680df0b0c05780050466375c72d8e4701ca0374037899b019108ce7328221015e13bc0378233097a093c74380dd24d112f67ae80dd1cf9093e1c687630eca16b461b42339e6203747394221800a37941278ed6815f02bc15982b11d6d02be4328ed880df13b48da84ef099e460400280b300de088405782331bae093c728423389de001411982e184a637c2119c347000a138c860824f1e2e16b479140af899e13b48da80b30f8e232c3fb80c1058602bc9018e4a815f133c27691b501661f1c46587f709de1c8c38b80af06be450475b8ec31d9a16b427140af899e13b48da80b30f8e232c3fb87c511ba1f6c2778005015e0e34119824f04323782119c015038605ac76185ad1d9908863b3876b04a20ffa057c005049e37c2037c7c91166223c3e288dd0fb6133c76c8edf1c9a3b747718ee71cd616b42fd85cf0a5e14c47724005800a01bc057825c82f722cc3ea40af80de45dc002c06f000a08cc3b282c107c20fcc90f406f800a01bc908409789de4b42037c097000a01bc057923b044205ec17081912326391a170c7610ec643a400288c1000a08cc02f91931c9e460473080d709c202cc3e187c70f96236c46588910f5621ac42b88b505c2451c01684070826) (q (ReplayFast.packedGroup 6 0x1ec0ae50d18f02183a860c3af0ef142d618b8340a1670ebc19f4f7382ea3dc625a85be9edf20c440f921c9ed718943514f69876e3d863c283fe9ebf12d42dc4f5d82ea16ea7acc78305fe10127abc2c707c13d4e39787929e9f1e0c3bc4f4b8c52189c0184699810e021434c4f4787561de27a2d22907d93d0616c828c9e7b203c1474f3982b6061279ac26d073d3cce18483929e63072413c4f2d810e02147894f2b91a222aa791c2f307f93c4e30a869a9e1b0b1c1cd92069e13018442d91bd229e4704008821a89bb021c26e88629e0b104424384649e030e341e54efda3a2432a77cd13b10a93bde226879700d53bc631586a29ddb00ec23a844d0f2e01a2774c5e11dcf144c2dc4ee58d7e132a771c5910c11394e0498e5303613b761f481910da93b6e28985d70b713b66099813b0a8a0572716c4110aa638b276bc0d30082024a71dc6af1c753b4e14181bf0f1507be3e987ef0f2207bc0894ed18152061a766c03900d51a1631986849d8f1ac473e4ec3883a106c3954ebf810a0acc8b24ebb876e0cf275bc2511f8920de1298f96879320dc1e44eaf862e0cf2755c48f00f93aa6275846c9d4f13544314ea3806a025274fc1a101910fde1fb87789d3b00d423f8e97916a01a2749c83909fd3a3e0d181328dfb0b0c18186b70dfa1de2745c6b10d510b461f083e3075a3a2a132c6130c7d0596066803500cd00561c682b305a2478c0b2801504c905961c6819502c93a2e18f90e09d0f1adc3bc4e81834a391a464c1bf04c223240f64e7d8dd21b9c739c62b0d5139b630184f89cd710242254e698db20322732c0f10275397e32684669cbb04d401684649cb706c472ac0951ca744ec3f14e5191a610fa727c4ef1be139261ae83570e55391e16790d09c8713ac2a9846a9c77189435441ef885607ba71bc6ad0d5138d68ac84f89c5f19245fa4e2d89d61192714c2d102cd388e45a80669c3f0c241c74e1b887e1aec2644e15865e207441f83ea9c23180c0d84e0f817202dc1f04e0d8906180c93c8e0b8f62381e3f381b09c0700ac1084dff823207cc0184dfb8a5204426fbc86322c137c616786e89bdb04446f4c17b0f29379635486250c6608426f0c41108d9376e0e582109baf47640354dc589da17a26e0c7310e5a0e2267ac7f710353246204844c853f068440b429b853e1ddc14d478b85521e2c1304c31859e0f825fac411091210fa4cdc6b10ef121a601580fb067e0842385c8690e1525c68ec927891c3476403348a3831e00dc36a479f850a0aa404288a3000e1e7a46fc6b3054123760428283037e1e7a46dd2ab00d5234e20b84150e55065e0cb886291970b3c1f148c98fde200a463c2ab1187034401f8289114522b6456813491830cec45fc057024522d63d6913b012922ce06882ab007e06f414482190fea22c689d8092915b1d2c1af48a7843e22968db844c8da7017c369479f85521e7a451c081231902be04080ae91430204949450f80c2452a286c50d0a1d175626c85d48f37018c3cd489b810a48d244cc0d91ea5224e26a926291230ab4933488f8eca43aa444c4d32549221e0409272910b0ac4648406b80be01aa033c05f00cd01b602f806c80d3017c03441658106059210cc06104310986042826082cf020c0b3444f80c6113a226c0630899024e0408092894b021c252444b80c6112a229c06308a511460318450843b018410e421f80c2087a251c0870945025604080948133020404c4265810a0992254c0870951220e46988c690fb234c451487991a6220a414c8d3105121de46988989013237c404479191961e4243ac8cb110d1fbe46587ee8fa7232c3e9486391b6468a3c4c8db0f11211e46d8862908b211c4224823908e208a407c847101d21a6449888490cb224c43e48619126218242fc8bf1159215e45f88a490a722fc42f4851917e226a3fbc8e10fed212e47088a6907723844504839907621d2406c83b10a1200644888b48fe322443f84511916614423ffc8b311111f9e45987e68f3b23743ce478d91ba1e323fdc8dd10951fb646e87ec8e17232438547f791861c2a288c8790a211e7643b851080371e7400d47998f32006a3cac79500351e463c8801a8f1b1e3400d47898f12006a36ac0d500be1b521e4c38d032a0acc1e4445d80c211723f9d1fb22891f6e04690ee8fb3023487943418e620d021a1c73106851a963b086a484ff023413f4277811a09da13cc08d04f109ee046827a8fab0234859427d811a09f21d0c765074116ee3b185ba8d531d8435445bd8ec616f22dfc7630b7d16e63b185b88c971cbc32546a78ec21a9a355c7610d551a8e3b086a2867f1cc419f43458e620d1219ec73106791d7e396875e87471d941d1439f8eca0e7a178c49d05e11f2e0a7924a8f931cc486b47c788324352002c0051c051f160028dfa8f8700146f447b9800a37923d7c0051be11e7e3ff82608f271aec3bc478f81e2048a36ad23900cd1b4e301848325a51a1631880308be71e1c3bc45d19042173e45f880c8b9b0ed435f829c8b4b0ab406d83e905bd14ce8c4880089c71734253d2550795100e2f585ed0a2616fa1fdc89110710d46201877107f50bee41d886885e3094c174c097220601ba168c8db0fb10a4e04080d1051200fc049423f803648943fd4097800a37b2037d193000a01bc04b8dd7047e) (ReplayFast.packedGroup 6 0x391a98fc4830c0613fa98ec1bd056e086298dc62f00614c663c186fea62f102c25147db8cbe4a1a0e7c1cf0fb5221e0668886a57b139c95e531581f247a2989c6b10c6212cc35152dd87721e0496e51a3806e468a988c31702451b8e0d083e28dc31b8406386e2a61f09b414e530d8fda1fd20f7c04503dd15962b085650ad63482985c04f092e01f2936c7350c2649b43a95309a59a1d4a947c651251d4c1e3b8818aa60b064c72d53038b76432a980c03d1cb54bfe3fa8218a5fb1e843ab51ffa46220148ff52fb8fca06c2914d2290ead473e33f87868fdf0a240de82ab1186473c1f387bb0fde47748fa821906560d1c1c450eb875a43aa97cc2d907dd4bde1d68184a5eb16d426452f38206062a470c8e10fc94bc601e80cf012921863a8886109094bbe306859e87f323543ab43f787f20fda976c1bd04314bae12d90a28f4b1e943ab52e98f02182a973c47920e94b962419068a5c73d3423f8f36a5c3078c19a92dfa4221902409c7ed10254b7635c8778a5b71ce496cc97321fd4b5e0ba831f07414b567fa84791fe14b4e467881d21fd382e7059274a5a319c421f52cf8ea24b363fb88cc90c3218446b44bd810612f2964c78324d54b1e40e8334a58b11d483052c1a4da1d5a95fc4b50d454af62da85eaa5771afc05484cca5730eb41f052b7881e128a95ac6130c75489e9138756a567078c32052b1a0be3e5277bc019000e3bda957c5032215417e23c847f20bd4ab63d5916908954aae77c8094a5531af43bc4e15860e3852776c4091dd94a9e67a832ea54b44cc8bb52a1a4fe0b8a8c0c3b923014a7e1d6817503094a7640e8330a5370ea43bc512fa25e0cf294cc7b110b211e4225800900d11e6e3cd821aa52f0eac1d0529583364a4e2a4815502694a460de928f8572086a6ebc4f91bae21ba946c04901c201f2433c4d1094610c44268866a50f13b42335285817602e437552838b664492940c3ad0ef149f628a927788421caa939c4ad1dd13d160d68f450ead49c61b483fea4df212c40d5183874e460a936c8cf112e18ea935c765074e1de2934c74b0e55499e3a283710ebd499621692638c2a18ea1b2c365230d497e92f88510c7a1c04383875322220cca92fc82111aa0ccc3818752a4bb12d426552578e96155a890d121066149563b784af099144fe30a913f0d29494e36192518c361a52926c3b90d7e02a41504e73811e0234739524b9f0e406423a901aa493404480e86932049491630a863d226744cc44f523f8112023435e820b054548f60fe829aa4730ebc19e498b811e022c2de497f92fe17244c55237881e458a91ac585241548be04780890d621322355c6a90d561ab43745227919e489640e921ca44715dc0859114a43f1adc13152198e7242c2909c63d24232144410520d8d261bca904c08901160622886c3b322a1430606080bd011e022c48085ed0b7940c6467881d241d400612d86969f871cfc1a546598cb21caa492c3b51249267e1c3920a929b096c1c9869710bf217c419493b8c2a18f2492c1fd05451e9e39c834b0eaa1e9c46c491d8e624302480c08f011620a628985be87b724ec01280bd026602240459209124a240448e83db241a20a21edc0bd017e022404583db12930ecc0c348299052250e1d983fe923b022404589178eee061a414c08f00de20a447bc731221920a641483b922a120a64a689171052250c2b7860f129120a639c830f0112023404583bd20623f0c1a588271052060c40e884102060fac198828511ed245e48b856f0c1e24724a6c08d01163f9481c838d20b5240601280bd02662494904893b027602fc8a887770ee20ee41d983b707b62402492c0890116053c0c14901811e022400e808d241624944a68901077a40c47e1825b050e267c6f29000a41b1dc40c3520b8e861d7a904c089011605440c152078e8616343bf875ea407074c0ea872aa4031cac0ea90e0a3ff02141549220a3f301840de8788a3ef0adc0cc91c0a3eb06f40f451f3a0c611fc83a51ef89da11aa8f6c1c904ed479e026807ca37746ec69c51e19a6a170c6c451df9b26170c69f51d5a3a235026c8c5c31b2147462e18d94a39b170c67051cb8c8247268578752a38f144c7ae51c58c2a18fa8e1c05b1ca146fe8d480c9011643828ddc5c31b1946e67958696a36b1bcc8d9c7a311a90bee7a290a880370bec00d51af8b5a128a8c5c0d30dde00fc8c551ada46e024a6fdc0451bf546a604682c70191469e87491a58d621a928d1c0d700cd03fe07f9124a3431e343d6488780ce1eb489d8886a33f016c018519b8c5a1d243955199817602e4373453385520b7c2999230a32f1aec3255195855206fc1418260a3170a24049918b05c5464e37782e6a31f066c07c813aa31b15048c4c4eb08d545062729140a30f0c5c1db833ea30b1d141b3875ea3070f3418f839ea30302a40c5517f85820f928bec4ef218545de309863ca2e7184c8e451718b26182a8b7c11d067d459e0fe833ca2cb1dfc3bc51618a2616ea8abc2c707c53a1e396877b1d0d452e3568778a28b13bc37451418832119a89fc63b227321dc45551358ef61de2899c823065d44be393864aa25b12d476d51218e0e18ea889c31921c1440e21290eca1e702040428f40a1df082c1a150eb86320d0a872c3770689438e05481750311435e3c08778a1ab))))) (q (q (q (ReplayFast.packedGroup 6 0x4dc440551fd85b20eb440591fd05214ffe2e7884307d54ff60818184a4bf078c9f8852b24bd4fee6d285c51a754fe635d9134a7eb4fd49fbc5c50b82344a9facd711a394fce39c8be89c2b0b640f18e14a7274e4c19a53f183c6472c95993ef8e0644ca9f6c809119d4fae56893a9179518be3a4862f0e554fa66bf85c11b314f9e0e7839e845b1c9438d822ca7cb2d4c2e08b5ea7c743841d082c704f108b6116866aa7c31c9c1cf53dfa15e1d429eec7470e554f6e90891c4a6bf4d7c13c4ba1974217045d153d98f421d4a9e5c3e3073d207e9b493cb103e4f569ea8d16a7af47249315385a70a31aa9eac5c11a454f4e68885c11a3132562e18c94a7a3170c6bd535f8c524d7a6b8c5c30b8a35c29e5d36927954f3e02d843ea79b0c1c96753a184564e826bac5c50b8635d29e5c81f2793170c9e3c5c51aed4f162e18b52a7871d0c395481f8d6e207a9e0c31f23060f343a2836d039e0d7a9dfc74506da0d7a9dec4470ace4ef43aa483b907623329dec8d510ae194a9ddc1e30c26484e90993a6a773078c9dbc6130e6a42c2992c3070e7a1fda40fd365226a207c3bd93a4903f207c69d849d103e2d04256808f075a05d48e3934d0b760964280872907420b1c87b80c907b234b46a08d0f175e185478987372649443e1dd910ea75f233c40e832f0e0e42c298cc2ff07f948469088334903f19fc40f5135875a05d42dd87250e52223c64fc64b097e061a40fd3af103d2d662e28c9e903f2d643b2881f075a44d46a6c5c51b45207e5ac84ad26ca1d9424e8d4d075a05d49a691350b7609643948f13074222ac40f90f723520f645b785c517ae4ea456e4d4d8eca0eb489a85c51b312d66256936516b24c649d78db9075a05d48e3934d0b761ca41d090f723520f649db855f0ade35329dbc5c515b22f4c9dac1e327374e6c85453b383c6485618392150ea94c665ac936526324ebe3c093a58eca4e9298cc4ad011e127498c83ad02ea4d342dd82590e523c4c1d088ab0b8a0b1c40f90f7030a032408183d9066a0cc40f1830714fd4c660ba91c7269a16ec3948d4b075a0e8416390f701920f640c281030b8a4b4c5e74b598eca4c641d681750b761c4c3bc87810b8a2d6298cc4ad0eca127498c93af27661e049d2c3ad02ea4e929d9c5c515f6471c9a68b4504b2157c9d8cf131e5642a29d7c765075a05d42dd87130ef21e042e28b54a6330c7c1d68175269a0e8416383d9237f43dc8df430185fe4c62119c3010465117e3a3845f0aad4eb611584a0a7571cd43a953a983c64e9e183832ea69b0eb49a65277883e49da6a5c55f0ade352a9d2c5bb0e261de29d1c3a7063e0f341d053a18e924cf2199d21106654e7e169829ca73b108431a539b860e48527a3c7651e8d1d063a0866aa7334874198830716ed4e5e3a3866aa6b70ec49ad53958eae233c40e921d06620c1c5bc52c7a58e1d529c9d1110ead4e4606283e2a71f0ec48b242fb877a0bea9c6c02b005a09fc06390caa6f3030c0629378a717057c7995389805a008c0915387805644929c2c5c118d94e0e1838332a7031cb43be8778a6ff1454018537d85ee0a9245bc84b116d4c2630d873526114dee27482c926f309fc01790caa6ef161c2ab53758ade15cc6724ce78ade15cc6735373a4fa432a9b8c81f06694dbe2b18579197d48a691483eea58f4b1c467536d80620c9c9b5c5170e5544e630a913924c947ce8f98f9a9adf170c6b751358e5a44d29b4c7810c194d9e3868778a2cb1cb48b251019e6644049075139a2721a6a9b2c0a9077205d40c353638d8634d29b0c4470ca54d7e0e4864aa6bb1d4439b8b48a6b70bcc152535980b613329abc43b09994d164118330a5a74b4c8545337887a08343255325860e220c455531f887a1332382c7050d3533662b6856f0ab6336298bc56314314af617a82a49d0b4af42fb86031d094c3e16486e6a6031ce458052bd9d0617ec7b64dd781b2375a940c76525013d162be8f449ca7033c7294ed983463b626ffc2031bfd3afe0ca8ebe9c1b036470646d381b21b4a434c0f110d14a6606c931ea52b033c980528981b24a62433c40b10cd464e06f9192a3ef01848fb4f6581aa3d92780c2b31e011e7e068879e8bab03642ea523f8e6e4c92723c0891c8d48ee359930ea3eb00e48fa516f81a60252871c3ad21c53a760698e9c914704fc451489b8566226a449c0dd1125224606d88909cc3134498b4e59833e4af272bc3b722dd393607c9294919706944654e4b81061d843b180871cb243a472b80851c9a48ec72592891cc21c7c38b9344a46b0c6499b4f6b8d5e3daa080c19f0201481e1da923e8fab1df491a4365823a0d921c2c385240d0b1616287d4a6ab014c10853538cea1a242335351a69624c23cdc6510f354d3e0ba85bca69b05d42dd872921c14d2e04180851e654d262779347859203229a2c6510cd626629a1c4eb0a823c129a0c1e3051d4cfe13380c89e7b3cb40f18f3d115d4cf618f835ea67724242e18906a67322bc407828ca66f0ea41cf5335803e00b421f53338dea46cc3ab533186320ea41d0532f8812113a996c1391cca0572995c2830b493bde27482c90d3e1b923cdcef70f354ca643792caa64f13bc0d285eaa64b157c991c5030a714c8639d87371b914a0e67b86c319f5221e01a8886820304049414e4781c2) (q (ReplayFast.packedGroup 6 0x5d41d684b1291a50421e7c1750c2a0e8c1d688af27825164a4f948b0a021c94394911f28560e8487083d1079e09640e780c9095a4d3c27784eb0e825144a4a8bd91aa62d7c44188aa915f4bdc0ba83a3075a1d94a4587250e523a1ca1583a121c24f8c4478259039e0b1c87b88af21f63364256934f09de13ac1169451292a2b7c6cf88ab03c621dc8bb5451a8a236a2457c175075a522c39490e104b250ac97b83a32802061c2de8091093a3c4c457880f26822b7a97bc3a325ee0dfc5af4d7b9af6170c69354758b8a349aa01c30702160cc21d1d45728060e8ca4d870528e9527e1d687651d0d526ea4d94032782527c2e08ad3179a078c18392a50cf23622441c3070e7e220aa4fd49b2806522c3928729075a05d487081cf07420f4488f91a9095a4d3c27784eb0e824f042e28ab9175e4eec69a549ba93652762e28b40a937500c1d6945902ea515a1d1c77f075a05d448091c70bc2178c88f80c9079e0e8c8c8838307f944c61bc91310679380e02b8e02933f16344cf544985b2512231fc4250c7d52662e28ba0a92f17042e28aaaa807500ca2b451d805e00ac28e54958c2a1a5a9b8c1e326e20a3aa47d48f1275500e0ba872d075a500c3a189010a2616fc25892012822524e0528186a4031d9490093e2a8071a2c0ba8705075a522c394851927c6008421f92f7292a50142f69403292605440c25495875a05d4a45872925ee0dfc87082590e0a061c04893fb28ea05d42de849d0b8a3c4c457880f16824d0455c54758b8a34b297bc3ad02ea522c39493e30042223c28d947525ed524e394871b0ede52241b9875ea923078c959828f291f203c44f548d823602940c4548982ea0eb4a44548b82ea0eb42df8f5d095a50142f65489a856455ca0085bd290f13040c354859afa170c6944cdf99be170c66254418b8a5102a3ec5c528f934562e28d14a9070c1ca40c1e324890b9617286f4a8ff0b64852946907d52cce2e28b32a8a70eb4a2993e2a8fb1704688547b89ce179aa3cc76527c64384a3bc02b005e1474901547586fa1f22a2cc31906f25162a39c185030e51c60288122a6bf1cdc9af546f817617b2a36d3f71a3951ae2bd8ccaa8d31e8c42154678a2a42faa32c51508ae108aa31c319239f0dec72b512986ee395a382c6810e0a0c6489491cea8c31454395545f82fa0d0a8e7c681239d5176081833ea8b7127421284c4a8b3223c19e54578b82171468b5157a1c2455c1d0545585b21bcaa29c02100564bdaa28c6c31b3d43ee1f190faa89f235442b8654a89b057c0c2544b87020572a24c1ad07dd511e16c93d8a88b10dc3254ce999d24422a21c56f0ae615dc50751b9a3721d4a5e0c5c30b8a2f02966c7350c364b3488c535d8e721cd45d34705a39e510c88f86bb0e0a098c9e491c70a2649cc2f185bf09624c7c9ae83cf01914c7e35d80a5263d510e0ba93c8a7ab4f145a04d759aea35029e4d3c927a951062e08cc099d315c42ba8ce8a87f348c2bc8ccca87b348c2be8a26a877091c1a8543997ae15b45cd54178ade15cc67547a58f4a14b29aec3ad074250c41929416a5ef048c97b5135974615cc5c84c8b8b8a170c6455109948e28542b68a248e0b1aec3829135075a05d4a0285ed280612b42df872921c21c6c27584ef0e4a073c335843926de140421285c722122d7c9ae85c5167d4d769ae88cd16ce2cbc5a4887f221544269b79109286f3504a1ac5c51b5544263ab88cf119a207443d887f030a040c198852d0e06333468791091a6950ce6448c67221632c2a02c0bd2801500e25684c4a26b1aec89a934e96671704599535f8c361b0c9de4705a6be473c3829405280550c6045941c9a2b170468a5405887a10dca02542fa856505aa02c3ad280a463ca0e54038e0a500aa16d411073d500e1d693f899b3075c13780c899a3334466c9419144a159468653f9a31e0612382c6bb239e4d7c21c8595084a4e8c8c1816d02e209640e794030e664fe4081817d0e0a13229fcd3a302e20f341b4942906a2094c0ae536f99a233649b78d4099a333446818d210ace330a382c5e5093a4fe49fd870519b233466d5855f0ae63342382c5c51b561d44467887b11521c142964cdd9986170c66e51cfa39e2102a15c08b004e4f8a9afc68326bd509e1839308a8471ce439a8be4a6bf1794a11935f10821e1c35d83ad0e5e1d94a13802d0046189c091864b0ce2092c123942b28521d34395818507320d42a14d429274550ae016802f075a1ca49f1942982da04d2a13c6bb099a02240529417284b18a40fa864aa6bf21043c385950d764d7c313864b0496091c126835102ba0f34a02c3d11cc94d7e4208787075a509435d84cd26be02940449417280a19c43a65425a15a1472a11c6bb103e1312a03c0bd280d508630d86c30d2d507e39c873715ed4d7e1b5935ea83b0e841d1808d2821506e045808d074550662be85630af2282aa0bc3ad282200c4a0ac17127c5504ea09856b0afe3342a09ca0f0ace28aaa08c325064e00c2a07c7390e6e2e0aa06c4f52149372e6e582d915d5502e16c8a7aa8130b641f55407833e5002a02c72f0eca0c94314872aa75b1d249d65403879a4cf41b58134a6bf460c1e6935f057a0d42a00c0c3034a43ea9fcd3f927a9210639786bb2501202e1d6880b10820fac1dd839f03160964048828ca6e3) (ReplayFast.packedGroup 6 0x52b2382c5c31a8e140c3824b5196a2170c59f4b29803a048c904473f86661cfc8df8877066646fc18c83050d1644c49e285c3165144c65a0924503c62ae239fc73f1a76485465ac5c31b1d2d0e2e18b4c8e7f0ccc18f8319060a4d8490685c30e7e44c4594cad303c632d4671473fa26218545a18af91652140c39f915b24c94d8618f8319238e2ae299cc6c326c143ee30a8cbf21f62e3a90ac333241b0eb43b293810e5247f60ba94870b7d471e5a09483175d46fe2eb91c68bc348b427e437f86fe46fc2f04aef95de078c5b545e18bc23504a5891d08bc335042e185e11b294716304860f0bba1dbc3b69373099146fe199877d0b0a183a899c5c315a5372e199837d0fa932d621691328b5f0d8c19e437f86fe16ba575c3ad280d16be2d785f323a916be2d78d39196a170c6c68bcb1b962bac1d68175074243841dd8259030e02449ff828c97971adc1998781179516be1998d410b5e1e0435b8bcb23a13a1e2738efc97970eb40ba93a50742438487b85d90bb646a22d7caf3197a374416c91d106660eb40ba83a121c20964163895f0bb64d3c0c3849d01224ce4789437f86660dfc9e085f30b5e21da445c37907fd21de6c785c31a7516be89883ad0b5e170c55c8d0f175e141c39f91bf17962d022d7cbcd19c635245698d170e7e10b49328503113a46fc4328b530a5a0de4a2e437fa7e6170c69d85c306660eb43b2938127d61df4743872d18f22ae46878d3f05b2141c8988ccd06fe2ebc3a2947902be18342e392151276225444f88971116203c45c85af241a427a1bfc3ad0e7e46fc5a0837f144e471449d8895113a225c43b887f0fae22e48fe8539214a040c23c8148a38b07648e253f7a35621b29f9c333075a1d949c093eb1d0e35246c78ad31a2e325c6c9850305b244c4671842d24ca227443b88650a5a040c40553eb875a05d4a4483a127670f5c97bc3d912bd48663be85930c1d48560ec81e3168247161be833ca2631df46d2c58f0c1d2f2e3be83ad22612f1e05d85ee92bf0eb4a15833302ea43dc06484ad0bb24d3a457d15b22ed1c165e588af27d50cce19987051b36171419987051a590e8e2b18d048667257c6d2895f25ee2f1c8e294a712be0e8c18f8305242a078c90c8ba30a4a149c199521587461ca40ba85bf291624048e294a712be1d04a6151c5978e529c4af83a3063e2b7c0f1939b17b12f1e4af83a306322d7a555cbc7276a2b324afcaab07461ca4a5391c50afa15bc510895f27ee05d43a085bea38b0e8c18f94a715564fcc90a85c517524ecc559433383c60ccc8e24aab9556515a9d8ca7d0b8629e2555c17507461ca42df8aab1202529c90a93b10afa15bc3a08a26a7630c7c9d893fd8b8a2ae29d8c1e30b8a4e6c5d7521587460c64a4e4aaba7620e8c394948b294e185418f9215297e170455553efa96a2ae290ac5c12972530490a53b187461ca4a45831916654c6e9f7863ca6331d1c3958e798c5a4c6a1d1d499074617cea0a83ad02ea52c41d093a307a204ea1d1d3b125ee0e8ca53931906564ec41d681750bc2223c1d090e128a617cc1eb81cf27fa4dbc1b7807b04ae1a2473c4d538abe354a9fecadf1aa6078c39b93fca98b05d41d045e18bc252eaa61caad0aee26d2a14c73928514c6698c85a129334ec497b5319a7620eb45af8d7702ea223c1d083430f960cf21fcc3f90c7948560f1921529312aee1b492a695572aac53e8abb0a064f32953c783263146fe0f18615254d17861d68175238e0e842f185e107ae46faa60c5630ade3402a5fc5630ade2aa29fed3fd258d52ee1d681752976471a2f9c3a3075a1d940ba948b22ae1c4ca0285bd030e207c26085f2a26744cc8e254bd85b2429430083ee99eb078c1838cf4a9630eb4a158175111e4f8c87081cf296152ee2f19156a9731cdc39c8bb0a96f07cc1018030a76317149d854b595a6141453993cd150d52ce5e68739280242c29d8d3b128ad50a6a4d940183b2439a9d8cd3b0c2a4ec4a5383ad285605d49d190e1111e4f8c5d781cf2962522c68785010ac64f348738b40a763515ca5385c5075a05d487093e303aa073c12c83a1111e50ac63c8ab91a764ec45d783d928522d040f1948f1a7e43dc35b8cd9095a16fc9a784c50e3613ac74084250cd649b469a53b19a760eb40ba90e104b250ac1a391572802471c2de8d0f093a158c9d854b1875a05d487081d507420f448e385e1223e3362a57c3811eb1118e231866aa95b1d04a3954a7a94e0e8c6d553e7863244a4a0a83ad27cd529e2e294a6a95714548cd542986c61f229f3c3cd06c24f9c3a59428a9530eb40ba888f21cd529e1d18d409b3336642e28d2aa94b1c0c922548fa91e427aa51c8470f6d52862e18acc87f321441fc52198c2a4862a46d48d0ead47fe15491fea79b1ce49e653db8a4a149c9ed549f83c61cdc858549b8ea25236857893a945715dc2af8a2aa8b31adc9404e799cf20c0a1e7c49d1e250e8e1e783a30e0a366a1e7c3a3079e36926b9d4591ae54f9e18f93e7267951662e18d1ea54f0c1c9535415875a00aca0a4ac99592170c55643cf87460f3c97bcd770b86348a87dc1e3060e141c67ac73f19ea4e9a457c73f060e33d2441c0a503150f3e1e791c7075a1cb428981750e86480419383190bc2178c3b2840328e60eb4396851302ea1d0c90089010e83))) (q (ReplayFast.packedGroup 6 0x497e5d78c21214631e2906c0f501ee1caa8e8c19f030d44ce184830716e93a1e079818696bb146c2dd4b4d8ae62d025a1c7351ac12cfe59f85c516b92cee359826d077202a410082a2864f0dfc1938333147715642bac7850c1d0c9e1bf8559064e15d459d920d06fe0c9c59d91d11a7628ec2ac857524be2d0a51dc5591a7615dc2ba83650b8628ea59dc32716760dfc8e88b4d157215642ba9132969b15642ba8b4d1d0e4f1492fc52527e147162e18c969d0f15642ba836519e92d365a686151682078ca5290b0969b1d2c2ba83ad063e0ccc3b2836323892cee1bf8559064e15d41998e8724be48345a691bb199e2d441708ee30ede2bac2f784e7098a109459d93f116852cee9f88b3aa4bf0dfc1938e870ab215d48e8925f24cf2ae42af8ac6a4bf497c2e1855f1a91497e30a8b41293e343a8e8c32706fe2d348e84ccf999e157c2bb8a30a3a315646a091d10aeb0c7c2ba4e8786ca3a1c4afc95f0abe15dc51b51858ad6288a4afca270ad6343a2bac3ad02ea43849f1857504de257a5a6c37f0ab22d341934e878ab20ccc74391851a81471619e833f111e05f48e25185a30a0ccc74391d0a30b0c7c0ba93310aea0f5c4af4e878efa46122b4ce8709910c9e1bf8569064e471a906d4a11565471e8998ab8864f156419345698ad20dfc2ac832710ee156419391c70b862f34a418b52a26327142bf8b26a1f714949eb4cf58aee170c51e49af99ea15cc2bb89ae99eb2a842bf89b08ad30c642b4837f19ea473c6e5cdcb0ae615dc50b4dcb999a34062bf8a2699eb0ccc1bf856924be46fc18c83ad0ab2182490a8aeb0ede455c8e78cf51a7615dc52e4cf59a0215dc67a85c313a934065d78cf58e72185485893d703b210941a1817d0999282e67a8a0b143315cc2bf8a18941733d46668577141533d62af856719992ca60128b28936733d42af8577136533d6554856b1361333e684856b14413306554856715412d465a885730abe335a5a8ccc70ace3422514cc5d0ace31a2382c7050ae6157c66747059a02159c660456986fe372c2b48333241a15641938dcf0c2a2d443828d40864f0eb40ba8575064e455a2bac333075a501430445698ad20ccc6e5837f0aea2acc51491bf294128a62b4837f1b9615d45598ac10d1615745524575866615d48df913314d629e418391308aeb0ccc3458ab924324e922b4c3331b960dfc2b491bf0aea32d419991bf278a078c9ed4575a38e34ea2b4c3331b960dfc2b485750d16486493345758ad21a2c2ba830529022cbc2ae8b488aeb15a43458333075a1d949c093eb2432170c671855d0aea28a22b4cd3b0ad20c14a408b408ad31a2c69d8333075a1d949c093eb1a2e2d0490c861521f6343c283856919ea2742933d2df14621574509525f8ab2497a50ad26724e228529d2d3a5136615744d753a58aea158455152df8aea158466b52718aea158466d52679a1a28942b48cca942b28542ae8a349b970dfc2ac833324be372c906525f86320ccc1d6860f0c121dbc575915702ea17bc06384e724be517c264525f87c63cc491a4ac5956e2b142b089baa3fb4b7c1974f599d1e155a6a3c475029131ee39c8bec8d2b096434a4bcb82ea16fa5a6c3330efa499a34ac49d0d3517ce20884688b5f185434a43cf9a8e0cca1bfc3cf179616bc19983cf0f0a0dfc1d6876518f64fcc2f987290e2a1de48fe8b4c8be74fcc2f98b4c98f716bc1e783190be621da555d4230ea116be3b28333079e1e141d685af0e2a1de418f83190e5218541bf91fd155631ec9f745af879e16bc2f9837f17962aac89985f317962aac63dc5c3179a4ed45a94aab8c2a2aac9f74bcb86661e1457cc3ad079a49c2555cbaf276a2d02405c3751eb116be2d783cf10160dfa53ec5c31799202e40585c327ce1854a59480ba7ce50a45d745afa9520f3e1bf83cf06320c7c2d783271556202c2e193c09017170c59d45af8b5e0f3c18f8319060a0dfc4058a7d0b862be253ed4810b86185453e8739279a147c9eb4af98c2a2be439c90a927ae233c28f88c490170c9c1e745af879e0dfc18c925e879f0f3c1bf85af1a764e945e5880a8b5f0f3c63d8bcb226631ec2e1837f079e2f2c9d286150b5e2d4a63dc3cf274a2ae463d837e969b170c555caab16994fce59d93c195664ed45d453a586664dce3c0873128b14d862e18d92879f4d841bf83cf26e6202c89986150b5e4f129b9cd3b24bf2ae463dc6150b5e2d025a7c5c3159d2b362e18b4e9017170c5a6925f159916be0f183f8879f0dfc9b083cf0b86325c2d78d928f4352dc19e45af90ee170c56986150b860eb43d085af17991e8616c86150b861ce4854949b12f625f446788d511b223449eb9333101607940ee87a3108a10ac28f811d0de64be44628a3d0d8a1b1c06e81a70626458a282c5050a0631ea1e7cd3b157218541d683cf0b5f0fe40ec85ae879f31e469f8baf05b20eb439c90a90f424f5c46788d107761094454880b07420e7c0be8259079e131a3d0c7a121514d861bf83ad02ea0e8487082c704b20ccc4af85db269e061c24e80910eae233c4548f1315da20241468dcd05b232da6a3c78128b11cfe2c890d086ff0dfc39f8d46a42b160c3074d478666351c906d1bf23a947f61d691fc9a8f0c7c18c8b6f1a820c9c38286151b9d0c9e18c83270e520eb40ba85bf011e) (q (ReplayFast.packedGroup 6 0xc1c3ba92c30696057c413882f2a2d0f6e38a877529b60f6aac9c5771459297e0858a5eaa470114a9155918612096c1c951b98c361b0c8dc4f2387063c8a9cfc3bd21460fac12c939ea91f096ca47558f8a821f1aac6c41f0b62432aac5d20d006156261db8eaeab0f078c98d558581ae49d2a14d42900614d3e25a934eab0713bc2738ef0a9af067ca6b4f7d81ae3df2ac0c30b06613df606d80df1ef955fe06b82a9037e00e414182df102607a20dac5fb0369230e1f482ad118555f6017802700420eb4a16527fa4fe49d2abdc7630ef155e6932857327bd55de2999494aacb13bcab252cb89ae4b2aabac7f522760a4aab9c3631d5d357e3ba818494af357c52b85611a6555c615b821ea7cf1c6c9f3479b89c21e6aab7c0cd00d555b60c880dd0f9955ae164827eaad3428c1de87a8aacf1c2429c48a589c222928d9d1b30de9559616786e6aac7480c13b48e191c206e2ab0c83909f1557e90187d8a4ff49fc16f555d881e1364226555b806a01a207ec0fd027555661878390aaaf068c09c435586b60d541a84533837e0a0c29951998d6e1ac48cc479f8d261e7a89ec08505520a0c89e55558c9a554e0de821a901b20343e0555187721acc9c0554f8efa183a708c0dd1c21532607c94c8aa9b012c0914f09827204dc05b801f00f911b6272841908d9004e784844d002600642874e6d88ee39b2a8ec6af2a39552e030834caa934a3412b554781e204daaa2c1a102714ebe085929ca6374ebc380931aa75f4ebc3a952a181ae4a8403554af876652baaa1c4d109f5550602d8210aa7f4834091553da80e00c408b833e936b54ec4da856f136126ee55b8add0ae226eaa9dc57d0aee2ab2562c9b31589466e398919aaa731d843589164aa6f0f541a8552d875e54b2a9ac3af040a54b2a99c4bb0b7154c61b58350aa5f0d84883552d86c23abaa95c05b296954a664c95278b8a31ba133c27304ce0cca965c0df2595498602f9260aa4b1364207844a83ab09ec13b81d50d45548e20484732a4314a4218551f8d3e4c3aa8ec6250d49546e06b806aaa331cdc88b43bf877e0faaa8bc3bd2a1d54562858536842f085c32a551382ea0eb41d0551183c645daa87c309072114d62818534a3b703540d791db00d154360ec9176a36746cc3a9550b86121fdaa84c0391bad541e2698dd6a34346840354349861e0ef41a44f3587563cd211fc1bd047e4c72944c4d32511464e15791929e0306547804ee581523b929f5c3b727d5202e1d7880aa98f1e1430653378d7e4cda9bdc69f26f5391e0d28e46a4770eac91d525d8d6249728b8c77d22e14dd61d494c686e71d143be837326e91fbe06687ee9c17035470548a58ca22294947550588fe00ec034404d809a20f217cd4e306650bb617c82ed0191540e1dc9380aa030ecc20054ff809601f28b3c3b522cd53f61da8778a6eb164c3af50bb8d7e42ea663d375198e15e468e54fb80aa01640c154f98186031437348c7a08e401c7e488c7204153de044808f099553d6045808f0b7d51068a084c499bb510466e5429998650a2a18c3ad0116023405e80bf05a250c2a79cd6d19fe15746a054f19962186c65b54ef8c5207d4a76c22503ad3ba62dc85bf1dd2067c06453db999a170c6714b9b97364f6aa75c18b030e03cc45f54e980b2048aa73c173022a0622a54d4a91979522e01881712839518628a8422a6431d2ca304b43a6422d0a107c20f2915400630d9000a9cb0edc0c58187023253728cdc317233549be36d94cd0dfd0a2e12d828a945328a42af857318bd45862eb9160a3d749bc34b47c3a3d61f0aa71c765075a435aa70c28307d5537e2c385d70c154dae3a3936aa9bb022c01854db811602348705387a70e09daa6cd039208e0a147e454b5811e52d2a6bc1a5074153563b18cc324d1534e3e191eb00dd53461de8b0096bb05cc5ae54cf857a09ea934c51324d1533615e82c30d49532e15e8276a993066c09a516f808245baa63c319067d530e0cd80f9026553060ce9124a9730c648944e45830e062c0458e4501e647c402c806f296b104c0184c079806301c2b98c14980715bc60149e993d215bc4f254a5858e09fa722c02f00561d8c8928e45018a451c037513586be068409a4b9ba26a15e45cd54678e5e5294397942928cd2f1e05b8bc6a9170edca4554b3876e1c9c38c8e57067e155c0d18119026552c60be815c8dd70b3c37554ad89d6119aa15d42b15e552a662d83bd17dd529e1b283171159529618b9268a94312c426252d5a5aa3deaa4fc16f0b7552661878b1097372e3c5c8856f1735522e85f94072913046419f4b5996b231daa43c3bd18ad51e601b8068a8d717146755271832617ec938545d90961a5aa29c411280d5066600825b196d504ea0c9412980715e4601543f81fa1caaa1cd047200e0a0c81c542b9b9e096c62d54298e964daaa0bc6a90db609daa0ac1190061501e18d831d0061330e1908cc2869f0d3c3955405824e04ac89251098a9614fc3954cc3864600c2507ca0f141215f46614a0f8aee15bc5074e0d828a3832674cce9221251ac69045178e96145c191872aa7834f049ffd417287d4fce610920f16814fc605484c8a7df3e6c4438fc8a7d704741a253e78e520d7a9edd43917594f0667f8d410ada36aa9d2d05b208e0fa47fb52df877a27ca938c0dd1c15) (ReplayFast.packedGroup 6 0x139cac654438ca213848de91dd089a00649474885850622127dcc0df09ae1bbc27e46598cba19627d6c4890fb502761dc809d031533a66748fad08f24252674c47108ea3ee2507cce9141e510c2bf8579143554ee2bb857d1a31545e35c82f7180554466588c53077a2f922a3cbe119560ef4626453d8a8e14f43955507953e2a1c1de8a968f17037c3c552df93c24b7c50354dba1522f82979caf315be15bc55c49bb87564bca4dac9b5137551760ab8dea8c7318e47b1535daa861a4c43691ab09494d1606c848309fe4564034533f80aa5652997c413087d4bce1d2819d073d48de57d8a7f03c62f3a6cdc5c51b35486e2f590c1019146de5d78c21077a31e2615cc2b177e0ef4644515b804200bc21f511380b21e3a7c6c08f011a38da7c0c2d92ad1256e85490fd21452496044808d124923b6476857712b53de61d394da9e8f1afc7a34797806a1e5cab748078516096ca2e88069eeb39f43534e9b89b248da131c6bb04c525e674d89791eea0a0c7bc4979850a0a1c7c0491d8f0624724b2c9790b862592355c0c1017e023c04686aa9eff2174ab64f77811a022c1d491129d373ddc7bf82891f193a6690f8e7c9cf745042644329805e00b41944e0b83fa4faa699d26327ae227c38193449a430a8c8c882a49a374f7c9314cc7895a17642dc4cbf811a023c71d4c03876a07f414e4b6b8eda161c3074b278b16435252fc72f0e221c34396868d047a19aa504c4af098925ce396873116d6297c69e47ff88f23a6a3cec4e90b7118e623c8f508b03036406b8efa838b06f40e2832e8af71ce422dc973274d113e383832e828705d49d1406d8a4e1cc45a0857b08b601b439787750e5a1dcc0a18a1d144a15e4504867b143e561c9db844f1361050e22d8141028615f4737872d0e5e34ac2bd845b0be201b43ba877304aa092c6ee81e3243626ea2bdc45b0be201b4397872d0ee60b4c2c08639028215ec2be8ccb1a5634f433d8d330c261e744dd82f318ee0fbc41f88970c7602a488d479d83c645dc44b88b90bfa1bd231cc06d08b61604397872d143a28945118579141219ec50f82d32b0e4eac4d888d511b20bcc3d1884513ee1bd430183ee8b031cbc39682f70b022874512958713611606396857b0afa1a24665445b80da1cbc39695171436348468c81410afe283c33d8d1b08b60b4c9d588cf11b2225c42283ef18da0bcca8889b488b7545c036872d1a42286c2bf8a0f0cf6346c3978d192756561c467953b0206225c3978d190eea1dcc054924d03120a9412c815f03b2440449d8c1504da3472227c1d924350f6e8ad863a865b078c952425f847a0ff2036c06d07021dd43b6825f04a6101212fc5590206512a036c06d07b601c412f95950e5e10fc2098255080e5664396868d049a090c129864d1d2a3ac47758f111e2a06f415584d9043646dc229425f80da095412f8f0f08fa3c6212fc06d04be0954787425f80da0f6cacc813d0e5e1cb43988529197e332c5938cc52636077c31c832d04aa1a3412182530c9a3ac40968eeb171e0aac39c821b0ea61fd43fc88cf0ffe23142c085c101de10343ce406d827a116cacc83db04be382c73d90df00da1ec43ff87ab22f645a41b7872f0eea1cb43b987310d1a090412582510c9a113c74c852919962c9c62e8cc5171e160439c83070be21d4c98d9587119e233446c8aa1105e22a44128845053a4e7c12c8c032476331ca4a929106993a663268f371d723a6432f8f072aa5437e24084831e753c1e15c82ab1e0d3df60de8e858556086a227d32f08a2113c75c80b10032086a73dc13d21be3a1424192f3097e541c73d4e85827a566412f90df1d0a1eb489d8f4d08f6092c1288ea11df63df41498e26a1bf040c3ba95951ecf01540c54f4389a613e2742c06d1ceb120c23d8f4c9c17040c2ac815c88b70f6c413845b1bd637cc2948ddd2b321cbc396868d0c9a09041288ddf1bce0aac0de821b0ffa21747058e7508fa37f273ac72f0e5a1a3432f8e091bce33243778dfc9c1737cc6fa959b265d116e4138ddd2b320f6c397872d0d1a19346f5824104a2377c6f382ab037a086c3fa87fd227621741498dd300aa116c5fa8df4904f092c6f5445b88b611dc6fe445b8e5e4cbc2278df3080e10fa12fc72f0e5a00cc0038037007a01140218df31ba637743468bf5097e08dc123864d1bea37e46ef8de71bfa1364155847704be11421edc07b0ab204f4081815d06de4bcc12582510cf60f6c22d849b08de3df222dc5590eda183c24490df2b3e39d474c8f431d0a064c70543db8e5a15643b6860f02060f6c0ae872f0eea1dcc39884250a52126c86f8e851a062e8c6908d1918da2cd4095845b26ba561c4138aad182a0a7404e933e9d0b15647428f671cfd3df673d84bf2a0e379c6fe8df91bea3df430184d321925492a83c03700da1eac8b495072a4a3d3430184d11bad541e7a48f5b0c06541a73dce771bb200dc03687ab22d2549425f8e7aa1bf1c4c2a990df231e11b42df4f678bf2180c7b352f38eea4bcaad0c0d325574aaca92559f891237caa82c0d92a0956762938580ab37566c79b8f0f08f609546f9559b88e6120478882551be95666acc95178ab2545aaccc6890e5a4f02acbc04f057d565639782beaa2f1db430752c39a3615f450f4a418ade15dc5204a458ade15dc5224827877a)))) (q (q (ReplayFast.packedGroup 6 0x1d84aa85431819a556aa0bc0352add4fde274951ea4df00a49374b438e9e2d0a8a1c19b22854ca606d932899b30c9466c5387875a522a774c5131dd10c8e191943ea68f1ab4a0b4741811e1d02722c73727791dae3b58e448da705143694869803e21a2937c01d286149a63b19268942b1ab49374a0b94162852317c3210c5d4c5e3e384c8a1a71a8c35484ed268d424e2da9316907b015c41e5091819e06c21c3c3870fa93ee626d85fb1cc24fdc44c4fb38c1e3ec63b784c491133ec44448fc89f6306f4947917b0f5600fcae38f9b2aea094c8234889837a4a3c3fe885d0ca20d648318889097e41c2444c1bd251e1ff43288fb123ba205441c82b909c2103c444904701be464c7dc850f03523fda7d8c1bd251e1ff442e86510102021c7e4907120ea0d6425f90629113194494887fd10ba22241298f9a813b0e6c05b80b929824e1c079809c9f570fc41fa87789f5316d486948a78572229a674cfa919d211ec23b84731f553ea67d98fa9090211f47d84fa9a122120c7d44fb39f66424a958d2b120d158ee38c87270e3e57dab1cc6bb087213123afc77f0ebd58de24b92baac6b0b5c36586f2ac6705fc2645631877a58aab17cf47066558b61d991f0ac570c3c7e15629826a0dcc09d51b5a36a1d4a373c4ef0dcd5136081944cac4f0da44a15625a9d60a92954c72f255142660af91609f673ecc84c5623887e015426456219b9237443618dceac3f1aec25884370995229e2708651114d527e77484b90192178e2f1949eac3b1aa4351961b85921ba250cc5671431479604291e4ac33016421f561781e23d628d6d56f019a46b2a33c27503ad3abe1d6817527c50b2e165822e86cf0d9c757475f875e0de419e871d0ebd4bd618b9466a5e71ac49404b27823a2c9a2a5c6af0a954ae618788c4a33317148cc8aa10d1617c497951998ada2ae272cc4d309f520360208431101a0252227c1e3112e2074227863c9c6f57843928f7096d7163490546f78d0a38da375c54529910b4637b877305a20b3c0d292b90dd60ecc0c5919916d639642644b6b8e5e1db43b98731242a2dacb0384cca3334bd45e346f785a20b3c0d292b90dd61bdc1f28175264e466493551f185fa101237bc2cf034a4ae437583b3031647c4b0b87830ded585e16781a525721bac1d9818b079a04048f88e4f06ae1962b0acc212c2717146214c41983e171462056119a7a17146d3560f9b52171469f46eb859e069495c83e102ea4c9c27785ef075a062c0b8960f1c9e1bac3c08e690d5a1cc45b594e90999583e1689199059e069495c83e102ea232c27785ef075a062c0b884cd00b21d9418f812d0a9e048c3988658a573061c4a492b885a3069416784ef1d0246a4045894905a158360a08dfaac171514aab51fd861247f2445c77f075e222ab04c3b72701581e02c9389087d58167618464ac07048408c8e78ac03016472855ff80aa3942935c78524d557f61de8c668fa3050470887d11bf546be26d91aea55b571c26992ac9d37021c74d537f84b6508207bc0f726fd217e34b885f071d57ee1be9166abf33d2c10595ecabef3b0c23455f58f0239a2af9c6a9097e0a8aaf8c5db293d4afe35892beaa5f4f7c32054fd805e09dc13e82c9262551ee31995e0a77f0dec9f5537d8d6e435a104c12104114b0e35c81ff26f9452e09090ea9cd31d848a546db8db639a2960c3b5280e0d0a872c3af21c935461d7952d00ae54ba681c103230108e639b87391a922f3411c812d147908e66a887351b1219ec6818d810e02338c11c92c0828f1d5c0a387d711ad35462bb8d169a1b15cc68b4d038e6a19c46c44a478d7e53f2512c3b503fa55ca104c20921d515962b28a250aee15f46814a4194824b0a51ac76f0eee0ff2512c5651aa215942b88d0c9437286c5238a250ab628d298bc19f28f528ae0cf912494374c5c5158a1aa62f15bc98b49438f0a250a7d9cce908fe3eca953d2a70d19097e3bf825f277d09263b09565049143be1da831d023243ba2e8c5d1065d53f639894fcabdf1b0c37851fb8eca47ec1f055ed8d7a192aaf5c425257557a608a9180abcf18549e650ab860e4ebc46790aaabcb06942f655e38d6609b435455e1896a3a2aaefc6b10d7e0cca9f8c6bf27e1201e361861b100d577626a819910c53d3e1d98f4e9923036c6484eab80963aaaaedc6bb27013a9e06e8ea6abb30ebca9755d780aa52d2aeac6e10dd213a435455d3895e56f22e9c5fb0ba557462b1856f18d1573e16980e6ab9b21bc27c55cb807611fcaca55c98cbe47baac6c2a92b19571e23c9594ab8b1fc43d955c3819200a42334c91855e47021acc4d308e232420e8c1d106b208ba2a5c6250c950d3e0ab8135026614fc2a5834eaad70644ab54fad88223eb2ae0c6b3054955ae1f481b6a6071a7cab5469d8d3a4c0aadfc55308d94a5e13f929704f116c62f785b10b6a3dc2adec6b11de156ee3da88391131475e0c991d69baf00ec6eb422d864208b431755b989ae0aec8e04e6d89a639b2adbc0d5028a01a2adac5491e0956ce011807cab6311c473555afa40609faad6c5490b3556ae06c9260ab53068409d55a789a2102c25255a581f650fa8ebc4d523ad568e0c882ad10c5567e04282b323810a6614c821eab37086414c9278a33f234c8cf5599834604d2acac0d900d5563614182e2aaa7) (q (ReplayFast.packedGroup 6 0x15dc4e356dfadbe2d525adcb3d0b8a2d6ab72cc750b8a3272b71c56b0abe2872b70c3bb25ad5b7e2e28b36a7430f341b493a0adbb576407896d8adb70c8c89a56d9a96e54b2b6ad67327e24aec02d932ead9f0dd49ba831921ce07cc10187310eca580c9eec0f727b95ab628a9318ad1f0e04b6b54c587765312871d0e32a3233c45ce87392d1e2cbc1839587154e4c6c16d81d905e648ec67d93d70a563332b47d5190e6233c48718ccd0b8a33ac3c296b6ad0707f4b3950e3973a546467896cf119e20746669683165e561c87f85c3154e040c8718ce2ad07333493783ad0632170c6718175298a0824a5d91572d5a06949a7837eaceb0764b3a420982ea0eb418c94c5041206948ab5519a76a33fa5c8cb8f0b8a2e42a35c49d1db54ed65ce968f181e33c466693b528d5537e1dc8ed0a76b1e04b418b2f0e72247450b85c319c64ed4a6f8cdaa76b157ca8c93b52da924762bb891cad071e042e18ce30ec65a0aa80c7852a015a3eb478cfeadaf1e14202568fad1e303c6788b9d165e1ce418782db2b0e5b560819181154d5a3eb478cfead5b0edcb6a8a0aad1f5ab42ac968f1476283c08e837721ca09340ae568fad5a303cb4793daadab04740c2568f973a333463393c10abe5b3c66d88cf22c220bcb4756ad981e4f6cb6a8cf1076e1cc43b18b9d199a1ce43a888cf0b8a33ac3c2899b2d5a33eab6acc0f2bfa33f45ce8c67061e42a446788d9105e21141c783eb04b20b4c16c924d154d5b4e8a18184ada307f4b4256cf8ea61ce45ce56cd8dba1b7c06455fdad9a2dfcb6695fd17e15b3660783bd17395256901827c99af096ca4a4aa3ac62428c551825b19ad5b2e2d58f1285f706b417d401b8036128ab64c25b1e2530161758c04ad8f0c24a4048b784b61b0ca1088b728a95236a468b6885470ee415156c5a9860612b22c7250e525912b61d28d03155b060ce8184ad7f581c0c5424f85fa093ab5ec1d92d015aee12386fead7312ccb0c56b79e8e4bcc19356b58e620edc73456b383b224ea457c6130e7622bab58c3eb2d5f0964169924cad5b185468d96ab8a3e4ae2b54c1d926b55a9e1d99538ad4b03fc0c2538f8d7e4e3a6d3cda712755a8e0ec93be85471afc05482a2ad43096c84f4da79b4e227ab4fcf7102f23d7c25a86ad07361bdc3538e810137026c26453e184da4f84af1569da99a038c181569bac4643b2b4cd69907363dc2201c4ef08055a6635884b52bc21a9c3158e4eaa6722e4a2a522ba33654cc0184209841248aab30c1f3296e18c4b305697a5f251a6a349454a4574d347ae82692335129e0c891b523660aec26b80dd094d226e01f8287037e024c915889aa82b0484a0a569581e204d2ad2d5a502694ce630d9338828f15ac0a35197884a465a7b4c3771ed15a4e10582a4ad231e141d98404923b042c88b41b983321e9a0d9c6b7123902ae0dc80ab03655a3e0af9558ad1b1b0ca2a52d7875a4b5ab45d17b0f56546ab44c4d308955a1e12590eaad0b0944b3954e1877a538485156838d6e23dab3fc7352cfd5a0617b9672acff1b0c8da567d8d825152b3dc7532cf3233c40e96779a0643fab3ac2d32ce70ee405486bf054959c60ad9180a98b0c64a6243db8c26140c39d842d07b5513e309944ea59f140c967566f884a14b2b36c729233659ae13a90e0acd31cac1ce95628d531a8c35482c92ac5599e16395b0a97f031c1f24abd8d8a13cc3784aada97e2af42af8aac9bff00b48c38dff2ae559960c587770999598e6cb825b18713f063b6860681a303447e380df1f81034606880d3208950a63b687750809369e407828a99cf369c6738d1ea2f345e403751cda39a332a643ca29190e157463b44e1817a3ddc1f0445189c21142994c4d726512efe39b8bbe9e03134427c922d0125286e99094288acb159450d4835832a3c041c6883522ea05a2283c50718d559863b1872b2337146c28c8030883f107c8cd565f8d7e1332458c8b110a9597626b86ef09fd3bc6778961c8493092403746978ea6233c45491b505061a5ab2dc7350d864eac8dc93b7236a235429987a301be1bc28dcc735237135a66a78da71ad2156c69e565983860ac41304487890e4502b2ac6b30c6609ac35248df875609b446f5185858a45241af4ef98abe461276bd51f1df23b5a9a4c08d2691065e0418196a06340c43a84f2ba2323caca10558b8096562a5decb490abe2d024efc4b92ca91586b2c856113be157c4e945618ac215dc5de565993a22e7c2b58bac8ae335042b88daaacaf0f74a089156acab17642de54a1886a5282b29c03701aa04fc0335651810a0aa48e04889a0fa401c83a906b11124082923d2b7248e54928c3c363230d451e0cf84e7224e00b48a3564f884a593610095ecac9709ac31994ecac9301d412b5647896a56f2b22d6050cd5590e36092beac8318cc0eb529d8e064a7287ecf3321fa1d42891c77122453bc636f8ef09c5f016c71741ff83e207fc01854d1a9a22c42b1fc82f072555661de9558ac7b416482086ef20b958ee184924486e30dc490542b3856e0acc80842f585d60bd490d562f85522322ad8c71d0e2a1c8c39495aeaadf03ecad44bbf8e722efa848c18f2121556e979962e9e470ec4791476b8eca1daa95bc4d9256d5546388963aaa3f134cad84eab82b23aaa705c37b1c15522e35b84c4a87f) (ReplayFast.packedGroup 6 0x438c2d58f6914314fb608e93f89ed32efca3193ed075e366c3a888cf112e3da4b0156b3834a1832b01cc1527f6504eb5993bea7db2efc6cd8f4f27da2ebcabc8be89b37159c2b98d0e943316ac33d8d9b28261d3c8718a190b3615d4b62546b894e0faaa09c74f21c6166c50c85752c05366e2d5867b0e9e438ca0983332c060ebc1ba8c1527f62efca4d81d92a8e0d1260acd9b1a5916ae33d874f21c630542d597392e6e4f747a7972527da51ac5f457398ae65c92b9bd3dd2d1d5c969ee8c211a762ae45d7825b1f0231e4b47c3af1ed35a3c7b48d01834245fa2d5cc150cf61d3c87185ab1eee5b3c68096c5ad8a0dfc5f056c586fe51b639c875111b22114a368ae68b573404b0183750b562ebc5f48be128d72df454385c304b62f34a3591388b571ce43a888cf112e20bc45490990b5634ec2e196911286363c2f1917e8b5749946108ab9061e096c7898393093a16ac76d8d16a13334b45738c4d1b72170c12d830f1b0242641c956039e9e4fb45d78be913c210b4b9253ed8e721d4446788d927da21145768d71196d4fb6417889724ca5cc2680c5731a01305633d8c1506f64f749ff83b7239e04749df831d24120764a5b828f851e12c4773824d1db130563a3867b0e9e167c60a8375221a5c1c017846121cd305619983b70cf61d3c2cf8a0f0e8e438c8a88c150a264fb418d970d08c250544419406a7db1d8c1db91510e621cacb0196c498d70edca444c2f840601641a24c1597822e8456487390ea2233c46c8897105e22a44228c2f27ea49946358bf313ca512460a4c2faa52256c61753dd9eee4f72147cbc103162e8456480910e720a3c9f68750985f30e42e08c2ead971e841d483e0a98b15643078564a90f04744c1546d876e34b465585c305b253146c0428b977e1d4446c884511ae1f5c46a87a3119e202416c90f3214a515426b86c713c22df45f0828b1a364be41f581e50a560644ad581489ae30b64a4383ea98d70c3c975825b07265b2c6354c2d974627445c0944914f1304e54c8a8b2c622aa25e0cac9178235c412d8c2c978351b412d8c130b8230525d0cbc1174150063088727280218f256cc2d915b15cd6ab38fc2ae6749e42688e34ae4b498c42888d5175e15dc3ab45078a0e31a2a9ec37b280e54f2b31c78524292d8eb928b62ac2f05d494f9473005603d49f1559197522bd453c959116e12f3e5e785c517492d5608282b693070ecc9fc41958e72170c2e28b551302260c6cb939b25a61d5402185210212233c9e6882f0c42187c3ca87890fbe1fac0f68281066630e4b3195911c3e06540b342b7904a3f0c1a681bd056e086c3fa878d0c3e14243fb50d586f64352873d70d06ea439c85982032c2d117e2c1845eae6334ec6108c7925d62ae2b97ca1f060e266439c8a2f27364b4c3aa8043119e2334412954b1a0e04147e1834d037a0adc10d87f50f1a187c28488c4a98b53141f5572d97aa17145d5553daa7a00ac3d0572b8bae5c3ab94c1a522fd5c9e4ce8f2d131d4396101811f21c9117e28985d708bd3be63c282e094673be4685857714655c965ef8d29149e42ac6ac5717ae2e15bc2be89d097675c945d98ba2ae4b15bc2b18b9eae47164486a572195f615bc57a4b458ade157c5a2571f87620bccb47571d9a52157c6ac571b8e6e1ce45dd523585564a82133d331246a05b413380c896ef483c9d38b769767157c5d952c38772028c961571982ee5c642de872929ad5c660bb85be960f2da458b8b0714da4bac57b4bc397862e926a5d719182d0e8e6a583a2ae332e946938aaf25d631ba6dac7351b695c5e4eb857717455c56696857714a15c4e69a857714b15c4669a856f1b3d5be65e8856f174d54ee9758c429e9f5be45f04a3faa7628fa6a9c6b50e5e3d3a691cd230b8a354aa0cd419153d5c1eb84820303e65c1a5e9cbd30b8a2ea29abc0a526ad5c3e2f18b5d02652c9e1bd8b26ac2f03dcb0b570d8e520c747ac570b97b215bc5d75709876e3aec1a28121280d5c1e1db9415280e0cfab82c74f0d6e0be433f93b49b6b1cdc39c8bb698930804b394ae39b6a2f7c5718c492dee329ab81c205277d5c060cf85ec993b53e41f24adb8666368464e8bd515b65bdc61f56ff8ace15cc68256fd8e62473c1db872326f95bee1ee854720b55be66558db915ce3134b7bc25b12b55bd657e89d9174a042c9cc56f3860e1ce46819114a4471ce418392228e832f2c3a094baa7bb0dec398876506321f249ba81f30406045c73c93dcade315fc2b98a1c9787170c5e1549781e25662564d497159142de3c290b69a3f0814ab94a45948a347c2be8a22ad27081c0fa803099cf1af4b4945798af2339a86bc3b721ad5bbea0a91868a2f1cbc3b086250a2d3c5e1788f16aba31cdc6874d239a46158c68752f5aba231f42af8c6ca17f3e6c7eb813f1fed189e85f862725e9350e68285c31a855b8e87c920cab275b8cac98d04addb31bc2e18c8c945f28bc683856b143d28be2bb855f145d28fe51f856f14395bae6cf85c51a692d5e5ab85c5167151be64d85c518e12aee1d383cd1575178e28985e283ab07543534d19816e51ba1d1c3a31a3157fe1eb83d90191522618b8353291204d2669c4c52bfe1322662ccd30abe3312616c5c30b8a30b24e1c5770ae6270ab74cc790b8a3282b73d6e7138a15ac59856e78abe))) (q (ReplayFast.packedGroup 6 0x59fcaf7865309a2549406f90c88b471a24a0786830ea2233c2d18c711946140c30a8d1b257210945fd92bb064d168e3a888cd10fe233c454861b0d9a46e49298259102631bc28185372572171c5fc934d0b463232409c75111aa215c30d86c30caa01843d195ef2cfe037c8dc8449119a2094a4d965b227a0f1cb1546cd8ea2233c63a8ca70a06346c95c842517fe1a5e95d837e8a1b27e49118b16888307f42e641eb8c36085c8dc86c32cfe57bc0df869701be0b7c40981ea86831d3c2cc93950d1211bca07875111aa215c46788a90d0651bc30d8341128e31fc4a28c852936346cb2d91b90d86494c02381bf2572194c28692468683186c341874f0b32503c3a888d510ae233c44b86cd06820954b7286c30ca611045f3849a8d9b186c4fb8a0513fe140c3664341a1ae04dcaa380fb049a0d029cac689281e1a0c9ca8c69190227e463f8b17190a2474b2d53958e9e0e249ca90d70272090c1268491018603143728888a72b27dc4e08503060e4b3450050d7aa8e42fa611c73121ad2f9e21292632a512a0e5418750957f2afc9758c2295c32f9c570536d8c364c92366d2b92cb506ae0a38149034e06ac93044498c361b342248652842f186c3678216a6bb1d4446b87d7119a21fc0a38539029206ac20490b2a6730a6c5cc4c29976a561c53d4c0d8d32498a596c4250d292a8e4668825119e20bc5514a8995125a346064a6994d25a345964ac395864bac6144cd5957e5a346ac4b2ba4fe0dfc87582051b5928464cc8b2b1422143c66a530da3725abcb3f450f919e207446693a70a1e43fa622cd552c62311295ec29d054a4284aa452adacee2da293fcd5d2c62313a4e3c9cd1966271a14dc61b23721b0cb3f82590caa0b4c14d82132a912f765ef8bdb17ba32cc5da50e38e9e438a92bcf772d9d48ce3a793b49bff0edc6ff51a181be59722e9c4d50ba5108639284209cdb037473641b581ba06d21d5c3ab27c13c8e3bf8f22872f0e5cb33436d86ae55ba12fc36d04bd454e268935ca1cb1d949b6423f80c208fa859c05f23411fbe01a87ee9d37018c74d48e181aa238284bc725296533660138cd8a12b144ca4f4edd88f24ab2753c0391db9295e06d95a28d3b064c75345d38326174a210c4210d3928be5178a56a0a3035c93f4da9a2a6557a3cdc2b90f3506d60c981b49ac7481cafc4d4fa83650b2659c73b2671083e107970898d70a3c33896f318d531ee63993af140531ae3ab88cf1152225c5b4896b16c92f9ea708c46953b1d5c46688252b0e2c9c54e4b558eae2a0e4678a2d9152225c4b5c61524c624ec34cc425056f076434a410597ba561c54140118c9a00440ed830711b22114466882511aa1e8c4678809020a0adc528850f80862094183954b16a90ade879898e820b28b44b58d59157a43c4a2a92f90d8e069c287834c802326dc55f8043119a2094183954b119e22a408282b7069a004434c9291261a07b234ac2a30d2a3b92593c37f15062b04b188a92885310a430b863a95c72da43ab88cf103a225c57192d306622f74383837f2bd618ea571d39516d126ee1d589ba9467551c09b831d2165279e519855f0aee279a519c9e50ad63042147c28f03fa28cc56dd6850f912b3e35f80a1257926ee4dd93ca94670a3c0fe968512c5261e3a3872724ae501a4b1c1fd22ce0c6c151967305d609fa2d5d09520a21bbc84b428f8ce219d4147457988760176052805c851f258c1b28963130e0a3ca5c968e851f258c4c3948712c6261c2d593bf03b204741d78333221a4394a9e802d06f61d3c59390e3051e1d3c2bc498792c616ac4c3971b14661d444678897105e518c57183b7023a4efc0ec81851276057c5f38c552ab232ca519d71d1a7e5c6c2af852527ae358a50cc3331a9e2b6a4c3c9630b561d3c9ee8c7b0cf6438c69f85732c062b8a4b1c5ab0e9e28cc3a4831704560d8c1af81a114320ebca96948910d219ec567859f2466258c2e28986959f1e142ba924f0c19286651983170e920d8c115835f034231ac33d8a18946716ac3a78acf1b5228ca85ac2472d2136a669f85c51b5215d433d859a946728cc85a837f1b7942d663d8a3317da1d44466882521694e5e30a93d721cf147c3fb50b5997635acb188c58959f1d3c5678375221a5b3c85a8d0192863404b4850b5a21a0dd43a39707005e19ec230859f21cd2b3e2d5874f159e0ccc33d91bf21c642d41bf9484959f31ec9cb8d3f0b8653fcb958aceac0755e46e654ff8aee149452d93d7149d4e5e5228ada9b17011c15b4c3386662b6e56d85c518ea2eac69b8ab52dee3072567cd8b19262f2461996f7159d42d62b9857f144516ae2d583652169138605f84e09b37366c66d855f199942d62d5867b2169495e230866aa46754b40f98d512bb203dc6a883170e920d8c115835f2dba39e423092572aca4e5a50cc3170e920d8c115835f034247ec398812f295628647bb83a90f41286618b874906c608ac1af81a123f648cc70783e1143202fc7b450b5862e1d241b1822b06be068439890b5075e54b46a8948910d24c649e485750a8a531a98cc7631202144c98c50b5862e1d241b1822b06be06848fd90b51eee0ea43e48f69291142d618b874906c608ac1af81a123f648cc70783e1017e28646358f69862e1cc409794ab296d28661b190b529fe095a2d5c67b0e9e) (q (ReplayFast.packedGroup 6 0x85c85488d510ae1ce40f5867104020a6c145d72f1671085e3a7859b0682288a0f5c74f00260e2485488cf1152225c4b5801a8293004c0e3867f0e9e0e2400d90a9119a209446788a9105e1ce410a832718264bacac38b0480371d3c2cd83411439004e3448217038e07ac1478013056e1a0c6da875111aa1e8c0e0801b029107065dd8bb72d1a29ea0a4cbdf15025a345ed401b9b6a1d442e188d50f46215c46788a9119a11bca4d86151a363cb4215842f06fe4e5c0e0852b0292006c1458be280371124b46892316f6096c18a801b0d3505263a888d9108a26ac5428a7521e20c548598148856f07ac344828f1b6a1d4446788a9002607f434182a3042a09645ef942117b5052646b87d70291085e0e381eb051e004c5d38db50ea223543d1868917565a349868a7883d7004c0e38757119e21ec454868903d6274c57b8b9f1776042c2e1929d222a4b1c88b8bb10e0e1c2418281d916e614b4a89842507761a54a0593d883d71cdc00981eb137e085c34189d8842f1d5c46788a9042a561c4d541eb8d0607ac28187370d12071c3ab88d9108a004c10b82b717be248448f8a8115fa4be416c891d28d50ade2378327056e29941458afe856f2474ac38a74842f1d5c46788a910f602a410a8afd021659bcb2f4215a936185434c8d1a83d71cdc0098af502961a0c5d2414b8eae233c454949b0c2a346cac381d9084a1a5453c4013802628dc0e390a911aa1e8c009814b051e1a240898683215223543d181eb1ab235549868cd483d742a446a87a3119e22a441788cd0e72526c30a8d1b03b2109434a837f15864e5c1878c252d1a2a320f4c1e90fe2216a089cd0b1a0e5a348dc967f02262aa20dcc30f272d052e00990a9119e207439c814b280606e43418b46837322a4417949b0c2a346c0ec84250d2a0dfc583414b802642a446788a9103a2cc49d3814b0d0634120a5c1d90e72185468d9587084a1a545544013838e42a446a87a302960a3c0098689028e140c34190a9119e22a439c81b91496526c30a8d1b257210944f682b7064d06e61db90a911aa1e8c46787390c364c2495c83050372293c4f5968d237259fc4db825905a607f491e945f074906e630d90a911aa1e8c46788a90e72526c68d8425056e0dfc4f8968d1359051e50f8a232d1a46e4b3f89b102270964169844080271a24089814b08de1a0c0e390a9119a21fc91f8503104a58c414788cf0e72051c4cc81eb042a31140098313062206e4081968726e906e628190a911ae1f5c467887b0e7214b40a4803b26b9004e39c90a9119a21fc29b84df104a23543d188cf1f8623141a681b90786187c31088a500260b7437942158a0642a446787390c2a346c21788c50a560c4c188935c83d722a46288daf2936185468d869906fd051e39c81c72152235442b88cf1152085c0a397271b7a1ce485488cd10fe140c29b923f09be235c3eb8d1b085e14ac0d54113838e052c147846f0d121a0c85488d50f4623344129631042a044c0f54215876a0ea45458c1d2d1a30620f5d0a9119a2094b1888cf0e7207ac4cc8c191a4a0c64a4d86151a360764462804706860c4c188810326b907ae39c90a9119a21fc29b853909be235c3eb88d510ae085c0a3930912c234a4182949b1a3607640238343020606aa089c32b2152233441287390e12142caa5811313323494a4d8d8b1a35044e0a38d290e7242a446688250e120d3410a88d510ae11247e183c32a96142428588d70fae233c454949b1a363cb402381ab0f2a05ec089414b838e052c281868903d619ec341850d0a1e272caf38a4a8a1f42a446a87a3119e22a430d968d24a64f3424e93f11351143652a9427139907ae344814b0e9e0e240e3867b2152233c40e9403119a2094b18846f0d0607ac249850d028e2c3434b8b608a1b2c3c34b8b6283d7435caa282532749052e33d81c72152235442b88cf1152207439c846f0d12052c50f8a23138a186c10b86c324a659fc18393a721fe4f3432a865305ba06f4021850b1d360f143d3414ba1521ce469f81471332143c59c4147a1522334412963111ae1f5c46a87a310ae1ce430d821708925a348dc86c32cfe57bc32a82dd00c208548ff9231034e200c0a3814b23b200dcaca41c7a81e1d444678897038e07ac5c08b7f24ca2e1c3388b7f1706503c3a888d510ae2e24659867f171507ae3a7940f0ea2233c0e3859b112e07ac14783890ce2438c1a089f724ca27fa0f5c74f281e1d4446781c70b3623543d18857112e168c62f8c691902499430d8c7f0a1a0cac102867f190a57bc36181eb0ca6401c23c82551f05168ea078751038e233443f85a313ee28044fa86cd888e48fa2d1d40f0ea2233446781c70b461d3c2cd88d70fae21fc46a885710f60d0412586cd1026140c91f89c118c60edc4fc810306860c7409b49f99a8e14b24e0d40f0ea2233c30d844725722fc44a2d54721d5204e6388c7519663172366c67f0ea2233443f88cf112e31e491f86cd18c6499465146cd888e319a2d1c74f0b360e241a089f714022704281936c86833c2486b41c78cf60d045c18b810a0611bca07875111aa1e8c42b8b890c3611249848689171646e4361967f2bde0aa40e3865501be08643fe88390b8a13e21a0c67b08de503c3a888d50f46215c46788a90d120d042f885a31902321430d86c324a6) (ReplayFast.packedGroup 6 0x147c95c8c00869b0c3c5814341856e0d341a083cf26e63d3a1e7c3331e9d0d060f782b706810d3615b81ef0e721d44467881d03d20d0639c8751119e225c932837f0d1248ca15bc107056e0a3c1a08dbd261a36ca1a0c149056f041c85488cf103a07bc0f4cb65280629420dfc0470d8646e4af78653037e07a4a8f428ba152233439c828a820b0e24344810485170c1c9cb41ef9a5a07bc85488cf105e0ada10bcab125d630620f7c1071a5907ae5969262838f1c74b868457280d04e69d48138835731bc54c93a91629069e4db92eb13d504e60238f2d0c2a1ce418390ff03be4f34aa5840d01de1e643ca88050a22169c2d485af1e26556415a9230820f1ce4541410585ee1ae495e401bace609440f54011803600445f4401b8022359c083801b020a0a3c6da80110ea2233443f8d3b0272297428182051b6a1d4446b87d7119a21fc41288cf10f658c491f8683034e111c4fc81031655069e4a28c0a82730a3c656923f088e1a0c63241078022006c08286bd0e9e1a0c2cd8a5d0682094410b410580360a3c6da80110ea2236442288cd104a233c0828139038e069c083874f1b6a1d4446788d9108a069c466887f104a48fc0d5837f1b5a111c67641abaa32111c93f41a7905e35745608d570c260fe4a70837f184d041e008801b051e36d40828751119e233441281390a06041c5298a4d0c264ae41bf89ee820f004400d828f1b6a1d444668825020a04e423781c706561a246dc8db50ea2233443f923f0a0614dc26f8063119e2094b1888d9108a235c3eb88d50f46225c593837f24fe315449992b5276e58d497c82d9214a5154878842f03ba06ac0d383eb2b72041c0f741c78ea2233c6568c83194a184c28192b906fe2ff209ccd2718e63424b18837f1835041600d81fd02720a8a00dc01116d2041400d81c71752276c5dc810b0e6e140c90b9115222e1e9435d830516f210941d68175284a4f8a0e3c01116d2006c082874f07121ce41838751119e235446688d9103a31ec3d1882510fe2114aa581c70cfe19c41459403142623bc5188a5314b626e4223963525f24294a2a85350b8a064c26b84f71bed0a2e3a7859b068228820e3c6830209006e008801b17d1052e3f681ec820b00445b4814b020a2da439c8751119e207454e81c19a4e500c526414b80222da400d8ba913b6042c571401b8022004e3ab88cf103a4ab2008c1c70026004400d828f1b6a1d4446a87a3069a0a2c33f81c102950a2e1a6828b00350e9612c8c02869b006c1478db50ea2233443f88d510ae233c44b80110e9e004c2cd834d0292051c1d29265176a2f6c281910b0b8e4ba45e743a59b6a1d44466887f11aa215c4678897122624545cf8ba5174e29e4a4d86150852391422381e503ba1b3c32b82190fea1e342858538869b36d48718bdd2af2052a00dc0110e9e004c0e383890eae23543d1801b0ce219fc0a5834d038307041d283cf0eae235442b8cb317c90f3e3ab88cd10fe1b345f143a5972a29dcb468b98869b19c46da867f0c6e1d5c46a885704021af41a68bbb05362eda1a6c75711aa215c6da834d0e9e166c8038281074a0ee495e43a584a608f47cd9021007206f40f687eb22f60874976861b0d9e39121a6d3391729052e5c78b9f174e4d7c5d5401b838e1d5c46c8845119e207444b80110026006c089814b21c649945b196f512422ed448f8a8107161cdc97c82d9094e4f620a5c0110036044c3ab88cf103a225c3a780130b360e2478e814724ca0f3cb7a4147a4660dfc5c9411395ea2e94ac38a7880371d5c46788a9112e1d3c009859b07120044871801b24ca2bf44ec8bb502164ebc39b92c71fae1c1c0ec96070d29006e5cf8af5174a1cdc0a540118026071c85488d50036044c008828f028e08141a683a5085635ac6b087a32d1a2b1a215d0a9119a21fc467887b0d9a11042158c52888342a446688252c6110ae2818f77229643ac08181190a5a3d2c8cb43a58e6242a446a87a30e9e2a8c1d287651eee0c648a590eb020604647a586bb0c961d34212872b0a021e921d2ca8918110d36008814705170a2c1029684851708140f5c7c912c5051e008828f02261d3c009868c80231d3c009859b038e004433881130036051c0f5828b0e9e0e245b390a911aa215c1a089c6851742a4467881d060e43fca018521259a29620f5d0a911aa1e8c467881d0e72284430d8a69279a148487f4147aa8e4602008c74f0026071c089801b2152233c40e87390d1a438cabc814716ca4e9c00890fe828f044c009874f18d61a32089c67f028e044c14787310036071c85488cd10fe2094467882f0e72004c35b970505f255e462286cd157d051e0a4811380361ce43a780130b360e2478e867f02261adc17c95192af25bea089c0130cfe4b0c95d932f27e1006e0e390a9119a209446a87a30e721d3c009859b00360a3c0f58113028e0d04b18824b04a21a341458313128a3062189c3111a7d0a2e35e8217980604e609b8139231e551407d802b01864a5a0f5c01b03d60a3c39881c72152233443f8825119e20bc39c80130d6e5c1417c8c1325d630646088447236e5cd20f5c01b029307f4b40401b8026071c3a783890292085c85488d50f46233c417873903d6006c338828b0623186cb4686c315424ef4554401b80360ade1bf973083d7004c3a783890292)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b4c2e28b14834f1d444678897282500460d38a5d002215dc0d38d3a8ac32da429ac10325b1069e00881a70a6a2744b8b874f0ac215642e189d50b47175c3044535802215dc0d38bae885f34cc58041a7885e14d439c80110ca61d4c467882f0b4616a40d38a270ae626f497585c30d06278c8df8a0c834f004429a842f0ca616a42d187390ea6233c41788970d2e14942e19263147246fc0d346978a6a10bc32987390ea6233c41789b1143a4bac19389e48b531ce43a988cf105e1d3c4da833325d627a22d1c0110b52168cac945a98022194c39c8753119e20bc29a874f158a4bac2d44653940e10be00885770afe333434180110a6a15dc217850f18420c9c69645a9864e279a2d3cb171536520c63f45a38e9e1a0c505453793ee15bc4fe440d8e721d4c467881d21fe15ec4668825060e552c2064535802214dc29a8a270d0615cc50b45358a6e14d45284537802215fc2bb85370d06333229bc0110aee34b429ac739094d10360218753119e22a430a8f2d27ae077c46280ef081a37a46fd4511938a15bc4e444a78ea6233c45484a68a1f1ce43a988cd104a0c3c286c3bd0695129e30a93d70d3242c2220c7392cf50d36183834c885f00442bb8c7888572a4c6b88c5485f30f146fb41ef92aa5584ab6414988c204162cf8f58814705c4b60965680274aeca5a93f08023004c0088be88037109408191208023004c0088105051e028c0a4801b1556233c46a88a90f462ebc0f78bed16fa2a1c9bf8be483df46fc17c93b10b862f240f79454803704140fe801a879f2eaca108ba685f30f3c5c04149802604140518baf0b860edc398925926f9028e082828f0026052421580a30eae235446c87a3108a0be42e28a7f17aa5a345e8442b802604141db801103fa0bee5d080a90d7e49cc56785e31a41052600981490666028c17d85c517b10bee4e88ba3236e3d120a4c149020b004c008810508562c045d78b7d05f62782215d1bf14fa2eba0f7cbc90d862f12082c013020a07bc199875711b2211417c85c513ae2dd457d82fb8216489a17ccc2d175507be33f8011002604143ab88cf112e0be4344881d0226051c93281ee85f30414009867f056f1d5c4678897179e044c49d829b8b8a48da082c74f0712004c3ab88d510ae05ac08282010ce21a0c5f6942305362f92082c1050022004c3ab88cf103a2d540f7cba515fa27640859399237e2f0a082c013020a1d5c46783b905021d3c1c481ef0c6e080435e86710d064af42cf82d3200e094c11e8f9b204200e40de81ed0fd645ec10e931d0e6a4f620f7c8a9112e25ac5e7416b85ee19fc34496d4820b004c5c640a3970a17145c0401382d6028c08287390ea223644228011002607bc69d8dcd056e35c457642b7a37e32d20f7c7390ea223644228333056e07bc52d8c5505f6368215bca21156634dca248d1c83df07bc1de85c515b20faa0f7ca9313de512461e401382d6028c39c875111b22114467882f0772004c0fe81ef0d7a4e7c56d8c5683df004c14780a30e721d4446788971b724aec21281c1a56a370a0dfc4091db9004e051801282d7028c65b41058cfe004405187390ea2233c4178105037e07049fd816b1a4e4dcc623955902be45849e8416b876e1cc41bf937d07ba43340b541c1837e0a3c0518cad020a31cc33f87390ea2233c44b8ca506fe184c95a96ab17f906fe082873901461d4446c8845119e20bc40e8b69060e0cbc0df81ef275253840e0872f0d6a0be44f79403183507be4dc9403156506fe5b48a03280631ca082c2f72d060ee439c80a30ea2233c40e874f16d24e9c0ec86750209028e0df873900220adc3a888cf11aa20bc45487a3014607bc147842b088210bc2e285c30892129c8df8edb22c212740af92532ab2314a253cad32d1a3622224c3332a762b7a220c011037e0adc05181ef051e10ac69f8c3308823164b7b8af0888346fc9b0442b840a0edc39c875111b22114467882f0d7a24949cf842b15b64c34629442b9a7e170c62c82091b2507be05182b7037e07bc33887390ea223543d188cf103a10ac217844116ce5a345394441860e43fca01852126122962217cab92d1a34d2215cb6d21fe34fca0185210a1907be3a783890e720adc3a888d510ae233c40e81bf040219c434196770e722db414d8b6681470adc0df801103de0a3c05196e918f20f3c65d8cb128323caa1e7d1bf2389028e10283b70e721d4446788a90e9e1af449283cf18f2028c128912f086e083a051d0ef0d7a0edc6738c03014609646b184bf0b863b6c6499421191d0f3e35e89250d0608141db87870b3e0f3c897820f067a104438e970c879f0edc12a8005255107be15b81bf002207bc33887390ea2233c454881d18f20f3c8df8edb093a10ac9298cb088572814590891d17fd10a6370907c83df1ce43a888cf103a07bc63c43cf8b862c64a0189fa83df17140f78b1a868319c463842b78cfe06fa0f7d40313f907a65f9825b153106fe15b834103de1ce40df8751119e20bc65581e915ce36f4975946d189907a639c8751119e20740f441bf856e0d040f78739002214bc30a837f079e42a4145949b1a36233c46a88570f4610a4147851f257206fc62c968d18a506fe54881bf152910a685488cf0e72346c145837f0c2a147c95c8b10879f0adc1bf861503de1ce43a88d1b119e) (q (ReplayFast.packedGroup 6 0x47c39c8753119e045c10a9463105e0d341e3c5c5089108560088107022e1ce408f8753119a233c417813d042a0f1c2069099272e0c1ca4c440d823e045c10583c70b86004409e8107042a17c4283832715962d2c10b8d7c878f004409e811f0416045c10a85f10e721d4c467882f078e0c9cb9843c7955e2cdc10b8d28842b1ce43a988cf105e0ccc10a834186660d3208bc3410772004408b8011020e0d0410583c707460ee43b192a90e9e1e1a1e3c7390ea6233c40e967727a90d060088e0b0e721d4c467881d2cee129c5b2420b8cfe142c1db8011023a041c1e3811f04160d0439c8753119e20bc20685350b8a142229ac7390ea623344678897127607641a18305272d142e0088107023e082c1a083c70e721d4c467882f027a103410ac5c5042a142661c92eb15a9085639c90fb04291036008810704160d041a6c7390ea6233c417973086830f1c199420b820e004439c8753119e20741e39677094e382cb6f411f823e194c1a0411f8682041c008811d076e047c1d194632da5047e00883410e721d4c4678897282654a208bd2070416047c08b8d63086e54f2105c20b0d7e0d0c1a6872728890d36105920706864b04393933686830d0439c8753119e31e440e8b2521fe149c29093cd0ce253c21a0c341164a2a7cac38caa8683041c1a080a90772062c081873918f247148df834d05b62c921a0c74f081a14241a08c8b07721d8c3c392a8868331d498683408a1302a439c8cab27ae1094b2f45078a261d02206c67f081914166459384881b1034083873900220f1c1998753069a2334a94939718f1103633f810700221ce41e38753119e28b4a9443c78b0e43421d1c5870b450c4e18c94ba820f0044083811d076e4fe2188d0b103b24f5c212875303d2233a17ccd2d0abe356a0d3c0dd09f104e69e9947d1add028e9c380a30061041e09c8bbd0e72069c3a988cf103a43fc0818139020e004409e83a32cee0c442f885a90a4e0be2188c74f0d064dba17cc2f9042e330217ccd0b0ace332209cc1390be2041c39c81a70ea6236442288d50f46004409e83110cfe1a0c1898b6d14e624344878b2f25f2515416c90a5157a1b1c1f580dd05f10c4e08383110cfe19c45b6930d16cd0c4609c8011020e17c431b8739034e1d4c467881d027a0c1c87f83a30622042429085c3279a4c2430f86210ce21ce43a988cf103a43fc081857b0086233441283072a9626643cc87f103da5bdc10b8d85253e3142188c3a3002204e439c8753119e207487f81030b52041c2f886710e72069c3a988cf103a59dc46a87a3002204f41898311042e2ac2189c75311aa1e8c1898d30842f1ce43a988cd104a0c1caa588d9108a23543d188cf101243cc97c945505b2429406e86c70d8a0be49ec41398746041c0d38139042e0ccc1e3421796b64c343388b568273041c1d18739034e1d4c467882f103a59dc1998a19027219c410b85c515ae5bdc61d41398e721d4c467881d21fe23543d188cd0c365a34992852102710f1e14596f714d6171453743a38cfe041a09cca8b0e721d4c18388cd104a1432083c011020e04e45de41b9968a2cc42b18b3482731ce43a988cf103a04f420690ff0746040c2d496ff1989041e09c8b6502721ce43a988cf105e2334083837f2e6206560dc8b10827300440ca8739034e1d4c467881d21fe040c2d4813d02720c1c2f888d50f46202428390e32cee0f1c2e18521279a3d3c1d6929f031635f42828aca878f1ce43a988cd104a552c46c884511aa1e8c4ac8aaf1a520f1c97c9455214a2af406e86c71bed141e0088739034e1d4c467881d21fe040c09e8139060e59dc69685c30a424c247a7929f0cea35e20cac5072dbe141c39c8753119e20bc40e9677066606546a54507834e004409e821582721ce43a988cf1152233410a832705160c3cb7b939714d50a2e58285c5161504e639c949b1a36011c3a988cf11523cb430a88cd104a20bc40e830721fe077c9e6828b2a9604e4284850b1bd91416048945505b21a4414643c7878a0d2a0f4c8a90d2906ae2828506834f00440d597030022069c0d581e90e721a0c5148751119e20741e38535069a169c98486711961169e290850321fe2c5a29ad29f23890f1e39c8751119a21fc467881d020643fc58b8b130d9a19c458f41e9ae0631a439c81e90cfe28a43a888d510ae19c440941e98e7216a429a8b14835700440d381ab03d21ce42d48a290ea2233c44b90e324ca32aa0f4c103023a1ce43a988cf103a07a487f85a7163a157c281861506fe0d3446241e98e72207445490ff163a2c5c2af82148357069c0088739078e06ac1db818502be1a5c8c08c6f14520dfc3a88bf303d2233c187963e8d2f164486a41ab8022069c1e385a914521ce41e391810ea2233c40e81aa8b53463c0c2877105c10f1e39c8103023a4b6458a41a7a5ea069c34b83c718da31f439c875118c2233443f86cd0ce2326a1e3c1a70022171497a87390ea2233c2d4882f103a04f41e3970316290f1e9d390ff0086460419981e917e6387c79983c701d604442e086999c521f3a34bc683034d194eb818010834f069c39c92f50ea2233c454889718da31f464c85030c2a498c49d92b9084a07645fb869506fd069e39c92f50022194c0d395268ca754a439c8751119e22a440e82150b8a06aa2d4c103023a) (ReplayFast.packedGroup 6 0xb040fd910d075e10a4064833d8bba531a029c37500a61c8c89483af0e8219f419e47418b3e1a62029d10d06ea014c10783af040a13da0a4c02d0e8e0522029c1b3075e0dd4029833f024204643a0910d03f610e4082c7310d1a5ab4b8340538e8244341ba81fb075e0c64082811d27d61a4420293070a8a014c0c29407280a12c47734105863a1c743948741221a0dd40fd9707087204123a0c24705fe1d023afc80917820a34564474186ea3aec1d781fb221a4facb84834502321d0414f888a8e831c743948105820a118434646cf8112023c26346cd8cca095a278c4f101911b1e3a38e790cd51ae6a6181868d33283c0024697ad6a0cca34ad08b08fe420a29ec65b0a79194e2a6860886f3189435790d286ef0ddc329847508fe42121bbd0811f3e11e483f42178ec218ac9b596ad006107ee1ba8217075e0ddc08e811902424a3403e80b9016e0bf420283510ede133426481fb04c50dde1ba8217075e57641a2833f048a0c74ad4835084c754b43e483e4842f098c34a877f06ee0de42cb90b506f2250cb48910d0efe54b4b8487c91d761ca439187272c1245b44a484c3098219e410b860c8d2b098c2ca878506ee166a131c2630ebe19f6123843884c71a541ba867d0c9210dc13197088d2b19f41ba86bb075e0814897467d8cfa1a4608e944a8cfb202c3468375094e28ca330cbad0b8a2f5a1bbc11d06ed194e7d084711f451886a6493a28c3f198412b45a3879e168a2d7c7c723de3daa25bc4b70191158e2b18f86894f08ac25345a984b646e22d3c7c7098d168e83592e71f35159eae291f48ac7406c23c901e8ac357543524537859209da29ac6a50d4e023c3424439875e0de43bf840486ef0ddc1d7843907fd0bee17d8ff48a1b033c8ae42879ffa3ef414390108a17094cb6b450996a2359469c855d19f1141e331960489ef1aec21b912e894f0ebc18b874906be0f54a4441fbaa56104c0fd843e88930b3c64e443986da0cfa217d28319f910ae3e183fc88531e148f843a3a5620e8c9628f98881b41e48378693206d0f3e1e78f9908ee3e521e7c47b25c90f1e0de95751d090e8e82f84711f250d36063915486830694a5f95e485f711fc7f7429bac4210a210bd18d0845082e41d8752828f2a3c2e18a8a823f225c454926328b616ba08bcd810b8634b2089d673249a4aec9f881c9011a016c209952b270e2d749c641078a6e15f42bb8c6c802300440838be88023044c338811704160044083811f0be204f4a118753119e235446c88090f4621140a34117822619c41058011022e0ee48c0811b022a454408385870536047c089813d042d0a6e3418112842f3d2c054828128461d4c46788a92c9a10dc01881f9054659cc12c825104a60f3c9f785731739045e08b86530225045e08981070022045c08f8bbf0ea6236442288d50f46233c404820b002217c4083813d028f2e345f68a8721e60b64a2a90a525f20fac36386c501ba06444938df6823f19fc0894117815246041dc81870206045408d91511e962efc3a988cf103a2ebc2e1811715ee2ec490e817516e5045e2af85032c9e1e92089c20b020e004408b85870226168c5e141138022082c0898117023a0edc70583270819045e0838be1023e044e089810717c1044e00881070416045c0a381130b860e8c5e641478d7e02a48c08103223610ba08bc20b020e004410b8117119e225c93184250226149421681470b2201ec24d867b08da3eca10bcbbf094d047e008811f0c2a5a8c858420b842e0044b818217020e1d3c14d8b9b041619bc33e96f92e5a4c34b3f82d914f2171453f429b842e041c0088757119e20741a0833305f60d342e2829a869b2bd49078b7085f7041c10b801106820ccc5d085a10eae233c417881d027a0bec2e28afb16ea44cc90e85210ce24c245e842fb94f22e0457a8b712b220784184921d04b60e3c07582fa86832e8409e83b90152098cb0f8341041a07e4a738030868319fcb96875711b2211446a87a32ce64aec169843926661bcc5c884f309ee1b1c27a8b85123624641f783eb056f06446fb429b95f6483c5ba4217820e5c2c0088107042e2f3c30a96a307f1085e0838217056e2f3cb90811305364c6a15bc217020e0ada17dc11107821a6210bc107042e2f3cb908bb307724c6c0ec82fa842f1d5c46788a9112e2f3c30a8c0d07f108560ec931a84172e142b78b80823f0a3c6da41178ea61cdc614941e820f004410a9703042a045c0838b69041618dc08f83070e720b6c081875311b2211433f842b253e21da08fc7390ea6233c40e93a711b2211441794e1023d085610a873904161d4c467882f020e004408e83b7030a057caac821728c6311a10bc20b0e721d4c467882f042a004408e83b7030a057caac8897022e041c193828f277e543462742158416045c0838b69042a0c1c39c82db02064a7c1938d7a842b15ec39c875311b22114467882f15c21ce43a988cd104a0c1cac3850d1525082e0838cb6823f1ce43a988d9108a233c417857b060e0b6c02183bd214658bc1f54117820e1ce40088e0b0ac24602083c011042a5c0c08383410022045c105811f027a0e8c2f8834d26c2170c569821716a50d362f88d3f1682085c55c4341822e047c39c8753119e20bc1e38340842b041c0088215023a0edca31834d081b0e8cb69434d8022))) (q (ReplayFast.packedGroup 6 0x526338807308364c4c00883dd0cf219eca8c94a9029221dc20884611dca4dbc2ca94fd1b321a4c841842d1a710526039841b2626004433c94a90ce219eca8c878707ba1cc42118413082a01bc85d94fd2c2205249b785950d26422c27a8da2829319ec33c8023005a00a43638149046e4faa211c67b0cf218b40118029005e1164a30842323361faa22cc67b0cf2008c016802909621fac1bb82430d8d106e3af887722a25c1c20888a5291601cc008841b07ba1b8422c84610cf252a44344913a2a25c1a434c8690fd5235e102854a90ef023c20c97068ebf01cc1ee887700de1d7c35b86f911ed1d7e43b875f11ae19e437048d78d02229461788d70d1610fa46bc02f005a105c0098536914b1ac4a7b8ee511175c1c43dc631085353f4214475f80e60f7443b806f0e621e1c34a88f700221b84a7c94a90ebe130c43d811d031521ee43b91512e0e061c0168415086a44940a488688ebf1d7c72b811d0e521c9c90484232e0d1d7e8a897070c5a51842cc875e90ef21dc343808f2e0e01cc2598011096235d243bc073011e5c1c2598011096200b437094f910f619e403983dd29521e1c43b88f690f74494260891690ef1c8c3d7824d1d7521a62dc85bf09de5c0241dcc4319420ef45ec4813817202ec37444398c6210e2161c2c30605202e1268ce8900734fc9b18d3a8fe3535c30447eb8b2a4dbc2f2811f21191f66a548573236d14de3588e8b0a6e1a8a3ebc869026d1f3e35884cc8ebf159482d4693a11240f4349908e8d2b1d844cd4691a952588482e45c9a1163e9423c90868a17463430644f18d2a3e92253c319280e53f41a2445588ce4a1c8a080c703a90bee17d8f7a88731ab49a386a2875f530c14f83a086eb10d43cf43458e4e10a4a03407380e60d94039805300f61a4403980530b16521a118c631085103de13b856080e70dd403990b501ed0736265806e81ef01cc1d783752ae61f246804073875e0dd407b833f063a576403981a1026501ce1ba943b00e503de029868901ee01cc1ba8119039a0f341a283510462529a165c5e50b91073602980f70d1610e42b2859906ea129c08c807303fa07cc27887d9039a1b8422a83e70112023c06095e51316091c165897f12d9115603980f7023210e41ba84a700a61a2c2cc84f107aa0f4cb6c84350f3e11b422a928b098d07360fe81f30fb20f4c10181cd03fa07cc3ec83d30f8513c61ba943a887313c4029807303e603dc21c867b0e96081419c873109961d7c285863508ae234c3cfc24d0935142e039843901ee014c0f98203023219ec26583390a151d7e039843900a607cc10180f702320f4c33d84cb03fa1f6419c8731039a19f63558a1a89e3014c03981f3040603dc08c843907a619ec0fe83d50672081426584f08a170ebc39892691436530492d44f18fb21cc42a28549221207349ce86350dc23b9c01494c1223e13c20e6c6b10399132e3b086e1048e097221cc0f70e9601cc19c8375085708dc1af41cd8c6214d40e686e8885312cc74540f780a61a2407b43418aee2922131d3b72e2503de039910d03e650541a08263067203dc02987310d161d943a688d324ee577c262434181ee01cc88681f3282a098c215833904060dd439893c90ec6466c1a8843906821d3493b85b88597414c84d8fd1213a1e7c81f40f781ee04641a2813281ef0b2c039910d03e65054029845708560dd407b909708ae12c433e40f78ec6080c88681f301ee505419c83af06ea1cc425888290b7205f42a1840511a61dbc265434d8d8636ca165c0530d1635d4029842900e608140fe910d03e6505422b8375212e098c0ec834d0a160b2a214c053085216246ba46cf9afe170c695442980a6156403981fd221a07cca0a8263040a0d3455588cf112e10a438c85590597115c165867d886a5182165caab119e22a424e82ca885301cc0f98203221a03dc2158339040a0a7c1d783750e620ff43b384290e550d360398203221a07cc08c868504c610ac0fe837506a20d343ec8df12349172608f907a8ae315c4531450b947e4edc52044b79b8e45dc6de442b848e01ca1a2c16d06890f462f184b71dd10d161e89330838f364469e407380a61a24039411f9b5636542e48d6c80e7014c1ba92390e3a1a2c039910d08561cc41d783450e461c9c18d811f2b1601e4394867b04864c2c24884230aca16641a884ab1be22222039c05306ea48e4a96910d023e01cc24c81c68857094c08f42cb82722f0478993f4823f014c344805306ea48e4a96831b023e095c33d82cb06a1047e1ba811f2a5a28ca08fc3752a5a0bbc1d78053068a48e488687c905e65c24090867b05fa0b4c34586830e4e1ca422b81c70ab2124c21184b3095603242f194c3030e0244260811f15561d7c467411fac424fa4b0886f31172047c8dd42638cf6014a0fdcb4f15690276a11875280a7027402983af06ea142a04ec37500a60274126952c813b014c04e824d27d502768869707004600b4405805303f60ebc946807d017202dc17e840506a21dbc13183e5030e07f4199925702ea0274342856080a7014c1ba952d0cfa091c3b383af085519f60d980532a6a014c0fd874b062e35443988e510d9e19f23e1c6b10ac119f60298d51062e07ec1ba95d9023254b433e81048853500409c405380a60dd44a187852d660dd402996911286) (q (ReplayFast.packedGroup 6 0xdf4002867128461d4c466887f0d061abc1bd873118ce32c4503857f076e31e42e18c972af61e1cb958c89088e4c8a10bc073000a235c10290eb0752189418c822300b232fc08c843700610016039802706fa085c0088dd100e6009c1be821700220baca5483dd07c65884370800508de0cac1cf828103fa403465e82510482095482790291f4e0b7401c856700d50bae039802706fa001410b831d05d609a40fe90eb1eee0ebca0a42eb83fa0c6403989bb05d6173218ec32706ed085e013837d042e0c748ea8343896a4fc218ec2170d660ed40fe831d07c601cca118753119e233446c8897105e21141a184b7094e4e7c5f092bb084a4ad225bccab18f2194c30990e72569129e62695eb24d90d0e6588c53273e2f9210bc02706fa0c740028073042e269c62d8af31ba232f45f782d923aa55a412c90ed1c6e578421d81730d09085e18e83e300e6508c3a988cf119a236444b882f108a085c1a184b7094e151c881926c896f12dc5788c59197653845f644a7905e129c9db861324da14f428f87f70ca60fac16c8a8725722a5a329cc01061e2e3229ecc2115722ebca708c78894f32aca048ae6868732c45748dc72a22502210bc073063a0f8ca1180050ea6233c41783b7022e48bc18d86b123c24edc309926d03b210943e784c5014a129c1a18119282a1a1410b91a504b2497c2e1851f186e4ae45e6431d80e6001418e831907523ddc0028073004e0cec09081190d0a088c18d94148447519c13a822303391406a61915703420e8220dc05900a21f3a1f1c67b00090ebe05484352cbd0e7e0088af318b6374465e8bef28563e021bbc0111b7d0cdeaf880c8863b0edc7bb90eb03e6080c18d80a2833b0e7c1f1839f033a4382002c02706fa0014346422fa28237143514149818e08ba002c02704aa001202ec3b52b81001600281fd2d0a009a002c05d000a0edc013837b06fa01cc128824b04820cdc87583432a320f741bb801129520c74393871d0e520edc904888328a619aca7c81490b365cacb5241499eb205221bbc3b72412106a19bc731066e048408c96190052104ca6996ad2a8d017601396d1000a140403983af004e0dec1be824b048243ac1db8343002252a4a8c83dd24120ddc32f805d280e261c20c859b1f6514060138073075e0df4002837b0232048419b80110e6214f41ee951929521ebc28083768a7b00443b285010a7a33a41938cee8a7b00442ac859b06fe4c6436745018cc63b0c280859b08ca13ac30445018a7a43621d7c3af004e092c1db83432412017425343af804e0cdc081800500e60df41bd8731075e5464280859b19d2197c3e395bc8a030f7431587610e8e1cac280865306ee52a42a391b70fb210b43d246538ec218ac3a3872b0a7b14f432943af876e0eba002c02704aa001220dc3b71ece129a002c02706fa01cc1bd825104960904398841b141e167c00287870e620f74a8c83b711ee1a5400894a9204e41348058fa50fde3f3426184f08d23450422a8439805e10e227bd1b70a8e10b4255d51129524b7c2a392b5284615fc9ef4027876e009a22bd4cd06050dd6891846a868b068c996433f885200c210bd3f72baa088c0eb414994161722082c42d236d009e0a4802726e6052401396fd020a1a1c86886890b350416013868900e6052439880272bea00443ea94a907ba5bf43c086b726fa487cabd806f0f5e5c1c255928d1df9009e3988217004e1d947bb83190f924dd4b839167020a1a2c19f874d24ee234c1a2888f02fa131a1a2c0271eee5c1c18d8104867f009c3e48149020a3ddcb83811d88ae160c1ba4105842e009c18c87c903e6052410291670e620414757868d0efa5adc08b4105804e052439881050efa4bca082c0270f92081410b868c804f0414b8380270d2d041608281490faa047401685192be204ea08ec11d029204143ea802d026d041610b81050dc201cc00883dd0d2104160a48761020a1ac49c04105868a085c082833f0e9a1d8439888d324ee2292082c105067f48bcb83410586360d1475d8203067e04640148761040a04121a2c2170e4e1aacb838023068a13da2ebd1ab0fc513de10b87270d565c1c011814909ee50fc25344f7842e1c9c355970709ee175a363d4cb04ad175e10b87270d565c1c18d868c868b07f4253431b886a099e35884b30989085e1338e57042e459c75d86710fad099e10b93ed063a04dc10bc731042e1d947bb83190f924dd4b83820302325ab210bc31b067e046475d820303e619c40a487d500e619ec12682170052099a10bc3dd0e62085c082801129521eba18dc1490e8e1ca418d94f51db6175cb83841926ee5c3a18dc31b068a01cc0a487d5262600448ea43458e521d1c0a4865f06360d14b9585d726ed0d161a2811d823a5b4a1a2c02300521d1c18e87230e521cc4a618133030e030ca7c80a92ac60d1218dc31b2e0e1a5e00e8267811253920a4c1491eee0c64b8391670666099c989469382ea146425d85be8c5b031c9c844598a2a4f0a133c14908b21a1c18c916706664dd47bb80730e6219e4409862d0742099c0be92552ab518b66f882cf272111660a4831922ce01cc398841b0df21a5a20dc7872ab505264898149083601cc3439313002250da0a4c41b2626052422c807307ba4174230c8030b8a51449fd445980e6108e8db85c51075) (ReplayFast.packedGroup 6 0x1cc40028317038e0dc4345876f0ece099a0e3c731023a1a041be81190e8601cc3ea83b722a25c1c0028317230e0d9c2c481c700460d9411a86870a2a08dc1af85490a8a132c93e85b9074633720e3c6872c02104c0e64119823a0df41db8005062e1d141b2918706ce04642144121887e53da08ec1170e6204743b28f7707520c640028a251a3e55cc0f982030242286c6ff8685038d048608e83a9000a0d8c8838a2506323ddc09093730d6e5c1c199931309661b64264817d013e0c8a090c11d07520014ab9820303e60d8c68f8a2506323ddc08b80730e62473c6ff97070242071e1938eaf0d9d048635892f30d0a4c4c259831b0f0e5874277859b0c1104760398731076e04740028363062e0d948c38d1f2ae61d2c09081f3038e1adc1bb91512dde1a242cf82350d32099a1bbc6b7076e55cc18b836300e6308c3c083b4838f0ddc1db80052ae6076468f8a25022e01cc253943500e6045c1bb83b7000a55cc0ec8a251a3e129c0f98317023a1cc41d281c686ef00141b18377023b0edc08b8073000a28941b18365230e347cab98121023207640f9811d096e1adc27b91512e0e35d48cd84b10b7e05f426444f78d6e461c08c83b72ae60d9418b8363184608dc38b9134896f374465e84b7285637248bb889f101e427c57944b7989636c457284b71b6d071e64a81c70b86361c61a8ad11b1a12de16c8806894f307c2538c7686ef0ddcac444a7956e34ac69e948f1a7110ae21e864a86f718c41994235846a0dec03e4429846e44d21f1d19915b90f7e112822901ed0c4e85086c6840b160c3044117822e28940024117822e081418942098072571a08bc1170cea08221bdce0f06bd08260d68117000a08241bd874b0d6e0c5c03987811d76308c1dad6bb105610aa1bdc00504121d2c08b86b7062e06b43a7873106ca461c1db81191d7645443d0868904ce09343a04267a4fa334a104c1170e9e08242ac90d10d124dba104c1170e9e099c1da859b21a2082400281ad062e3aec0ec8c1516860dea1dac689022d0e96934939d1db5082608b8209035a3ddc39894592e0e1be49894377846e0dda08ec11d06390e7ea6483a086ef080c0f98761062e01cc398874b0cfa0d7c318812f09c252da19fc6db0d490c8eaff83a0863b1a1419f4217842e3e32147c03109761bda131d6490191047605e8134822f001418b81ad00e61cc408b874904560a3c1af81a10ec218ac395832306ca5b6ca5585510cd61b7c27096ca822f00140d6811704ce257c18e83170e62461c08c8ebb03e60ddc1318a3f2de223b4b83811d19bd098e002811704ce0c5c0d68ebb03b2098a1bbc74b0e9e15643b192691202467c9ce8635083a3b6c3cf8a0e863b045c0028317035a1cc43b082091eee1f240f9820304ce257c33e86312e0d08260d682088627001418b81ad1d75099e1b28004845f126412b4117800a0c5c0d6807306ca0edc75d81170e9208ac147835f034252243b084e11ed1045e0028317035a3aec0f981d9230e048408c80730e6208bc7bb96ef04ce0dfc757811684cf1d94342869314362d0c3a888cf11aa1e8c13394852dda0f7cb3e931284cf225c320842504cd08be0028317035a3aec0ec8313041208bc08b4313800a0c5c0d68ebb06260c741bb91191b650dde46788a91b6636f46268ae726fe36e218ec005062e06b475d81f3230e048408c836506ee1c6c38c94f506390dde18b87312cc202f44808134862707641bb831306f71d44a4d88cf112e45dc6e1437783e607648c3812102320c5c39883770e662d0c480966086ef1d4446788970c7a1844355831d88525bba117c22f06271c041fc422f8ea2526c467889722ee360c2e18d2e844713bcb0e42178e4a53d2104c3b722a2222a0fed5590446428a0d6c3630009054e2e28c3880bb30fc2e28c1c804f34546b94005800a19fc03981530412001402e802706fa06b4a544153804e082402e807307ba001435b8153184506b600887610d5a308a02ec073004e0df4104805d002252a4002837b03fa36ac0d682592a2e50aa0fec073004e0df402e801116b106b662d8a6317de06b441690a280bb085c00282f703fa02a402e4217804e0df4002837b042e1a245074217800a1a2410b422384b2057c71b4217800a082433a86ad0d2201cc104802706fa54641ee837b09ee167c12a85c8841301cc1d48319004e0dec2804005804e0df4039821700223744039802706fa085c008820929520014111962118b6373c1cf8bef1b920c3c30d86bd10be09441d24209800a1a0c1178f7700e6085c008802706fa088cb108dc919fe0c4c579820923a90c4e0088dcf28aa22ec8ea887d062632cc6b6422f80e6009c10b801106fa32f2111c6710009085e013837d044637441118073042e009c002868306f633f45308c5919762fb42bf83bd061e1e9a111c073042e0f7400286830ce2235c31286af045e009c1028255048209441be8223295232f418e967315e50c7616c947f07d640547c7904b1086036423c87a30f365152175d273096a5872111c073042e00143388027040a09441bd82232ce6508c3a988d9108a23543d182eb05b251541f586c1236e54747b585c304b212d461b956917990bae3a988cd104a233c4178a97137a2a1c55c95072c620c3c1c88f450b862b1c0af8adf22c22b4a111c073004e)))) (q (q (ReplayFast.packedGroup 6 0x560c101800503f61d5c46a87a3119e202428f862b178e17bc22b819f030e06140488103022a089c43d84650239089e3f8830509d104763a380110d62046c3158e730c9a18dc871800510f60c7421f82271f66202c3638786814700140fd811b0b0e18dc10190e30e8e00442bc875711aa1e8c46788090c56193435880a30ee20eb4306887b178e560c22b84650bde067c08e94fb087d04763a38011000a1ac426284cd0bb6024412a824d04861e1a051c747002218ac3588e730c9a028c33e8747000a18dc008851f0c561ac47398425087e472c43d931309660764264809f2d3a5b340b68f39023a0612051c11b0cfa161c31b90e3000a1d1c00886b1098a133488e84af09661f1c048969d0bb60954126824302b206143c3816d19b2028a3c3c7470a3e004434786a90d824fdc37891b50d56400c80c888520651aae1ee842d08e246dc82a46a98e8e0f7400891a52c7a09648db95070b86561c14682d91631176e0ab83a28af318dc3a7868d0407046c3a3801105c23b8c3b8922f0cfa080c1b8c6b1096a17642ed84c9013e032477887250d0a05cc7b842038cf60dc20fdc1fb2b0e080a1b8c11b05c21d5c46788970ee219f43a38011245e3b8c03d859106360dc42ef85dd024e1a948928579030d1a9634286971be2159a2bcc74700221ac408d8ee305c21dc433e922f0b220c6c03d8757119e225c1b881270d0a088c25f8553093513a616d93c506010dc63588ea90936109431d8611044612bc25f91d10bdd088e11186a28237001408d42f5896600c208dc74709d200441a1811b09d21a94355411b82361d1c27480110e9e0bd41c487610b3e3c743c390ba85eb19ec3a3874f09d2046c1c482f503b21e8217ac46f01520a043549637200e3f247cd803f2359046e2bc811b0e8e1d3c00886a50ea61aac1b884b5120249cc2f18ee710520bd40b99673278210d40ff46ab8ea62e84b3c93e486e3233c40e81b92cee2eca08dc57927fe01ec33d87470a3e1d7c35588cf103a1e9c00884b5105205cc86091c927fe0dc417581d902361a123d3c1b917664ea45564579827a1d1c00887610e9e1e1c2748281015242ec2bc96711c3a221c3d38dea8af33c747158255110e3802201c3ad1ee61c94201411b823615e23d3c15923011e869db931b16ad1e7e33e87330d2d1d7e564958727c91d1e002819487532d741d4463181521afc3c28a470ed6133221ac4b3086a18c4a324119823250f23a0c48d0cd51cce0b8811503091bde1d9818b12920454a6046df8d62282236cc5e324e6093a175c6b105d51b3e07994e88d8f095433d8ce921c51aae3ab87530d4b1ce4b854195832a02a44a486a51e1a0bcc92646a5832a02a435f86a48d53124c95d46a587660bcc9ad8351070253aa0cac19509d313a42e283008d331c5c9b34697a626469413a80308cfb046c4414653a6aa53aa317c257261613122bec74f136a561c288c5110aee15f459a44038ec212d495f934f02ea5c64201460b8d6212d495f86072d9a5872303c4b502de16f229ec0f128e506560ca839f81521afc1d9971f29d64d6a0caca3b03290dfe871857306032d04ac38ab8832b0c040ca8757119e23342278a870e720c1c29e939715710656180837f26022da45a08751119a0654580430186021e1435890b90c5e1d5c467844f0c0e182c1cf91c68c0f1d5c467844f105e20743c286b121ea194c303860a8ca71e1435890b907663d7c0a385890776182a317c7850d6242e487a8301298e182c303839f27a9182e4a182512a01181e0d283e5058e0b3c8d24301a6d21adc88682ff06025404740809f05a117361d983810809162690e944d2a1d15fe0ba8f5d292659b2274c4e916bd159e2b3938689e3416c12a84f08adf1f2c98a8184867f0cfc74f402583e200922b3c2751a9d147e39c851f260114f6ac38aec8a3f561c54343ab8d6e12d487686892c450e9625a95e307561c941d24501863e3cd4887923a89ef2c94ac38a9e867f1ab406182c7067d13a6ac38ade89c3270c89841f387021e1403d859103e5132e4d995932b0e5b9a1e8c02907a10de665f8378884313a421044b78ec21aa2253c0051bb5116624a96c288534814b3443b781ba475a1dac40b22a50ea64c5922a874b5a7c1cfd699269d0df62378c868383498c0e0430f94ca299c5388a6d14d60c3c309855f259d0cde8868cc7066d0dee39c8bae86ef3dfc2254371a2ee5c4203bc07701cd0d9e0928f4a86c7034c7804355844a519a13dc74b073d08b61b5815d025a16520e7c749039e09f413d8221292a031c11685512c890d161e694a486830da41aa82568647283c096936e84cf508c3a988cf160248945be425d85e6097211ac4930c0d080e5668b3c83e70d1430541cd87ba416c8358c2b2bfa111ca8841c7856223220d6c1bd2aea4a3a08cc56f0681045e3c2957a80e7147413b402584d657ca002c1190cf20464012874700e61cc40028363062e08ac1af813123f6045c289862f09c2046418b873100e61d1c1b1822b06be04c48fd94ab2ddd045e08c8005062e1cc401280730e8e0d8c115835f026247eca55811712ca5c1a012c00506ca04640028749062e06b41159135004a37fa08ec1590c3d0466398811d06fa04643ea83b722a25c1c0e3876506321164afd837a838f04741be8119076e4544b8387430d02) (q (ReplayFast.packedGroup 6 0x1764a63437f895e075219fd3fd15bd0c4e35b809f0ad10bde0789134839b52745af41218e461c5485d40a7814e10ecb2f402984a60934b39401d803a00a409041ab87a603220cec6bf03e254ac8d881fe828f0f3499e410580560c841129134804b04140128747002202a417b88df2ce6076431b92bb27e2109425784b30d1219d49a9824b049a48cca1183cf2a5d046e1d6879e820b1d1c00281cd0e9e0044012810507121a2431b811b0f021ac433a8147075a538c38a87111e3a28540ce90a104ea06ac0119389262612cc10886fb2916116412b41ab875a1ac418980a503550c4e35894e3075a1c4490f843f0ace4474316833e828f18dc3a380110e9e009400281cd07121a2443d811d0cea1ac422a923307ba147c376868f0ea2233c9ea882f089e051ca8390311c3e416482a81df0f1611e4820826784a63e420e6c105004a1d1c008863706261e04306873f243e1ac41d694e30e6619f413387150e221a5c04f81cc8627041401290d10ab21d1c00280110a3e1d44467873f0c6e21ec08e93d5089e051c27b850f150d0c3e34292be820b0414002857d0e8e1d3c00281050712009400886b10c6e0c3c2cf90750cea0c4c1d6869107ba48cc82d86ab09550c4e3a3874f000a04141c4830f0b3e3c7401280110c6e1a5437c931306260dc621f9619110508be40e882f0b110416082830f27fd0416082822f061e0094376874700221a3c31b867506e201d4038825304aa09341219075200e411c06f8ed3207202341bf812b0db50dfe3589313111210fca204371804a19d4082874700220c3c11786b10c6e0dfc012874700221ac431b867d062610fc15f802910f64c4c25985150df213247348699013e1c542ab81cda9ae1b6a082c74700220094187822f0cea041412a824d04863c741b886f923de5adc0e64371a6260dc2082c0250cea1d1c008830f045e1ac431b810506ff0eb434883dd2466108c2e44105804a1d1c008830f045e04f400286370cfa0c4c21f802f2626041410886f90bca39a47b68ea51ec63a0c9388e0086e311a44444313800a0dc2117c74700220c3c0028637045e01d4038815906fe0eb443d843f06250dfe0128747002218dc0c5818524120dc425f843f08724c4c0b686da845f1d1c00880050d6218dc1bf83ad10f60dc421f80a5045d0dfe33e80250cea1d1c00880050c6e0dc421f802f262608c410886fb2142055c12b43718e8e0044189d0ed0ebd0c3e3448024845f132425a875e80e702949ac402580e6009408ac005257602a41dc91810d9e061a012c747002248bc03983b90cfa460408a8024823726bcac384e080e708bc002811b0c6e01cc2658747002244b467a830084d7033c72d422f80e6001431b837f023601cc2ac860f0ee219f43a3801106364544304837100f608bc34286b10cf6088c25786a504d6126c25f8a2b030d09ae3a380110d62046c03985590c1256fc111422f822a1cccb6941fb84d60a8a039c0730e8e004491781fb01520ee435c41fb80e602a41dc8747002219f48c0818701e6009634283b90d624aec012801281475b34ae940738e8e004408d80a30e9e00141c480730c6e438c0fd822f075a1824133928d23e64cd474742678d62132426696b9031508be31b887b07ba416c8db92df085a418c21f9619009e42fa0fdc747000a18dc03990e30e9e004408d80a3045e166c896838903f60eb431586b11ce600140d5809f014a4a34b4e82672c0e10fc0c2931302da5b32133c62b000a1ac426283a309661f6c8d386cd04ea4d520fdc747000a01cc3a780110236028c117859b0a3e1d544678809225a07ec3158747002221ec08d874f0b3644b4358863704ce13340d59607087e1dc40c1801f14561832133c747002221ec3a7863721c60e243588091014a4a34b4e843f07461f6c354422f8c6e1a320d5d6bf099901ce33d86370e8e0044358800500e612d4876843b0356028c264809f084a1d3c1c48757119e225c31d86112bc25a74850862e835708440e48de480e719ec3a380050e9e028c1c4807302360044917831b0c1e18243b895570bba177c0d5822f0836220a117d4110d4a05c48ab41ab8e8e1d5c46c8845119e20bc44b83dd20b646dca8395110b86561c8bb8b191602538458440738236160c3a380110d621d843a781ab0e9a08bc3b88775075a183411184af0bde030c2b080732ac508be3a7811b0b061d340d58747002248bc18d80a3000a1ac43b0863704ce1db418780a5045e159ca08862d0e5642b4352430f899a062c21d953e845f1d3400283890d621d84052969d061e46943e182cd045e084428e84a6861f51dc00283890ca6126418942678236582c30642278d6213243518e8b013e4d220d5c747002248bc18d86b10c221c9c31981ab075a1d5c46788970c76109426684c5014a1a84018817121c106ae308811b0b0600143ab83f9119e225c31d88d9108a06ac101c52b060106ae41787471b6a099c96d8b11061e53840d592b881471d1c00886370406028c082811d896a1ac4b4d41058d2621ea051c0a3000a18dc10190e30e8e004408d857903f6147c31586b11ce6183c30487712b0619f408e85df044e4c4c8d2843f099a4474b4e80c9235216ac139810509e1089e3588e730d825b348da809f00ea573a08ec11b0146183c3b8867d0af21d1c00886b10c12) (ReplayFast.packedGroup 6 0x3fc47dd84eb0112093a1d5c3810f3608f47f5437f9cca260a138c0d501b23fd2131c08f09ce08160d1824e83ab2fac0ca8bde836f16842f24131828e0cca097c3cf0d0632fc00281470ec204c414d85170bb60da465f80050ec204c414d867f0ce21d2c34086250e5e05b40a38021064253bc11284f104e214fc507902107f204bc28a41318d021abc3128cbf02da0da40a383e7025a19fc33883df026204a40fa832129de09c40ea86af064253bc138802b0c4a16bc09e81b70bca4494102937b26de165483a8ff720e23f9483d85fb0b5a35da102c6af06fd06de13881b70b5507561278262836f168413893f70dd2088c267936f0b2a41ac83a8ff720e241ec06e85fb081e064c25185d7036d04c633f86710d5e18940a380f707a65334a98412f82620bf484a8147025e44941d98005024606120b6c369000a1d84b1383d502da443414d87d509be0bfc17e824f0bba07541d582050d190eaeb13876109be0fc42f341d58e9618ac115846282db589c1e98369028e5c7c0b6808f07560bfc20286b103a91016060808f011a3b1a1d5c0c1011e02342028e9903a905b6b8f962707aa0f4c3c28369028e16c40b6840503aa183c306858709de17bc74080750c3e19fc21c83aa8c3f39f437491ed0c3d05b6b1383d5049e16c4b8f83d30f0a051c358816d03a916c6b1383d50f0a183c306858709ce16c20b6c4ef0c19051e1b483cd06a24e8c0b68369063e3de412786b9025a051a35cc31f1ef24e8455d8005230609d41e6825f0ec20a6c24d93870dbe0c6c21b868c8d53144451f95871369051e11e814684f74c7c3544147879a0e9c18f827b028d1aae0d291a88d531aec7a59445270d14ce39785328d4b0c24352944d12991a9612d91eb24391a862279532841b1d4c39a8cf683f308340fc80308ae304642b8469795f6171457a469180c6021c26c91c08cc70aac976465b81e2234c41e4653ab1253a2162c2c5031504de2a481368c674c6ca4646318e8e00422a6c54d21b508460e4800504210e7e318839e844f0eb425a8f73269e5c64392822684cb078c13246218766179e3c28f528b970eec51a445b8e72076422d459d88f241522cccd9b29e5165e26888988b1311c472c421b9fea03640de80391cde39c47d68ffb05721624326865b0cc6086c8bd87ab2b2a49d4241813d1fee1524ad280c51e09162620884891fea52b47fc85891fee182424185f719d516260ec8065091a46348a08ff91fe616242cb85490be5165e0438ff509aa00e40328fef05f6572ca8495ab0f56172c4238e608b13084c12b82b91ff613b437d90c28acb00ec034950501aa3fb2270c46b08d202ecad944b980be018c7ca43f9868e4a34129824d1f92411c459900685d3285c52c8447146d0b2e94682c59d0e553214dc1050d06041434082cb06d20b14082868107ce1674668829b251a094c12688c68537041414d868119a20da42ce8f9b07ce162427084b885370da416281050e5e0ba4340829b0597166c2ba429b8d020da42ce8cd10ce219fc165829b0c4a0fe2162c243058914ce1d98792858b0414341822b04520414340836907ce166c5058f9b0aca19fc11e8237208e401c06b86bb0aea59cc5a193c902860b1481c94390bce0aa4abf85330dc2414448e880320f915963408a0b0b3608ac114822506d215d433f93c90536050c31286af01ee0f3e1798c48820b0da431081052c4e0f542b283f1079e165a2b2c4df020912e64af8fd6820b12e41298369020a1a2c2cc85651e3a12e431982e906a21a2c2b283690b320f549e4807907a603241f3824d0922231c4448e470f3918ce12184b9820a1a2c2378369097216261d9853da99214f225cc5650b323e6c1f38fd7006e3fdc85f84b923b51386a648fe511463fda174c71b09c102ce27780b2820b0da4174810489bf0da4b4843c98056007c1084345a036137c8114105868a167466883b3020a0f541e444b9831e53247f243c987661622082c369254e0da411590210e9204149d0864d07ce0d1c82d83512ae2532417994cb0ff23f941e49038868b0da41748344856312e42dc41c380c2070c15891e48b1353242c4452d877258921d8c3b12a6e0d4415083d30a590cf619e824e85d315d4174859a8c5f1d8435790b685d35a9c17445e78c4a15822efc6c10b9211822edc87b00625a4c21e854a8b93189495f45ab897207522cbd1430b135a540c24583886e10f466142f78e920bda2bec42524b915e66a68d3881430284073452d8142032228fd4511485147629f8e488a2b1ac43e183df23da095a274c68b068b165c882425f863e0f341d3825e85430a8415281c9068910163b787770809106e190841a88c75b3423142e98f0a1f5433c969112860ffc11e8253049e531c27382e909d21cb4b1490f91c910f3e3c283ce88770ecc002911f013e05cc0c594eb2a9a095a1e7d69107fe0f3c12740a58876029492e450f90f60ecc052837124b90ffe1d983d507fd13c63b08321044a072c901964089d31d1439684e18e4a1ca4b6d44578a06115c95a44b389663b92265c1e3115d12be05493f10c1216d40c3445788ae2272255c87b0239126e1d9867c88b32a9c0f18b2e88af2194296445588260dc2161c8130585108e2df85e6883707c4b2543f99ebe4afcaf08f711a32067c9a443dd8d623d7c25a8222879f))) (q (ReplayFast.packedGroup 6 0x1d3c141904904b61b64603859520f907e6397876304fa53f48a494cf0c525354a98829a82274f242ef86bb004e0a040f8805d02265cb40fd81f9004e2f4c12d91b917c907ee08983b3004e184431286a517a507e625a942305d6578411185bd176609640af90fc837301743a38c14832b4f24013828103e21b042308173014a0c3a0b7c05d032a305202ec005039a0174a1b93c90ec61cbc1d9877f0f25017602e8c14827351d46cb405d80ba04e2052c0a50a1d04e69e483b30ec64594a1b405d804e078c9e4828100ba07c43588c412c7615e202ed6a700ba009c0f181391042214449d864102de19e4697416f8b8a10b46ce867719c904e6013828106660cac907961327e5017601386b705020ccc9fd8383004e078c8bb889523a604e402e830904b6369c1c782d30b9504e63b783832c5a009c0f19177112e22e444f8823112a212c19593c907661b0c9bf92530de612741698a350b9a2ca49d4811309d20f4c774411396e217145ba4027800a044c0b78d75004e0cfc1e7813901521afc9f296a9263505be0fc81b9004e0cfc860816f0eda0da405486bf07660ffc12e81fb05d9097615083fc82df0cfc0b781fb895a4fc20b7c027067e1afc05481b90ec607ec0fc816e83f70dac1b083f70a5905be86086bf07663b441d8816f05d907e61a1833e8373009c19f83cf022630543a3943682a7054c60b4189863a0724a3d4113867e009cb53938f0cf21a1c79186e104b9041e0c482592715009e089943703f2044c19f837f015200940028027020e5af498d81fb1665041eb5e931b0371009e1bf80250152009c08381d9263607ec0dcc511025a06e20fdc757215e0eaa083c37f0b8a009401381fb020e1d5c467889725764fc421284b524c631ca083c107025a4bd20fdd67305a6171415e828f167a07ec6b4812d148907ee1ad92fd2dc20172013c50527ca009c98d967505c907e6089833f06fe0bf40128b590cc207ec0fc42fd822650dc19f839d07720bf49e4439d9886044c1ce833e875719042be8632873b0e741ad800516bd0e762b8812d1a450dfe07f8c1486b7340c91342e5851e0af630085fd24510a3e99985ff05c9080690e881b23a60c241dc82a304b20e4c0af8ed083f74d946ba41f9988207e40028b3e83f30ef417d411382260cfa0b9c1730a363dc20f8c4030665044e9e490c10cf20d0c1dc87630e5a03fc35f80a903f252849f884ad03f63014926967326ca3d5c0f881ff022618d40b985ed03121d0c90641fb877205bc76841f981fe0ee495d845527e104862ae92ae81ff1af439783b9015203fc85d90bd02421a6438f876b0402099a07fc28f06fe1d9c8c083b91da203cc0fd808b01521cbc15e81f9086e587c7729277073a4de407f42bda3020ee476880f301160af498f8f4b06b50af6b3982bd07723b448c080f306fe1d9c0fd80a90d7a1cbc0ba95af0b6e13221bfc3b91da2022c100967306fe05bc9f884ad18090dfe14783b91da2022c8c080f30e324cdc100835babda10dc0188269228507ee1ad8625266e32fc0fc81fb00610d6e21b84b2866f1d949bc912685ff1a141ee427584d209d419342fd82ea3b4217dd1810206487440d881d23a620fcb588e1e851f0804151417982f20a3a177c72f0c5d0b363b18f5284e30f341b482f306a1099e397864b0ed21caa131ce732d99086e37082cd21421582102c40b235e528c04a413182b253a2080c735289e4eaa055c38101560404123823d04a60bec96a8fe91ef6086c7f5410184a60bf413383d5040a02ac1c082ff05de0bf4237813114be099c13883cd0746168c04b83f504c60ecc34a8fab0986061c37b808b02020cdc77485950cf21182138c0ab0702168c13381a506fd099e1c080ab027a0f9c13384cf09d613bc138805f01aa0d6c0c881af0daa1f840018863057604c21adc27104ce13ac1c080ab0b3a4162138c3811f22099c27583e70702098c277835b01ba04f40c8914d0fc212e47ce8f9704e213721adc3811f3109c615c82bb047a3e22133c2ef05fa0e044a181a3243504c683c8f9d08f241b2055c0ab02620e041298f7a815704c41c080ab04a63e54102d10d040908ee72382d0815709c40988381027a0bbc17f83e707560d6caae80ab10b2216c3f3914f047645340c8826686b7094c7ce8651047a3e1a055c1a505fe0bbc1c082710756103c098813d07ce557442c885b0fce453c055835b0476180c129837f1f3508ee7cc90790476091480f929120090d6e09e834706b645347cc90790476229c80f435b868e02b410f825306b63e1a1d5d17d0c9a557442a91ab07550f56740808905a10eae26c840f0dce1a3c252420589d608121bfc54506fd09c60988263070220da098c263070204f417e82ef07ce068c13892790f621f9c1d581af015606440c781311fc241bc82b808b0c063a7c740907109d641cc2a290670f360dfc1ad901c826304f41c081a304e249e43d887e707ce0eac05585f1035e063c0c887ad22761eac423917b22d20bcc09895250a5e17942d092b6826317c41c083d506fe0d1c09885ed09d641547ef8f1106b60d740808da92036117481a43d58a8a154c83480651d46180c7e794b11fcd0eae09e8381034609c493c87ad22763a8c1d583d509de093c0448fba87ab0e047fd43ab827a0e040d1827124f21eb489d8ea30756) (q (ReplayFast.packedGroup 6 0x21ac8ec888d286202942e941b980f2404c7f580e51f0e407c26a817301961b2cae68173016e46f48ec845128620296297813d027e02920cacfeb0102407c26a81730196028e34e849e80f30204031901f02e60abc37783b71fd5016e006901b00c6408c0b9901f01c6404c7f5805b203a021c03c9025055e1bbc1db407981c23e1c80f902302e6028c03c9018814713546eb4079a03a021c7f5819301c6404c0708f8700c6407c0b980a320220aa42ea8079076d028e02a901d01c23e1c80f80a3032a0a5c3248210832b3e1c1048ffc8147407c26a817301961eac3da916910724a8c27f80798c9a1bb4409405b80b61ed441c8173203e13540ca405b81c23e1c80f84bf00f10036811800d203e13540b980b7036621bc43691d92276016c80980e301ca3ef47f58f8725e200d4a188fd32b6e04f481085492d29016e0b9901f1d623acc15782a9204a40440dc8fbd05263ff40e4916f2032016ca0b8f87039a028c7f541cd817602d4208848b0062119c86e8667241906e60708f87204a407c7d68079ab964062006d01f204613540068fbd01c206cc7c3805f1fd6407c26a8173019621ac03c8197027a05147ed90210a9253220d9c173203e065606584f880f3017c437886b23b21a740018068801b3fac040901f204613540b980b9032a14bc0d988470d3a017c000800d1f0e03948098079203a0d8c252828105120a143478ffd1e62404203cc05f1f0e01e43e341b382e6407c065849e832b408c0c98081203e13540b980cb218a05cc02f8f8700f225444a985490c1105ce80f80bb1d623acc2378173204211f423b90192036104423281b3032a154486d41b3a03e05cc0d5d02108ee406c23e901908de38b20cad01f02e6408423e901909063e1c02784772036104405a8cc328223fac30180e50c1206ac1a8883b202d05ce0b9846f032a1524ae4419582e602ec81281952b6a40620d5c0b7017202d4a088cc307c906560ca9023203e135c065847f1f0e039407090131f7a3fac377816f0bf617820cad01f02e611bc05d80b72686150480c846508fe00b49498f8682e711bc80f80cb0ac6406c07280e100c6134c23890131f7a3fac80c808102de1edc89d8139204a0abc920869d031e408c0a9cfdb02aa1baa09cc0e52026018c80f84d31fd603847de808102de1edc52b90170f8220e442380cb0272408c0a9901d081e4adc25285a10d1e4c9cab285f10dda433a0a9c0e520263fac0708fbd0102295c80b8eb11d66104c0c4901102e6054a09cc0e5202603847de901f1fd605bc3e0883909a6032c2fd819309fa1bb409c41898d3e0e5caa98659250905ce01f91e30102407c05d82a9232a12f434e868f1fb6408c2da90ca82df0a4c0a9c24d1ff904e680f84d300c6054c80e804f01c23ef40408feb01ca404c065824d1ffa00fc14481390f6e024a09cc0cb1d623acc52b8863202e0aa4808869f1dee0e5c32e813882a703847de80e52026407c2698063019602ec207824d1ffa00fc14982890f6e228442382a9094a4044347930e827319c47284129890211ec80c81259f5a406a089c1512d290416925800529d103f609e813f0a8a525c7e940b381960252052d6951fa5028e9788fd280e73fac7c3813f102e3f4a02ec2d9077a1ea40fe402180e6583c9e490c100ba1ac425a80210146027c26440a3ac8e1b7431586b104c6068c3054021a792008402e4027896a1ac41ee82230e2616f4b1986948043009c14081f1000a0084b749615039a5bac16c8309065a305431285df0d020baca1b8b43236901760138281279207c401096e927f6585402e88b72dd5017633c80050ce20172039c6870cfe001402ec027286e3054ac381cc8043029401081130e9201741a393c921821934013828103e21d3c3b1800506d208ac0398d23020a04f424d8129024a19ec73c85951e3a40847fb8139017612b405180b301fa16f40e7824d048e52c4a6c41398bda093c83d90470bea064c15580db0362457c10f407382264f2486085e324e61b6409c876d00e504e61b483b32c5a06ac1fe40738042044c33d93c921821b6493985130bc608ac1b48005014a1d2402e802705021d3c3b1812d0d52167c21d902101920fe41e98257146a01cc253411380ba1d1c0108671182902963388021a79200843c183b30d6e55ec02e87630366354c01382810e9e52bc34486a90b3e3c741b4816e80434f248608027050207c402e8021032a001405281130516561c0a9411380ba009c0898b572b0e3052089c0270e6a1d4c46788a92002009c09c93b916d103f62dc872506d200143b185b91dce1c6c394829b230a126ca76919a814b00840dc8369000a4f248608027050207c402e874f0ec61ac40b980a50d0a0bac1ee83df03120a6c346871327ce01ec7d583408043017401087392792177c0138005039a03f43a9857b11aa1e8c341811305061bccb0741138e721d4c46a87a32c1e4fec8dc86f11b3e13d467b40fd80424f241a386bb096a189417583dd0446181c07e40218042044c002869682274f24013828103e20174097800516b62d5c14585a916d100869e485df00ba1d3c1958113025e1b841b480210d0609340ec8323272641f4081822d0b3d00869e48027050207c409783690dc2177c860868320124fec0fd903b04fa00840fc41fba792009c14081f100ba) (ReplayFast.packedGroup 6 0x13680d90111d7e567c00b91bd0ac6112a006c05101e24c42004c38d0106138c41a400380a203c409e931100e50006004800320463fac80f85fb09aa05cc065808109f221b4435887122761f9c0da8095000200fc01a869d1ffa3e1c122901305aa0262001c00d2032407c0018f8701463a74004c09f1f79000e0069019000600247f580b30e4e1c740b9901f019602dc7588eb301ca03848098fbd22de1ef43e087e710724b2c812823b202e0fa403b81ae801b000c0048feb016605cc80f80cb014a3e1c07280e120263ef4040804d20424d0c24a901b00c6134c02d8fd3030600f400680930f6e03f44319017055e0b44812404d814602947c3800300123fac059901f1c221fa441c80b9009a1044736901a8173407c0518feb000600240598e110fc644ec05281391f0d02ce0c8836d202d01360708fbd00061c7439480b51d623acc01f803d1ffa3f4c07a804c814b0194051805f1fd600240018173203e032c05b836d01f6566409d9017064202cc7e9815d006e4d0c034901b0f56134c05280e32bae404c80e808714ad02ce001800901f60db480b95991fd6054481081911c1a407a051c00900061c9c38e80b71d623acc03bc13d2b49003600187270e3a1ca405c8eb105020a14006400980ee00242a9901a8013002480c80e11f7a010480f852f2a3e215489d813880ef14bc0049019203e3e1c2a9901b007606fa004d01f0012135c2698125204900362149010801301dc00480a31f0e00340a28fea814715640708fbd009e14bc001871d0e5205cc80f80b506ae03ec2a98f59203605347e9803d2b424074209941111790036004852f0006407c7c38feb06ae154c80d92890fce38440c78fdb073222f2004cfeb202e00347c380e5009e0d4400480778a8a408202dc00501ea04c2004c00d1f0e039480983e9055a06440048fbd010214bc0018173203e02dc05a860300b604f40a08fd30aa6205c80d8cc300c6101c1bb405b8102143449e807711cd00360c880091f7a05cc80f80350a8a408430195b70f621f9c7b24009a03e03840718f8720263fac1f481910a8a1b4c8104003a03e02cc7de80a32032000c26881888007016c81080091f0e3fac80f860302e6032c0018e352b6d000e00180a3203200247c3800d016a3ac4759803700723f4c7fe85550a9e196a001c05b204200247c380b31f7a3fac0a2901f0c06038c809805f02e6032c0d9901b09a6072481282af0dde46849a2886b000600dc4318fd3031e05f47ed41c980b640840048f871fd605140b9927b203e06cc80d84d301663ef4051901900aa016c81080091f0e3fac0a2860301c6404c00680cb1d623acc3d887b50fce20e494c86ed039255ac80b41c9817602dc05a8bc72bca37c4ab2860f0cb21dc43c28c310b6659b20d9c0a3203202ec208848908c9028e02d902100123e1c0598fbd1fd6051480f860301c6404c0068173014615943da88392342165c812901d0832154c32f8ea8816702cc7f5416f89a24072059c0091f0e00d402d902102e656dc3d6913b016500260708fbd203e05bc80c800920360394809800d02e645bc3e088392596409424881958aa657220b7c0092036003405d8eb11d661044245854d08c9002680f84d31fd603847de805b204205cc05b8e6d10de21b48de913b25e23f4c09c8009089614bc0a69694827303840598fbc80b7003402d901b032a3ef40d981392032407c072901302e6072481292cb10da44ec0b741c980c6407c26981cd202e05cc06581c9264e2f1c2f8852f09f2431ca8f41cd9fd60394809808114ae1edc0b741c9a03e134c03181730b4207247ed85b5203a491c29781cc839301047f580e5202612f4156823b202d04e60d9849501ca404c0ca8fbd203e016c80d817303923ff414987c110724b2c09c9024839306cc0ca8fbd00b6406c0068eb11d6607240e6cfeb203e134c0b980cb1a3217c427c886d22764bc47e98159292d072624a804f0a8614ec39586471ca106ce0ca8fbd1f0e05cc06581b3282d06e6297951e836700d445a40a59f7a3e1c80f84d302e6032c052886f09f2180480f4195801a05cc0708f871fd601e493d901f00b6406c269817301961eac3da883909f645a4006805b01c201e405190191fd6038c8098f87203e406c269806302e61bb43779025092603f480b8e4f0c9a4a8c0c4c4bf203903f61dd83e914ae0d4449f40a39fd6038c80980e11f0e407c80d84d300c605cc06580bb017200ec77680690c9a1eac3da91d9108e20e405186ed0dde409472786e5202e1a3c0c8959f2b4e404434f901c8147407c8b4951f0a5e3fac071901309a6018c0b980cb1d623accaa184ff203a17c48498fdb0106063c52b8c912ca2405c8128189202101e67f580fd1f0d016e00680bb1d623acc2a0848d0a0e4622006c00d2046407c2fd8fea801b408c006901b00b63ef47f5808100c6407c26a81730196028c03c901f09aa06547c380e520260ab41549017202206cc43691ab227606e480e840f235e128c7ed85a10736450a0dcc0cb01721a7c1498ffd1e620a0404c4195a03e13540b980cb2b9a029601a806502e6407c05b80b51d623acc8de91d9286256dc09e813f00e640847e980f12d2a14bc3a5853f2a3e5a2480c8407107a194a03cd02500f2404c0728f871fd6018c0b9901f016e06540dc889310de))))) (q (q (q (ReplayFast.packedGroup 6 0x3f4c80f80d3007a000c7114077802e407c0048fd3007a000c05c9021012a01e403e80771f0d01f600b8095009e01f42458093228101f680f8017012a125c03e407988ee01e480d40958172408400b901f01a600247e9803d0006407404a87bb0f821f4c41c811101963e1c06684770ada406c86782531f5a404c067c6ef2049033600b800300123f4c01e901f204240740658f87009e034c04a87c11072134404884f90ab6568480d84110916386a065c48300ed02e680f80d300123f4c01e80030172388c7c340b9802e000405b4017a03e00247e9803d0006406474e916f1f0e1eec8de87d3002e11f481080cb0a56044200bd01f203245bc3dd87d3237a000c74e8f8700123f4c01e80910172408400b85230196043c066901b091e15242d340cda2de1eec42691bd0f6e020403184092a3e0d6421987890e76077c1859172819700247e980eb1fb6055472694c90372406a00bd16f0f761f4c069803d101a005c08840b9a2de1eec3e980d30a5237ec00b880c80fb12fc7de901b00123f4c000804f00fa05548108feb25e248b473640b782aa4c2a03cc46f0f8e45042098079009e4b42052c0db0cd1026629794c9008314c4011c155204100360068411091217cc23284eb00464c5c3b7860c8047104402a92d0801b17c480f800320320104006818d00463e1ca8280d90f621f9c0d88fea80470314000848f08ca008c0aa807c801b407c7f5804100123f4c80c85f10006026481184d5032600347c3848f252a028e7de809f82aa4a3204cc041203217c480f800309d602647c3806500a2407204cc48f02aa3972032d50522b2165a028c48d2b1d010680c901f204211f40048fd30a52011430484eb0346183c3b881850bde16842da88672039007e01d95b6802b000c237848b1f0e0364032400d8be2000cadd95048013000c0069019203e01047de8feb02fa3f6c0c780210be203740d887e523b254147c387e910721f8c8ba87e103023ac4759937d001240843048fb308fa39b427c901b09ae409472393f7202e404400a838d0d1e05a42d090e88013000c0069019203e01047de8feb02fa3f6c0c780210be203740d887e523b254147c387e91072000475580091e86406a006c0411f7a3fac0be8fdb031e00842f88003203e03740d887e523b200340258f870ac649ea006c0411f7a01440108001082200347c3801f09161824a5680938ce20afa026c4bf02de13e2006c0411f7a3fac0be8fdb031e00842f88003203e03740d887e71c5e0032020c0210122010480c804b1f0e3fac04c8fdb011603cc80f804d08de024c2b184830ede10448109619041e53a42c3931681333fac0258f87006a033401085f10006395484840938c1e18349a1856280f3407c7c384830ac6152481040418082033c7f5404180f2408402080210be2000c0788151249e408c9828fea80f301e40258f8680f30104001848100ef50c406688b480e70a9c0644065897e5ccc80e404d81ba000c01a8e96809703c4025814d0099016e7c3800312e1007e0ac930a801b1ec406a800324ea3ff2004c00108e211fc80d8eab1f0d000e7f580031f0e04f400680f9203e0024000930b203253242978e4d09320934129901b251a3ff48098fbd05123b5a004d021028200247e9400d80063e1c09e8001001a3f4c0a0801f2041015e000801f80ae007c24c807c80af126492790231fa600049859019008a3f6c7588eb323ce4a347fe8fbd019e081480e82532026230c14990170f6e068409981352526147480d83450842018c0cb82af204900360018f87027a03c4004c0052a99000e09e8065027e05147e9902101e201e481180030012152409b813529920bdc0628fdb1bc211b480c901d0b5a3ee480f4009827e3f4c09e8009000a03c4a749471122e1332004c065028a408403c83450006408c09f8fd301aa04f40be8fbd299214fc29794c3203603c4032803500124074006807325550036297874b0116406c7588eb31d76072c02b8627233e129c80c924b050222c47354009a99214fca61874b011603c47588eb324ee20f475d94c90a5e03c4a748073203239ac42a913b22de407a001c065028a408403c9023032604fc7e980f101aa017c09e80011d623acc394871d0e4e000c7de8081006a016c1a38357063e0c8418b901729d24064039807720360d1400680091fb6022c8a194c91dce0f442978093107a407c1438ed6801300d4811819301aa0814004901c801b030c15395a5238214bc8de8e6a8013023c0af9017006a408c02f800d0126404415980088127020413b93030502409404982bb248501de0788eb11d66152409a94c9017a3f6c102901d083211b43e3883d0e823ff4981889b202101ce07894e9203200d4032846f249615243e394c9203a08147ed405b80063ef40328145204201e409f8fd301e2035409e8073053e530caa38137017a030c297901b068a0414006404d800a048a006cfdb202e408c006901900b2048c19c8319280e3ff420384131136112c80e901110aa16b4ad891ab0d1e12a2006c4090f2e112a001c065028a408403c9023032604fc7e980f101aa017c09e80030342066c7ed800d2a8e04dc1a2901b0a5e020c80b80c300a202240008eb11d66060402681d30062101c2b1844b237a470415682bb2026409414a86fd04f25a9c4a184350b3d) (q (ReplayFast.packedGroup 6 0x406c004856308ee008c9464009801e407420791d9237a407c06e80091fa6000cb44800d28f23e1a020c00b203e17ec06e819300064bea000c2a7002e3ef401e901900023ac475982bb056a405c808829509863eac181401f803e13f201ec015002e3ef4005901f0bf6003c80e84db0326000c0328f87251a00f423e8022807b037427c801f9c0e21c200ac00b203e17ec06e800f203a136c0048fd3000611bc00f901b002a4064022840b00ca13e47c3886f091e2134a909020802b007c80d80171f7a002c80f85fb0029007e23780171f7a002c80f85fb01ba003c80e840f0082406401e90210a625a248de801e8083003c80e840f0016407c2fd80dd09b6000c03284f91f0e21bc00691bd2d1100f623780171f7a002c80f85fb01ba125402d801f90de0132006c00b001214c404c804100ae4082005c00f203a002c268901e8017007c812800d2042002c0948f8700fa11bc01e90170322408c007901d010e00040289019034638b49a4901b20220acc0319221103209341298ffd2656404a028c01f204a0034810800b08de408c23981952035002e00f9025007a405c0c8800d2042408c007901d010e00247e9800100163e1c01b80d500a20acc0d19348801700f480b807d001601cc156807680170034810902300123f4c0058063203601a480c8529012501ce01e9017001a40840c8800f203a021c43187e10006384480f401f803e01ca028c05f00a1007e0069023003e06ac80f401f807a405c15d8191001a4084007901d010e00247e9801f1f0e017c01b80d500a344dcadb401f803e406401e901705760034810902300d2406c031901f001e407404380dd0c060144ab64069891638b200fc03d202e0aec0c8800d2042003c80e808700123f4c294801f1f0e01a400580632036022c049c00f203a102c0048fd3008a000c218884f02f60442034c00f203a021c0069021007a405c0c882bb003e3e1c03484732036022e2379017001a4084811825320260d442a98e4307d219e41be4069801e4074043800d204200f480b81910576007c7c3806900fb036c03b4069801e407404381910576102c0048fd30a5201148e0884d0861007e02f848101aa44dc00f403d801a4084007901d00123f4c001901f002e03743018fbd007a3e1c01b8065090656dc80c87b500a320e4026403d802e3ef40069021203e180c06e902300123f4c0d58051203601a480c803d2a4501a624b8253001a005c7de9023203e037481086030356014480d800101123a04812800f203a404c377932919fa46f434395250a5e43449b74051800202247409025034a003c80e84eb00fa03248d482a70582404480991a10dde21cc1da880120321b44208848b1cbd0036811800d00a201a400b80a30ac501f600780011c8e06948d4924880f3224452b881080d3408c03c80171f7a0154044901f00a2151466d800d2036003c80e84d9081e000c0048fd300fa3e1c01b80d500d21eac8b4844d0e761ed441c80630ab2021c0008eb11d66068c045818f016606447ed901701f2463c740835d204a234c327803103761e2407680ef0e165452045c089001e407426c840f22d2113403180870002218c15380c909de409436584fa80fb000405b8079801e4074006901b09b2103c2a29019011601e443687ad00fa113403180870006407c2b280dd2a863e1c0499241031e054a049c6ed0c9a0a9c36591452049022e80c8051001e4074006901b09b200247e980030be2407c06e806509f23e1c436913b25e2028a03ec545001e4074006901b081e136442a91bd10de01e42f881a7203d01e68d5800f203a06dc2514051892601e42a2805080f3124c80c800f203a000c2f8901f00ca12647c34051a032003c80e8003203e12647c395050f56211c0db8e60801b12342a0800d231a19e42a08594801f01cc7f5800f2046064c80f807d001f01e480d8051001d01f67f580dd0006408c03e808a80f300247f580ad1fb6063c0418093012a407c03c808f0006000495d8185075a02e415380c9034a405c15d82b3204a1a7c11040b989a6018c06e86011bed02b604984c1001e3ac4759817f0ef218142a290928127407c7f580dd0006024a04ad01f1fd6037400184e70127408c03e8193011717ec0d8407d80f2406400780030fca1f848ec807d2a0a3e1c045901b091e1f1a045c00300f240643f291d92a0a3e1c8de90231fd6003c004951f0132010402b407d8a5e01e480c800f22d2547c2a4901a80f312fc039c0171f79003e00b8fbd097e40647f580091fa640840078fdb01d6063c3e8901e801f003c811819f0b6a139c00b8fbd011e002400080f9228601cc76c94b1063e57fc4564073802e3ef400790231fd605fc2da914301f2139c25f9019033e000404780c9203e408402484c100e63ea413985671d0214d2039c47d00123f4c2948045080e1064218901b007b21344378e6c801f407c00b8fbd20423fac0cd800f097e4062007c0dd0bee000c0c981b10fca21d43e987e1011e12740048fd3000211f4b06800b001e00f4039869c80ef094c809403d8bee40740048fd30006139480d85312b39005e03c824d00f23ff40048fd300ee03ac7ed808b002e407c069803d00060004129930b20260554144829320423fac3df86031ca6230c40c80ad0326405c17190231d02033a03ccf870012) (ReplayFast.packedGroup 6 0x4861d387650223179c010410f905e4d2c0978932820f03d404291b9020b19c44cc40fd800a23d207dc005120d03d64d280210e5a1df407a943f217602560438081010a1d943b18e4b0152385c04a8e2481eb1df4043808501ea392c9028edf228e183207ac0fb000a1df46d2890f01ea043c3be872d01fa576cb5b899281fb03d4087877d2432041407e8106821f020404283ad021e0e1c4828111125624a4496855d024a19b4498842d292104468b885c7010202149a58831106621e42e793410222251c4a5893f12820484336899882230204042934b1066173c7a08081010a4d2c41985cf26820442087c3ad021e0eb40834125875a24a44968083010226641ba84471f9e05fc7f341118d0e1a044c740f58b2603d41d6810f020e241a087c90f020a042c0798938820b020404288e911c623949a588330b9e4d047a088eb0cfe23c207ac5930efa1cb448780f5020e03f44718f530d2a041207ec10b01e623e47a980fc820f020c04288fb125644040f1868112b1041608380fd81020214085937101e624c207ad3810b261df4396890f01fa03d447d40fd8b863d4c34a96b72c2e25ba07dc0210f0a269439680d90b1e164c02980fb076600f408288fb11ea238c08585c301e623e4b5b80fc820b021c042943f020a1d943b18e4b0f721f1404ad38d0129041639690ba81f703642c780530b26041448382810f0a0ecc01e80fb270203d63588f5312ba03d44ac410581b2163c029890f01b2164c2c7805305021e1408283b3007a03ec9c086b11ea6041e47780f511d504161408081010a042c9b8810b0b8603cc07ec0d90b1e014c2c983b3007a03ec9c08621126225bc358961681f7021472592050f7103d604080851e7903ce7b7934a81df1adc37f408d811a023c05f80c11ee903b604782f481d738f471f877881cb19248e140e387763d8401040e188d211ac017814881b315d401040cf800a2db205cc95f019e34ec2ac80210172033c8688d0f0e6e1d4c46788a91b363be417080110ee20d9425780d9177a499cac382f8819f15cc2af8cdb0d060be42ac80210abe15d40088d670a4e149469980cf12bd034e2ba8010817302e406987050d06350c2af8d1081a702e46cd80210ab243442e180d32ba21d4a069c0d30b86233c45482f901b358e4337849d1a6a200c92840d38b861d3c69386830a1102e6010874f0c6202e42848ccf06ca2da4ac380d30b862acc35f80a90ad23b8a069cd450abe344a05cc0b90a4a170c11c93d68173185405c8d0f0e6e0c42066c1d903d102e605c8005019902e6318856b0e6e1d4c467889724ce02e4ac380cf86ca2ef2066cb312b0e2aa2065c93b16d10326227883f117252f205cc93b000a078c4e740b7800a0e22059c307065a02b63408cf0814b1a1c67e409ba4220992011c227004502660c880a4812b1d8c19b4093882a10fa045c3ad0e6501f64ab80928093164c2ba4019973a33c400c808b0d02025421e8437063e19fc07f8cfd0092473404c94ef0ce2096403e8cfa81330eb4a17404981fe0c7c757951329de09bc97b401999e219fc6788b9d012a0264311868119fa10bc37086450136006412182411f3a419480480d7008e01ac3d687fb08661024205906d228241ca00cccf10c46006405682550002402433195751f960224946804906cd02b67c28faf1f16198c02387f50ff610cc204840b1f6a45047db401981ae00648158fff008e01ac3d687fb08661024205902d228240ba00cc2ab0146403c01d80192a35028e01c968b0cc5026e67886230de622ec468820d19fd026667886bb0cfe192c3388247049608dc126842f0dc200047ce904920ca00eca8d82ab00331eac3d6917b0ff6086400c8432812b1a040458021012a332c2e1822719c1025665f8625063e1d94397809519b61d2c28b93212d260d542a5843d21c902560a3867f167633f42f8852f0e6e1d4c46a88d90f4621144ab8c67154e166485282d925f2515497e84d70576024a045c681004233fc2f8867f01fe022c338867f19fa083446788d511b220bc3d18845181e4d2c6338aa719ee0b64852945525f21b2c36483eb012703740f7408b81fe0bbc67e8c0f154e33ec338825b00fb46e467b40778b8e0482039c12f16d1006e95d801b230101a65778dba80b7189401340578e8e05b40104051828e1d1a026c04d00ae016c028406582a2444a02dc6b7096a085c71b947b0d4e05e40bb809b0db5014602886b700ae1d8c032881f0b6a51643ba871521c1015e02884b5095a1adc02d805700d219d425684b50d6e058437f4069811a068c11940658e624a6a02dc763072a16d43bc8731103d015e3b185bb103e1c4c94d40518d6e4a043898bca809b1e0401040458d6a1cbc9644041800a273a01ed28d0589008e35d87630e5e03fc0f890b700220c7c00fd3b325ad005e0b68b68802b03cca6e400f877202a408382a2801b1cd410586548017035c8ca803911b500263bd920a800712242f940019fd6005c7de803d20320054005901f0bf6171c000805f00c63e1c80d928d02aa18241298fad2026409437789850d0e19d433f89890be604b401289808003002c80f85fb01ba003c80e84db0326021c0018df7007a4064005901f0bf60374007901d09b6064c001804100123eb481282af20260004376801e8013005400b8fbd203e))) (q (ReplayFast.packedGroup 6 0x19bcb8a958702b905ae3ab812d08be372a0b4c7530e6a1d5c096971282c3170c007415d800a2d020acc19109ae03741e583fb01f501e609092fe802f005c03c4153802e37da0a6c01714ad052600b869c8287005caee4139802e45aa09bc0172b7104d600b83b68267005c8b14131802e4982097c01723f104a600b91f6824b005c3ca4121802e1e3208ac0170f11044600b87cc821f005c3394107802e4902082c01710c503f600b91c081f7005c91040f5802e1e62079c0170f2101fe03f8f1c81c70d1c00c40958b0a0082043c1e32425020e3ae83a28103174484f400f801e3654040868b19c5003e041808119c6003c3418d80801f003cac38ad2801f003c07f8d80801f021c98d81d90102338c3a382710cf630dc6c483090e6a4eac16d88cf020620bc0074085875a4e02040c0951b2a03d404a8d950cf202546ca800516a636240718bcd010a325c040825f061230da071cd89000a2d4c1838087010302546ca8081070a35241ed8d16812b02546c980e3192e19fc07d409581c6325c04a867101f502566c480950eae236442288d50f46038c64b8081027a25ec0798ad301fe03ee0428d8081e7005c16c940d214a4be4b1a92fd01ba13cc15b40e3810202540028b530eae233c40e88a9295e364c07d80e301e630dc90e810301fa36040f1918115a503f607f8671025e2b4c6c4937f1b1d038e3ab88cf07660e040028b530e8e36040908c3701c608ba07dc00516a6483c61b80f327362f32079d1832742051c12c8d891e56363a040c01701e636540028a3d16a6025468b810b01f6325c0408d81244608e433f80ff258e1d5488a8d9315a623543838709061a078416c867110ae1e948d992fd1b12109c238823f0cad03ee0028b53147a042c0798d95012a1d5c91388cf186e20749e3800516a61e1457c90ff179903ce0028a3d16a603cc6a48d170a06042c07d8c970cf2362407e881d275e48741838c3704be2f3207ec73b088e0254440853881f7345c04080f58d023602079c6811b0200843ea8383010d025604a8d811a1a1a046ca40958ab20364043cc97010b345c040c081010a1a1c6ca4085800a02045a9958702d62b4a040c005010236546c98b53002e4c6c0ec958715a625eca2b82392ce61d4c16988d923664f648da88450576135c1f780dd0322045409e8df6810300145a9868b0101020e0028b528103338c216808103b2078c56986bf07720a8cb3982590b8a35dca1f93811b1e0bc489c40818e5a47f461b80210efa5ada03fc06d1c7901ce3b6877508023702028c8c10676380a026c0f90336055c1a794c90a923bd2022c7770986245c367818a804f2d34597401781ea005c46787530e6a26643ab89690ae619ec4ab4017800a005c0ec802712d1005e00b881d01ea1d4c853890e804f170c026807312f9005e417804500fe0134013805112560e9400b8b3b12b101469a580fa802f009c02688d9108a03ec07a8215002d009e02688d9108a0114040808500a2020c0438005004e09b4054924d04a23efa043c1d9010e00144874087808a01fc1d284b5105e207444b832b065e0254383863f1dc9020e2e1807312de005c002933a802f011407a80170656009c280802480e701140438081096a02a475b967280a303fc026c07310120204042899300a2264c4048045002e0204042808326823d04002933b16da013434484aa810703f42e188fd105e01149a5822711f101ce41780f5000a01cc0408017101202147a0867f1345014647d934101f5011602280f5002e0f9c00889a11e5a22ac4688757017225a42bb812d11e501164d080f5008a22ac46887530eae264c39a899901ea19bc4ab857312d1011602280511331011604380850c361a6a00bc04501ea253c3a3801701ea0274028c671132501160028017129e03d448787570ea61cd44cc93a1127203cc2938968802f253c467882f1152005c0228051010600144178105020e20bc092890e820f03d40a18746820b013404a4083919e00140418026812b4d444854027905e4cec04a934b004d0256417892b26964cea041c0f501062aec3a3408392de170c4ac405181ea263cb938051126a4d2c06740458106233c4548045074e1d9404a899d0bce25842e1840312ed025604380850d36186c082408381060014467882f269619fc5b640838cfe24d2013c5c3125d005e4a7801701ea1d1c4678027132622a404294210209009e07a8747119e009c4c6800512ba170c4ba882f01ea008c0874027810644ac013407391ea23ec9a585c311f2008c47e4027804e0014039402781ea1d1c467882f2696025408388cf105e4d2c07a8747004e089c49840278dda18943388026820f25bc49783a7022102562e186b112b21cbc85b802080e703d43a3890b0c4a1bb433889070b862424013c0210f0a009a00bc0f5119e22a44a780731e5a02540109587000a005a04ac8cf1152253c0398f2d105e041c04a8147028625d42e1895c812b233c04a882f024b4d2c49c4095919e01cc44b8095121d043e5b4934b1265025604a807f0106021c0408d5106c254b4aec81f703b245dc31e89990c22043c7f0817d1f8902563b08094821f1d24398920d083e00c2083c63701ea020c040808511fe014447c934b11ea35441b0952d2bb208447df817d1fb901ce0028993020e01cc4c988cf021e) (q (ReplayFast.packedGroup 6 0x374c6f1803f025221b48cc84f8825306f44cb87ed0342596208fc36f1c02047c036814f1ba9047e700876d0e2614bc2988e05231e068c277860f084503de0268019001612246fa8ddf1bba06f40068e85078e1ff46e9885d03290136006800b015a1cbc396846f009a37f46ef80f71be6047c12b8ddd0d1a06f43268e85078e1ff46e9885d267e12fc6fa8df909a611dc20784531c0214bc0ab859a823f013441340f7809a209c0268dfd08e237d4237847d1c02002c056818104ad0136237804d01ee3cec86f84751ec63d340c08f1881ef013423780f71e9a11ec7b1811f04963c6208fc72f0e5a1a3432680f71e9a002c76280ad0b0200347508f7d078e1ff48bd8e2710ba1eac25f92751eb604f420784d90b3614bc22940f78e5e002c762800d0ee6104499f93cf1cf6389c750864d078d0136237800d001611fc23c804d1d723af499f8e2f1f5a384c7468ecf055e462a026c47908fe01341258f0f1c5e3c42026c00d090611bc00580ad0e5e1cb412b868d009a066c0c08ea4809b193423c848308fe02b42c0846f1efa1fd48ee917b22761eac93a804d25c6060479f404d827a1cbc3969335052601347108f51097e166c7a4854523d213447aa81291e5101363b9933f262e1524715400d801602b4397872d1df6379c7568581001a1eac8bd804d08de11fc23c8ef31dea38bc7d6868d1d223c1caaa404d815a3bec6f38581001a1eb489d87ab00163ab43b68019009a3bac0a7811f1d2200e407b80ad0e62124c2468ef31dea45bc2048e19025e03a4a38411f815a092c77540f78c1e0082026c0ad1df6379c0058ead0b020134066c17f0031013600691d9015a3bac71c8d5f29920134297806d1dfd013605687110e1e4c5402686eb1dde134c0948f02816303c4a38400d815a1cbc0068ecd282e01ac93c8e911c3200dc09e8e391dd601460548050801b02b4ae58ef30ee611bc24184791dfe3bd499f8549262d002e00582411e31002e1208237015a064c2c0819f0e5e1cb4346846f001a42847758e951daa069c0058f2500d31a3c370400d8e5e1cb4346846f042602b41148eeb1d2a3b343da883900d200341418ed5004217c48d08f252c36133c27c400d9d9a1ed441c87ad0fda1eac8b48039015a3bac0588039015a3bac38887730dde3c94aea961b27ee13b478a8f1125460034080861d03d901a6397872d0d1a11bc74a8ecd0f6a20e43d5884722d200e40568eeb044a08a4388876d0ee60334347856100d202c43778f252c364fdc27684ef02f23c547888f212b4e5494787852f046a047a034c72f0e221cb43b98731050203dc0a3817d05b201a20bec72f0e5a1cc40be8ca881634a8405884fa83571cbc3b987312a824d5426640cd8e5a03320cfc1930cca067a0d3c0390e621bbc5b682af0e5e4a84a8d81e30f6a34a441c85c52341068689f81ec833f19ec120819683371ffc7504197810a00620cac4bf2aba37e20c9c2411bd506260568ef51e5239dc4618e2083031cb40ab95ac82fb078c591417385560a64a8d40ad82e606040be80ad0ee61f1c98b933f098906061288f1104a205f400c84791e3105f60be817f80421db4170417d84a202b43ba876d0ee605fc0be80ea82ff02b43ba8103299206120b9c25102e505f63ba87310a7905e638982b082e7094c6f540e38eea1db43b9813f102e03aa056c0ad0cf6006412982511e3237ac23c84831e22152478e40cd8dc2588479240ad8e5a1cbc056868d0eda485401040c99b721b0c6de40b39b5a0d346d740ad84a609443b98deb0d123c6400c848308fe11e478e8f0f1e22121c99f84c8814b377c6fa86511c11021678c84791e21006606680190cf233da03ec0050535006600c93db00fa03343b1950300410066052807d019a0064607808501590066553800500322cba056caa7000a2cbc67585c1001e07c4607801986120d1c1968018814b2e745538005165e02cc06640858eca021203ec17902e6033405286bf154e02b463382d90192113c350883f11724be41f590a50576135c03e40ad8d7e038c06680530eee02b4a9c8b68815b1ddc05680cd0cf2038c35d8cf12a722e5c55293bb19e505ce35d8cf081c702b402980e319e22cbc5ce830729021afc55340e38d020332056c6bf019a02b4066825f00a6038c5978cfb181e5b1c55340e3819a1ddca9c40cd800a2cbc67f817301c633c43188119119e225c67d9263084a1854002931b019a1162071ccff02e600840bc863701c61e141d98ccd0b860b3400740e381c600420b9c005165e33fc0b990e3023233c4467881d112e561c00d8aa682f71f1c869862b2aa105ce0b983470c6e00640bcc005165d05ce33f817319fa05e467f8021173a17c416c87390ea646d48d988d909ae211497c9409078601f20bccaa719fe00145ce8441165d05ce01082ef18cd05c61d6818b030a02440b88f41052209640ec957d04f505be103842a82d70c94b35416992b653840e3834882bb194400040ab8156173204ec1190139043e1d685668133064415680990fce043a00fc227003d04663ab81191b361d4c39b87350cf6358208cc1690eae04640968dca823304640ae816b02c10576337815d0ea61c0c3808d2d0d7e02a426684250c76227c41180051682340c19841198eae04b408c415d80421d5c0b4816b001e170c55c812d1b96) (ReplayFast.packedGroup 6 0x3c42006c0071f5a1244787847d0031002e23b800a800f00343448006801b007400680191cea005a00ec00d0032005c00380ad0eda1dcc37f8fad21bd005e0068019000e02b43b687730dfe37f423b847d1bea3eb46f9400d802e380400e8df5003200346f984711bf9003600b8e01001a1cbc99a945d249d00760068007015a1db43b985412b921bfa00bc00d002e154c003800d0cea462200bc019002e007423f84751e9900760198018802f005c7a8800d0e5a00d400380ad0eda1dcc37f872f003a0064006802f1e92104c25f93cf01ce066c7408188805f003473b85f11e9a001c056876d0ee61bfc77a80d70e5e007402f86ed093a1344867962310da21ac20391ab029a128c2528f290b421a3c1898e80802f1cbc99a8773003a017c00c800d000e02b43b684791ec603bc01b96231eb600bc20384d9002e3a8401d813d249d005e0178e7f015a3bec00680070dda1cbc39895410142005c7408f2e807739fc0568efb0b02017c00680070dda561400b87ab0f663cbc42388191d020b3c252958d01421a3c13c8ee0806f39fc0568efb001a1cbc20984bf2c324f3c0738e411d423a0409f8ea71e5d00d62a28594801b00dc6f58037006a003470085491bea37f4003803b1be611c4005403b801a00dc70081570eda1cb424992ee806f00d40068007015a1db43b986ff0dda1cbc386872d0e26017c2c0803f009a002c237847908fe00ec99a8fad0aae02147aa8ef50b3e47a426a85f11e5200dc27e404d9ec6002c3b6872d08de4bba01fc035001a00fc7b1858b0a92055c0cb403f800e002c05680070eda1dcc37f8035001a1c34389847f00763eb42ab8157010900ee79f8549006500d60038689006900de43582ad028500d60068007015a1db43b986ff0e5a572401b80190c721db43968034806f380401ac60d0b2900ce79b8f3b08f237ca006c55900d9002e3448018800f013400c817f0066001c01f804d00320034005872d006a00dc125867b00763b1473f8ea1027e028c1a380b700420f9c2f888e0807702b43b686ef0076399c7318e8901460d1c0398e4f0c1a008201dc72f027e29443968a630e62273c05695872ce626f201ac033049600cc056803f0b020134006800b0e6200d40288e8d1c6601ac3d6913b052602c4709403580321dcc39880351c6203c49ab8122806b02b43ba80a3068e15bc039403380661ecc40c87ab00160034026803f000e02b412b80190cf6033478c86ef1e4a0004155858100be1cbc38687150e6200d473782df02920a0479083c91c9e22fc1af8ed88067013401f80ad019a16043ba876d0ee61cc40358033006e1e3c075403585ae0b643d988190f563c6473786ef029216947928f211c9e3c2a003c0ad007e16040268019001a002c397872d0e622db4003825703b219ec00082ab006a04f493c803b0f5648d48bd80f6806b1cc439680ad28523c6402f82ab1cde04d47908b6d006a03e41f48f0b034a038c531857b13b900d6398872d16da32e463c8a05195e15dc0858735258d001e396873116da02b401f8581009a0034005872f0eea1db401a82ab010e0f9c1b4840105ce07541dd8815060e47648ee8ecd00d6001c01b8e8527061cf440d88250695021e006800b009a00fc01a80871b8203e63988b6d068e028c39780f9263636f207cc72d1ba1021e056803f0b020034005804d006a0aac09e92790f662064171836f010e1cb43988b6d0e5e2facac38bde810f02b401f8581001a002c0268035055604f493c87b310320b8c140872d0e621cbc043873116da02b401f8581001a002c0268035055604f493c87b310320b8c39780f903c636f207cc7310af62db201dc73116da0aac93c87b310320b8c3d5917b0e5e001c01d80391d0a566c9d3882110a209946de4035815a16047628e6701f2047c01b803b006a01447198eb91c2604f40ad84bf24f23b2476087b50c061344749411f80d61ecc3da8819107222444498eb51d96047c1b788cb1d9e0abc26b91a1232606a4098411f86a6370207cce67003202b43ba876d07ce0e04200805100d61ecc3da88191072464c4498ecf1d9619ec72740518e5e00dc01a80391c66384c0288e8c810f36ec577872d0e622db43978dbb01f2047ca8d81730f56021c8bd86191d09047e01b803b25c103e6397872d1b761cc45b6861322ee021c44f8beb10460dbc4b9833481ef0a0407b8dbb1b9206ac30981bb010e566a07bc57b0432027488881c481db29840858d3e814b19ec00c406d9f82008201fc04d00da37f40058ddf00c200341558dd9026a381400c876d0e5a19ec01f8df5091a380430785531ad100fe026806d1bfa002c6ef8061001a0aac09a8e05007e37cc06f84d30b12005c4378def2886393c704406d807e1dcc262803f1bfa01b43b984cd009a0064006867b0dde382477b88270e22002c38a81d70e6202940588dd4814b1dcc08193571abe1b8407c80ec80db209c056800b04ae055c056800b104e095c1b7804d003200346fe867b0dde382477b8de31bba0a0c3ba8773053a1cbc3b6872d1c02466430783e3004a2b5201fc827009a00642498e01007e0294700873100da444c6ea40a58eda1cb429794c4807f002c0268019015a122407b80a51bbe37d43288dfd09a6124c70082570cf63774212800d01be1dd43b9811f093a12fc77b8979054a)))) (q (q (ReplayFast.packedGroup 6 0x4642e188d5001e1e8cb219454809b1abc312816f000a03fc5398911160242a446c884528120eeca68810f0d260582020c00500ae2db40058b41009a00840028b410ab202e42bb8041025a034a026c00516d203fc5398757119e170c454800f00462c449bf804c80932d744c580ff0d5e189417780490d0605bc1d481f5284a19c401f858305fe0bac1ef85c9096a181c38d85bd18621284a64400b802a002a02bc0150cfe002a029c0db0131009635893570636043a009c3af0026067495d401380260a8a00dc31f0d7e09a414a801b07b2014a00dd191095a132200ac015004a04644678897103a006c02b401381520ee40c386bf1dc60ebc26480131f521a7cb2a4015800a009408c88cf112e005406581d911522da402b861503d5016611881fe802b015c3b08015019e021c010401580ae009420d811911aa1e8c467889700ae02a41dc80a503b259cc95d82d30de61b04989818b030e016400a40a5abd6190202bc0d900ad020e1d980a280af015c06b80830e8e029408c88cf103a225c07380de81c716e400740df81061d1c1b480a500422a5c1e683a71ec1015e02b808281af001453980a581061d1c08c88cf115220bc44b8021089e029406b800506d205b45b480cb24c61b1436181e503ba24345b3822b2742000458892912d92096c3fa840b23560484251831502c60e4a06bc0830e8e0464467844f019d029604187470232233c22780cf010600143a3811911aa1e8c37986f101be233c22780211152225c1f3816d16d2032c66b957681070014052808301b2035c01283470232561c46788d511b22db444b880910ae1e8c42290a528aa502497c819101ba0aec26b9587004217c4588890d01fa041c07d811123ba44ec400883909f2038c36b87350c2649b48bb8471263a195a071d26304b645bc7a040a5800a13da041ca9f000a29cc012811911b2211446a87a301b22bc404182dd07de037437a408381b200140128119119e20bc46c884501ae2a5c18480ef004217c440e921d01c60d1c44b80e52636079c0ef890315e203ac03c80f311aa1e8c09980f701f2020c378810109e60294574408381b2001408c88cf103a035c54b921d01c6240c98d81e703be225c07280f5100a04943ef8af1105e1b148ca8f330106059a07cc6f3026e1bd207bc0eb12060c24077813301ea201408a88490fc20fb41c781b104c2042c9318abd086103be1e083ed031e0e42075c2d7077d039630b82030c75038e084830081b3039406b8a9701b203940718005103a225c53980e7a43a2bb455c852b24c5039600280d9089e038c454889701ae2da4931842529161274b648b1081c7008407180d710f61a2431b811d238d038e06c87610d5a308c22780d710f61a2431b811d27a9036646781190049035e1938227000a003c041c5c3060101261d6857e808b036400c87770ed20124022803d010503364a181a5298d02dea4980308163438487b86aa81071df4306846f010619e48c6409b83c6026a003c0072dc502b600380e48157001cafb40a3800e1a52050c007216d027e00396b6810f001c96e4085800e12da03fc00725e501ce0038faa80df001c935406d800e42ea035c0071ca1017e003920c80bb001c900405b800e1caa029c177252d014662d8b6f1b7e2bccb638dce809b19c45b3403f809a00cc01f8021000e00441d986bb24d642dc08b87210e2e1c7c391800f04ce1dac2e184bf298e15d4037824926861124b94880322f219aa026c03300a2003c2e1805311b22114467882f103a202400280ff197e00fc0268d3f15722d045d792db0e72008408182ef18f25384a2382d918420eec0b8405386f61d4a028c0330c4a00fcaf084b501fe089c29b81d300a2144c5df87530066189401f95e1096a03fc11382590d76001401082ef0ce258744ef815f00a6016c5888b2516020174539405b800a00fc0198625044e578412c88cf096a03fc01082ef0d7658744ef815f00a6016c92a8091105e20247998c011e822a5a029c8cf105e2db47998c5880a3001c95f87610cb20f72026cb41274e2eba01fc67f006700940198019000a00fc6554043a53e058201fcb65002200fc696822702c100fe01f80110d1e536c46788cd11b220744178825108a2ddc9cc804317c21ce40b48c4c807f15cc6964033807e00cc3a3804b97c229449118d2c808b001c02290b6807f014c3a38b6480770e8c00c403786e6008201ac1d9003900ce0108785005f02ac306401d9a06080200bc42d003100360038f46801700145b24007800e012c003801700f60034005872d003a14bc12a84910cf6090c7928f1102ba28ba00ec007001a156412a807e802f007478c8019001a11dc23e8f11002e3c3a006c00b015a1db43b986ff000e1cbc396802f0d1a0954121824d0c9a0034019402f800e12640174033800e02b49468e951dd600041e38e1c805f001c12a8f1c8017002c00ec255000d002e0058020802f001c39795968017005c00c80ad1dd63c6400580070e5e1cb43468243049a193432f80011d2a3c441e384771c3a027c78e4017800e1db424c860e801b055478e400b800e1db40058499001a3c4432f850a801b02b4003800b093200647758f1901be1bb42f8872f0ee6018c26984711e1e013c21f93691cde104c27e84c910d6391c0a68f0a80173c6478e800d0016) (q (ReplayFast.packedGroup 6 0x3d02005c01d0016003c0f1801e801f0074005807306120094358800f0066483c952881b009a474c3a4862b004e170c0538e8b0a6e021412c802b064201dc8808e1f02be0eec06c93ad2b31007601280230d6202343b0800500e600cc00d80ff0612002c00e81d9241e4a9440d804d23a61d2431594df2302057c02f8f3304b20162012c00500e60094022801b01fe0c24005803524890116012800500e6010400f825b00360c24022804300ae0202022c025009a4dfc45488b92d1a010a020c023008100ce0078027004600cc020403f814e1ac406c80b30e4a088a019c045007e0174019804b0086007c7c08e150b860964024800b014e38ea02ec043009600fc17d80448047008401380050036008c02e882110a2170c03780870cfe002c959801e80bb19fc0058073241e078c02e801e80e7003c01f40238046009a02ec0870b8601ba011c67f0d1201f200ac10b0135003e00a8083001d00563b780a30d62008a007c0910eca005404780b5017a02fc060926f001e028490d4015875a00540b5808b00ba01ec05b405d814e02ca00ac0a3075a005439287270e32017200ac0a500e60eb400a800f01661ca405883a0802b029403983ad0146026400a8aeb292602a4870809d282102a61d690f7013a46a4a0e409981460eb439490e1111e4f8c13a8c9f001501ce04c8072814b028c199808b075a05ac0c2949301e200c2045c08b014a02ca051d4df0122020e2e1802680e702a4007405181ba41ba007c091001d00f6a6380a300e6001401e878507660e7c04180232a0206943f98f5300a1028e039969080fb005c005407380e60944066407385e600f43c2807307e20fcc051910d0046093c306833d22fe139c78b807c80e709444a14045800a006a01ec68b070600141d9803d2d22250c04b804500e5038e03b80e281bf3f1c82282892009037683b85ad1fc50366053800e8033111400c40d788f60062069c47f0031033e2408018819711cc00c40c9888e006205cc5a10bd5003e2de800e816716fc00740a9895a003a053c4b5001d029625d800e813b12c400740998bb2003a048c175001d022e28c800e80f7146c00740778a26003a037c763001d016e2f688290bd5015e0f186710017002c6df405180160142026c00b1b91012e00594a88093002ca154043801632f2020c00b1ba100fe0058c5a8067002c5f7402780163502012c00b1b9d008e0058327108236fa00fc00b15e5006e0058b6e802b16ec0074013819202ca008c765063e016a005c00b01fe0042005c013002a29440098011001600544ca8d2d2e2a042c1dc85c30096003c9139393189a07641d292d7159e0a8cb3983d70035004e00880ff0042004c08c88cf103a002c00f833502064604008401f8026007c008802302a24602011c36f0232233c40e8023068e0044140800b002a1d3c78f80870d1a19341158001038a08743fa87ed03da00e40148f9a804704f4008828100160054237807b0b225c8c7fb8f9b020649ec19a95810f5a00e40a5401f802a04b417c4013802200cc01080a72bd2004a008c021004e004400f85c30046003a00fc0110016009400f81d9007e15ec5be403f8022009400f81d90016483c41188d9002219c404e4025804e004433f800b0232233c466881d10fe009462c8309243a03b434186710032371c01f812d23be35ac03b8048807f1cd46e6861b0a422312012c027002200943c285c3001e1d8c2994025804a0464466887f119e22a440e8027002219fc0058c01153e487408585c30d0619c4503800f0a42149c658812d26fe50cc65b85c70091009601f8937004a2a5a01fc11911b2211446a87a310a6233c417881d004e00442f8800b0612487407780eb021604343418671003215cc01f852b0a42010497c9455214a037426b813902a6018c242404195d24c24576403f80220464467881d0016483c35d8671004e4874086810b11b221140758309105e19fc00a868f0c4a02641ef88c9137a170c70f839306de003c1dd815f27ce3dc2013c0110cfe002c4b38ab91a7e00fc6108309004e046446788d511b2202440e882f11521e8c422921d0ce234d49bf8d3b02da31e407792f901d6515485286c10d920374a8e810504b21edc9788f40804f002c0138010807f002c55c80110cfe34fc4b3838b0d7601bc63c8025004f007c22d8bae804b0d1c08c88d511b21e8c4229455214a4be4a0482bb02b1007e341803e802300546968021003e00cc008966303e6002c00a8a5117c242ac6ad40118042009c1d69151003e00cc00580150022012c04583ad1dc619f401286851196046a013c01f002a009c2a380330042002c573804b17c232ac39f8739288e36f2013c015003e00840058d010702012a00fc0210016005408c88cf004e007c1d9836912860eec1178c4c803f00546558027002a3134020800b0042007c081836f2e4600642b9810b002a0434084811911b22114467882f103a2024466920f06122b9c4c880ef03b6170c2958521001e04b46ad87372a1618440218f3302be059c0c187dd01224764079828d2346110c430404384b2096caf08db880830054005801f02162942013c01f0206010a00fc119119e2074005921d06620c142e1800f003e0054626400b800a015c5b6800b01fe2d04539802100820bbc5928099009a1a0c01340998c4a) (ReplayFast.packedGroup 5 0x2ac11481d08013002c33c9075000e00648a080091f32033c83085e90be613ac071805100162dac3b794b10991002600c824300020934802803d068e00242358469018a00b409d4009801600648a0800716d600243b7807500e21a0401a8bf50082418483c802f0d4602340938684807b002c00c80070d0e01d40388035008241e402185f320c21a0401e802e8087002c01a804120f20ae402180c5018206f4030914120de001c340899f057e1dbc830840b008e00bc03c90d301d21a12021c00708d604acae1404189da1ba201ec007228200f49898468807b002c7d8899e806b002c8a08007017e030c063846b08ce17a4340899f083a41843b790d30dc241e4017c013002e200a00cc00b20ea41a406b80cb1f324184129904500321a04121824d097e0004802906f006a00f4331802f20b20b3c1639079206e10343288884807b002c834907501ae3e643408243049a40140659061097e41bc01a80c701864cd40278f1b000a0d1caa7813b0e8601ac21f87290652155c05c809100b500d601a834720ea035c7cc8253208a3fd400784d900c60094371805320b100d6007800b20ea035c7cc80cb20c2094c82280010556013c78d866323ba00bc82c8ff501b61a440c686e307c21d1418f806a805f0aac017803381b63fd2017d1dd0d2200ae0c88ff48033002c83a80d71f321a1c12980d11f8e4114031824d200a037c1218001055606f41e3957525da4a3c00c90790dc21a3c01582c9059e40dc82c81c3078a2372015c00f068e000415586e9228a18b483b9059033202bc1f48ff4800f002c0039075003a00ac83480d701963e64830928d233a094c7e38687048609344099045000240140d690788057002c00e8007000a00ac7cc928d09c2482c3b882cb260d00ae005801d2282001c83a8025019e41842f485f308223eb405d80c509d61f54004920b20f241dc3b88ff506e217e41bc851e800f002c010877d0c1a001c3409335249d001e0058021003a1df4306918d000e00ec9469664800f002c0028f1b00561d6401786810cf2450426384c50d62001ca38402f800a3c6c0158027007500aea74960700161d64321805e804b3fd4012800500563e6409e8145027e41d47ea80650076152408980c527121192015c00b00560254005868b000a04f401394c9251a060a015c0051fea04f483a81411faa009e078954c804b1a2c00540238d02002a00fc4cb14a1007633c800a80371a1c005c00b001f00843c2802f0079002e002801b004217c4012800b00e60c2400e80410086009c00f82d90b86029c71d8f6b04b21b04a34808125f20fac0f086f3032222e440493af04d6))) (q (q (ReplayFast.packedGroup 4 0x2ae469a80c90e76113c19688812acd00cea648182806300bc010400f801e0b0a005d43f001500beaa7800a805b1f54005402b8b1e002a012c593001500663be800a8023003c592400d8eba002a004c00f1955001e0078cb08003002c345800b000200dc00340018022093400580190002004400380090b1a3c6c002875b0eb219e4340846b007602b48ad93cf2a8200341944019848e0042000c00f099e4114000862d20b10006019801900020aac0308009000e00ac08287ab02aa05447cc8fd52ca63fd200cc2370023002c343800b001e001c004858d0022084c01682570cf21a0400c95c908d617cc83c80c1018e02ec0174019801600440168679200a3e6401c8019037a00947fa402f818a4184181802f0d6605ea016c00902aa001a012cf9920de41a420784d9004a035403387ab22f6211c94784a500d241e200cc0070012401400881bd0426007400c815504ad0066005800f000e00242c687c720d200941298f99007612fc7e3888702ca0a043d582c322f64a3c83c40118002090c0059005001200947cc8759047a19e434090452b0a1eac3d6884722760064834803b266a456c1498fc70112015425f84c30062024c8378407082e136425280110436428420640118d1e08a4008827f0dc2103200cc00b000e00242c68f1b01c2) (ReplayFast.packedGroup 3 0xb40188559000e2ba4563845715cd001e0108023003a00b4018802b25c2356c6d9800700110046010802d006200ac002801116ce29cc5a4800785b2032482140038052002c0108023003a00b401880250056001401a800720ca3e74001960720da3f64174810b027e0044b4b8a72806b002c2e18021003a00b40188025299200fa003c0290016008400c8023003a0014009809f0382227c40780350d862ba40038b6718a6078cb50403580620084012800516d22bb452e80151b8500a601080190052025c036400b800a2d0401a80210032007400586e110063c9c03640358042008c00e802d006200ac2ac8d0f1a5a)) (q (ReplayFast.packedGroup 2 0x8400580310056000c00b80350042008c00e803100561b840098f9d01a60002001c02900160084011801d0062009400280031b8e29846de8af1002a2db2001c0290016008400c8023003a00b401880250056000c370800f2b9201fc00880070216296451b89bd13e6140c184801e800f008400e80110046) (ReplayFast.packedGroup 0 0x10802f001a006c0108001006200ac012928d005a001401380328003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41441 : (runProg 6 (evenMask 217) (s41441,get4 s41441 0) p41441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h63 h64 h75 h78 h80 h84 h102 h104 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s41441 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3519,(R Z7522 u28 28),(R u1 Z3 1)⟩,⟨(R u84 Z903 84),Z4833,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1656 u80 80),(R (R Z5520 u63 63) u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u46 Z2469 46),Z6014,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3718,(R Z7771 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,Z5216,Z1076,Z1076⟩,⟨Z1833,Z5620,Z1833,Z1833⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R Z6332 u80 80) u104 104),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u65 Z431 65),Z4248,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1227 84),(R (R Z5326 u63 63) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2083,(R Z5753 u106 106),Z2083,Z2083⟩,⟨(R u57 Z2939 57),Z6520,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4649,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u84 Z1437 84),(R Z5433 u106 106),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2264,(R (R Z5827 u63 63) u127 127),Z2264,Z2264⟩,⟨(R u126 Z3304 126),Z6795,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3568,(R Z7593 u28 28),(R u65 Z22 65)⟩,⟨Z943,(R Z4864 u106 106),Z943,Z943⟩,⟨(R u65 Z1704 65),(R (R (R Z5550 u63 63) u106 106) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2525 57),Z6074,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u102 Z289 102),Z3784,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1126,(R Z5248 u106 106),Z1126,Z1126⟩,⟨Z1888,(R (R Z5637 u63 63) u127 127),Z1888,Z1888⟩,⟨Z2764,(R Z6382 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u78 Z483 78),Z4347,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u121 Z1276 121),Z5349,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2143 46),(R Z5772 u106 106),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z2959 121),(R Z6558 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R Z4719 u63 63) u127 127),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1496,(R Z5465 u106 106),Z1496,Z1496⟩,⟨Z2295,Z5847,Z2295,Z2295⟩,⟨Z3333,Z6849,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,(R Z7688 u28 28),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4884,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1765,Z5570,Z1765,Z1765⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6150 u104 104),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z326 71),Z3832,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),Z5281,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z1960 102),(R Z5664 u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2825,Z6426,Z2825,Z2825⟩⟩,⟨⟨Z559,(R Z4431 u106 106),Z559,Z559⟩,⟨Z1338,(R (R (R Z5381 u63 63) u106 106) u127 127),Z1338,Z1338⟩,⟨Z2220,(R (R (R Z5788 u63 63) u106 106) u127 127),Z2220,Z2220⟩,⟨(R u121 Z3046 121),Z6616,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z819 1),Z4786,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1556,Z5481,Z1556,Z1556⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5863,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3380,(R Z6982 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3658,(R (R Z7743 u28 28) u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,(R (R Z4902 u63 63) u127 127),Z1046,Z1046⟩,⟨Z1805,Z5591,Z1805,Z1805⟩,⟨(R u116 Z2646 116),Z6292,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z361 71),Z3881,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1204 u20 20),Z5299,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u7 Z1996 7),Z5685,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2872 u127 127),(R Z6474 u104 104),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z615,(R Z4579 u106 106),Z615,Z615⟩,⟨Z1421,Z5403,Z1421,Z1421⟩,⟨Z2246,(R (R Z5810 u63 63) u127 127),Z2246,Z2246⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6672,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z881,(R (R Z4812 u63 63) u127 127),Z881,Z881⟩,⟨(R Z1603 u127 127),(R (R Z5498 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2438,Z5980,Z2438,Z2438⟩,⟨Z3469,(R Z7356 u28 28),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3528,(R Z7530 u28 28),(R u1 Z7 1)⟩,⟨Z907,(R Z4839 u106 106),Z907,Z907⟩,⟨(R u1 Z1663 1),Z5527,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u110 110),Z6026,(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R (R Z2502 u80 80) u104 104) u110 110)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3729,Z7783,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,Z5223,Z1088,Z1088⟩,⟨(R u116 Z1847 116),(R (R Z5624 u63 63) u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6346 u80 80),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨Z450,Z4283,Z450,Z450⟩,⟨(R u57 Z1242 57),Z5332,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2097 57),(R Z5757 u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2947 57),Z6532,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4665,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1443,Z5438,Z1443,Z1443⟩,⟨Z2276,(R (R Z5831 u63 63) u127 127),Z2276,Z2276⟩,⟨Z3317,Z6809,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,Z7604,(R u65 Z30 65)⟩,⟨(R u84 Z948 84),Z4868,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1715,Z5556,Z1715,Z1715⟩,⟨(R u121 Z2542 121),(R Z6084 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z3803,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u7 Z1132 7),(R Z5268 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1897,Z5641,Z1897,Z1897⟩,⟨Z2770,Z6400,Z2770,Z2770⟩⟩,⟨⟨(R u75 Z525 75),Z4375,(R u75 Z525 75),(R u75 Z525 75)⟩,⟨Z1282,Z5355,Z1282,Z1282⟩,⟨Z2151,(R Z5776 u106 106),Z2151,Z2151⟩,⟨(R u121 Z2963 121),Z6574,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z768,Z4768,Z768,Z768⟩,⟨(R u126 Z1533 126),(R Z5469 u106 106),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u46 Z2302 46),(R (R Z5851 u63 63) u127 127),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3341,Z6856,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R Z7696 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z1010 84),(R (R Z4888 u63 63) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1782,Z5574,Z1782,Z1782⟩,⟨(R u116 Z2602 116),Z6240,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3840,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1171 71),Z5285,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R Z5669 u106 106),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨Z2831,Z6434,Z2831,Z2831⟩⟩,⟨⟨(R (R Z570 u11 11) u28 28),Z4444,(R (R Z570 u11 11) u28 28),(R (R Z570 u11 11) u28 28)⟩,⟨(R Z1363 u28 28),(R (R Z5389 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u75 Z2224 75),(R (R Z5795 u63 63) u127 127),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u121 Z3059 121),Z6630,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4792,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1574,Z5485,Z1574,Z1574⟩,⟨Z2402,(R (R Z5868 u63 63) u127 127),Z2402,Z2402⟩,⟨Z3386,(R Z6997 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z163,Z3670,(R (R Z7749 u28 28) u104 104),Z163⟩,⟨Z1054,Z5196,Z1054,Z1054⟩,⟨(R Z1815 u67 67),(R Z5608 u106 106),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2658,(R Z6300 u80 80),Z2658,Z2658⟩⟩,⟨⟨Z387,Z3999,Z387,Z387⟩,⟨(R Z1208 u20 20),(R (R Z5306 u63 63) u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u71 Z2019 71),Z5691,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2876 u127 127),Z6492,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z623 u14 14),(R (R (R Z4587 u63 63) u106 106) u127 127),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u84 Z1425 84),(R (R Z5414 u63 63) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2251,Z5814,Z2251,Z2251⟩,⟨(R u126 Z3197 126),(R Z6680 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z885 u20 20),Z4819,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1614,(R (R Z5505 u63 63) u127 127),Z1614,Z1614⟩,⟨(R Z2450 u127 127),Z5988,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3475,(R (R Z7401 u28 28) u80 80),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3545,(R Z7568 u28 28),(R u1 Z13 1)⟩,⟨Z915,Z4844,Z915,Z915⟩,⟨(R u65 Z1689 65),(R Z5542 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,Z6048,Z2507,Z2507⟩⟩,⟨⟨Z247,Z3756,(R Z7798 u104 104),Z247⟩,⟨(R (R Z1102 u30 30) u54 54),Z5230,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u116 Z1854 116),Z5628,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2732,Z6358,Z2732,Z2732⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4312 u63 63) u127 127),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u57 Z1250 57),(R (R Z5339 u63 63) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2105,(R Z5762 u106 106),Z2105,Z2105⟩,⟨(R u121 Z2951 121),(R Z6542 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4689 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5447,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2286,Z5835,Z2286,Z2286⟩,⟨Z3321,(R Z6839 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3593,(R Z7643 u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z997 84),Z4872,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1734 u38 38),Z5562,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2550 121),Z6114,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3821,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),(R Z5272 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z1902 102),(R (R Z5646 u63 63) u127 127),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z6410 u28 28),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u75 Z538 75),Z4399,(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5373 u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2194,(R Z5780 u106 106),Z2194,Z2194⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6584 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z780 u14 14),(R Z4774 u106 106),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u126 Z1541 126),Z5473,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2332,Z5855,Z2332,Z2332⟩,⟨Z3355,(R Z6864 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,Z7708,(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z4893 u63 63) u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1790,Z5578,Z1790,Z1790⟩,⟨Z2632,(R Z6256 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z337 7),Z3860,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1177,Z5290,Z1177,Z1177⟩,⟨(R u7 Z1981 7),Z5673,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2848,Z6448,Z2848,Z2848⟩⟩,⟨⟨(R u75 Z576 75),Z4477,(R u75 Z576 75),(R u75 Z576 75)⟩,⟨Z1372,Z5395,Z1372,Z1372⟩,⟨(R u75 Z2230 75),Z5800,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6638,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4803 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1582,Z5489,Z1582,Z1582⟩,⟨(R Z2425 u63 63),(R (R Z5872 u63 63) u127 127),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3413,Z7031,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3692,(R Z7755 u28 28),(R u84 Z181 84)⟩,⟨Z1062,Z5203,Z1062,Z1062⟩,⟨Z1819,(R Z5612 u106 106),Z1819,Z1819⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z6312 u28 28) u80 80),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4039,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u84 Z1215 84),(R (R Z5311 u63 63) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2024 u104 104),(R (R Z5697 u63 63) u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6500,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4631,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u84 Z1429 84),(R Z5421 u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2255,Z5819,Z2255,Z2255⟩,⟨(R u126 Z3203 126),Z6700,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u84 Z891 84),Z4823,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1634,Z5509,Z1634,Z1634⟩,⟨Z2454,Z5996,Z2454,Z2454⟩,⟨Z3495,(R (R Z7446 u28 28) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3550,(R Z7589 u28 28),(R u1 Z17 1)⟩,⟨(R Z938 u20 20),(R Z4859 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1698 65),(R Z5546 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2516 57),Z6058,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3778,(R Z7823 u104 104),(R (R Z271 u14 14) u38 38)⟩,⟨Z1114,(R Z5237 u106 106),Z1114,Z1114⟩,⟨(R u116 Z1864 116),Z5632,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6370,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u78 Z472 78),Z4341,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 Z1268 121),Z5344,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2126 121),(R Z5768 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2955 121),(R (R Z6550 u28 28) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4707 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1485,Z5451,Z1485,Z1485⟩,⟨(R Z2291 u106 106),Z5841,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3325,(R (R Z6843 u28 28) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3611,(R Z7648 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z1001 84),Z4877,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 Z1750 102),Z5566,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2570,Z6126,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z321 71),Z3827,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5276 u63 63) u106 106) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1911,Z5650,Z1911,Z1911⟩,⟨(R u126 Z2813 126),Z6418,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u75 (R Z544 u67 67) 75),(R (R Z4419 u63 63) u127 127),(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,⟨Z1322,(R Z5377 u106 106),Z1322,Z1322⟩,⟨(R Z2213 u11 11),(R Z5784 u106 106),(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨(R u57 Z3022 57),Z6604,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z784 u14 14),Z4780,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5477,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2342 u110 110),(R (R Z5859 u63 63) u127 127),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3373,(R Z6874 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3647,(R (R Z7736 u28 28) u104 104),(R u65 Z70 65)⟩,⟨Z1023,(R (R Z4897 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1794,(R (R Z5585 u63 63) u127 127),Z1794,Z1794⟩,⟨(R u116 Z2640 116),Z6272,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z341 7),Z3864,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1197,Z5294,Z1197,Z1197⟩,⟨(R u7 Z1990 7),Z5678,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2854,Z6460,Z2854,Z2854⟩⟩,⟨⟨Z587,(R Z4567 u106 106),Z587,Z587⟩,⟨(R u75 Z1381 75),Z5399,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2242,Z5804,Z2242,Z2242⟩,⟨(R u116 Z3105 116),Z6652,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z864,Z4807,Z864,Z864⟩,⟨Z1591,(R (R Z5493 u63 63) u127 127),Z1591,Z1591⟩,⟨Z2429,(R Z5970 u80 80),Z2429,Z2429⟩,⟨Z3441,(R Z7136 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3703,(R (R Z7762 u28 28) u104 104),(R u84 Z186 84)⟩,⟨Z1072,(R Z5212 u106 106),Z1072,Z1072⟩,⟨Z1825,(R (R (R Z5616 u63 63) u106 106) u127 127),Z1825,Z1825⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6324 u80 80),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4199,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1222,Z5319,Z1222,Z1222⟩,⟨(R Z2052 u38 38),Z5703,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u116 Z2909 116),Z6512,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z644,Z4644,Z644,Z644⟩,⟨Z1433,Z5427,Z1433,Z1433⟩,⟨Z2259,Z5823,Z2259,Z2259⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6720,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z897,Z4829,Z897,Z897⟩,⟨Z1650,Z5515,Z1650,Z1650⟩,⟨Z2461,Z6006,Z2461,Z2461⟩,⟨Z3503,(R (R Z7450 u28 28) u80 80),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3521,(R Z7523 u28 28),(R u1 Z4 1)⟩,⟨(R u84 Z904 84),Z4834,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1657 u80 80),(R Z5522 u106 106),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2472,Z6016,Z2472,Z2472⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3719,Z7772,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,Z5218,Z1077,Z1077⟩,⟨Z1836,Z5621,Z1836,Z1836⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6334 u80 80),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨Z440,(R (R Z4249 u63 63) u127 127),Z440,Z440⟩,⟨Z1232,Z5327,Z1232,Z1232⟩,⟨(R u57 Z2086 57),(R Z5754 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2941 57),Z6522,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z4651,(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R u84 Z1438 84),Z5434,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2273,Z5828,Z2273,Z2273⟩,⟨(R u126 Z3305 126),Z6802,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3570,(R Z7594 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z944 84),(R Z4865 u106 106),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1706,Z5553,Z1706,Z1706⟩,⟨(R u121 Z2535 121),Z6076,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u78 Z290 78),Z3787,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1127,Z5249,Z1127,Z1127⟩,⟨(R Z1893 u38 38),Z5638,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2766,(R Z6384 u104 104),Z2766,Z2766⟩⟩,⟨⟨(R Z490 u106 106),Z4357,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 Z1277 121),Z5350,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2145,(R (R (R Z5773 u63 63) u106 106) u127 127),Z2145,Z2145⟩,⟨(R u121 Z2960 121),(R Z6560 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R (R Z4727 u63 63) u127 127),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1497,(R Z5466 u106 106),Z1497,Z1497⟩,⟨(R u46 Z2297 46),Z5848,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3335,(R Z6851 u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,(R Z7690 u28 28),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4885,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1767,(R (R Z5571 u63 63) u127 127),Z1767,Z1767⟩,⟨(R u116 Z2589 116),(R Z6152 u104 104),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 Z330 71),Z3833,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),Z5282,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u102 Z1969 102),(R Z5665 u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2826,Z6428,Z2826,Z2826⟩⟩,⟨⟨Z561,(R Z4432 u106 106),Z561,Z561⟩,⟨Z1339,Z5382,Z1339,Z1339⟩,⟨Z2221,Z5790,Z2221,Z2221⟩,⟨(R u121 Z3047 121),Z6618,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4787,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1558,Z5482,Z1558,Z1558⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z5865 u63 63) u127 127),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3382,(R Z6992 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3661,(R Z7744 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1047,(R (R Z4903 u63 63) u127 127),Z1047,Z1047⟩,⟨Z1808,Z5593,Z1808,Z1808⟩,⟨(R u116 Z2647 116),(R Z6294 u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z363 71),Z3983,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1205 u20 20),Z5300,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1997 7),(R (R Z5686 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2873 u127 127),(R Z6476 u104 104),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z618,(R Z4580 u106 106),Z618,Z618⟩,⟨(R u84 Z1422 84),Z5405,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2248,Z5811,Z2248,Z2248⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6674 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z882,Z4814,Z882,Z882⟩,⟨(R Z1604 u127 127),Z5500,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2440,Z5982,Z2440,Z2440⟩,⟨Z3470,(R (R Z7357 u28 28) u104 104),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3530,Z7535,(R u1 Z9 1)⟩,⟨Z908,Z4840,Z908,Z908⟩,⟨(R u1 Z1666 1),Z5528,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2503 u80 80) u110 110),Z6028,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3733,(R Z7787 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5225 u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1848,Z5625,Z1848,Z1848⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6348 u80 80),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z456,Z4291,Z456,Z456⟩,⟨(R u57 Z1244 57),Z5333,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2099 57),(R Z5758 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6534 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R (R Z4672 u63 63) u127 127),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1447,Z5440,Z1447,Z1447⟩,⟨Z2277,Z5832,Z2277,Z2277⟩,⟨Z3318,Z6817,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,Z7611,(R u65 Z31 65)⟩,⟨(R u84 Z952 84),Z4869,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1720,(R (R Z5558 u63 63) u127 127),Z1720,Z1720⟩,⟨(R u121 Z2544 121),Z6086,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3805,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),(R Z5269 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z1898 102),(R (R Z5642 u63 63) u127 127),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2771,Z6404,Z2771,Z2771⟩⟩,⟨⟨(R u75 Z526 75),(R Z4383 u106 106),(R u75 Z526 75),(R u75 Z526 75)⟩,⟨Z1288,Z5358,Z1288,Z1288⟩,⟨(R u46 Z2154 46),(R Z5777 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2964 121),Z6576,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z775,Z4769,Z775,Z775⟩,⟨(R u126 Z1535 126),(R Z5470 u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u46 Z2304 46),(R (R Z5852 u63 63) u127 127),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3351,(R Z6858 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,Z7698,(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4889,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1787,Z5575,Z1787,Z1787⟩,⟨Z2611,Z6244,Z2611,Z2611⟩⟩,⟨⟨Z334,Z3854,Z334,Z334⟩,⟨(R u71 Z1172 71),Z5286,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5670 u106 106),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2832,Z6438,Z2832,Z2832⟩⟩,⟨⟨(R (R Z571 u11 11) u28 28),Z4447,(R (R Z571 u11 11) u28 28),(R (R Z571 u11 11) u28 28)⟩,⟨(R (R Z1364 u11 11) u28 28),Z5391,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u75 Z2225 75),Z5796,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R u121 Z3060 121),Z6632,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4794,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1579 u63 63),Z5486,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2405,Z5869,Z2405,Z2405⟩,⟨Z3388,(R Z7000 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3689,(R Z7750 u28 28),(R Z164 u20 20)⟩,⟨Z1056,(R Z5198 u106 106),Z1056,Z1056⟩,⟨(R Z1816 u67 67),(R Z5609 u106 106),(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨Z2665,(R Z6304 u80 80),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z392 1),Z4027,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1209 84),Z5308,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2021 71),(R (R Z5692 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2877 u127 127),(R Z6494 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z625,Z4599,Z625,Z625⟩,⟨Z1426,Z5415,Z1426,Z1426⟩,⟨Z2252,(R (R Z5815 u63 63) u127 127),Z2252,Z2252⟩,⟨(R u126 Z3199 126),(R Z6688 u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z886 u20 20),Z4820,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5506,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2451 u127 127),(R Z5990 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3488,(R (R Z7413 u28 28) u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3546,(R Z7578 u28 28),(R u1 Z14 1)⟩,⟨Z917,Z4845,Z917,Z917⟩,⟨(R u65 Z1692 65),(R Z5543 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),Z6050,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z268 u14 14),Z3763,Z7799,(R Z268 u14 14)⟩,⟨Z1103,Z5231,Z1103,Z1103⟩,⟨(R u116 Z1858 116),Z5629,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2735,Z6360,Z2735,Z2735⟩⟩,⟨⟨(R Z465 u14 14),(R Z4329 u106 106),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u57 Z1251 57),Z5340,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2121 121),(R Z5764 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2952 121),(R Z6544 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4691 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5448,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2287,(R (R Z5836 u63 63) u127 127),Z2287,Z2287⟩,⟨Z3322,(R Z6840 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z35,Z3594,(R Z7644 u28 28),Z35⟩,⟨(R u84 Z998 84),Z4873,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1735 u38 38),Z5563,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2551 121),Z6118,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3823,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R Z5273 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u102 Z1903 102),Z5647,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u126 Z2807 126),(R Z6412 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z4407,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5374 u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2206,(R Z5781 u106 106),Z2206,Z2206⟩,⟨Z3018,Z6592,Z3018,Z3018⟩⟩,⟨⟨(R Z781 u14 14),Z4775,(R Z781 u14 14),(R Z781 u14 14)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5474,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2334,(R (R Z5856 u63 63) u127 127),Z2334,Z2334⟩,⟨Z3357,Z6865,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,Z7727,(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4894,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1791,(R (R Z5580 u63 63) u127 127),Z1791,Z1791⟩,⟨(R Z2634 u52 52),Z6260,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z338 7),Z3861,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R (R Z5291 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u7 Z1984 7),Z5674,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2849 u63 63),Z6452,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u75 Z580 75),Z4485,(R u75 Z580 75),(R u75 Z580 75)⟩,⟨(R u75 Z1373 75),(R (R Z5396 u63 63) u127 127),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R u75 Z2233 75),(R (R Z5801 u63 63) u127 127),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6640,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z854 65),Z4804,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1584,Z5490,Z1584,Z1584⟩,⟨(R Z2426 u63 63),Z5954,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3415,(R Z7097 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3694,(R Z7758 u28 28),(R u84 Z183 84)⟩,⟨Z1064,(R (R Z5207 u63 63) u127 127),Z1064,Z1064⟩,⟨Z1820,(R Z5613 u106 106),Z1820,Z1820⟩,⟨(R u116 Z2698 116),(R Z6316 u80 80),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4047 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1219 84),(R (R Z5312 u63 63) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2036,Z5698,Z2036,Z2036⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6502,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4633,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1430,Z5422,Z1430,Z1430⟩,⟨Z2256,Z5820,Z2256,Z2256⟩,⟨(R u126 Z3204 126),Z6708,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z4825 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1637,(R Z5511 u106 106),Z1637,Z1637⟩,⟨(R u46 Z2456 46),Z5998,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3498,(R (R Z7447 u28 28) u80 80),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3563,(R Z7590 u28 28),(R u1 Z18 1)⟩,⟨(R Z940 u20 20),(R Z4861 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1700 65),(R Z5547 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2518 57),Z6060,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u102 Z286 102),Z3780,Z7837,(R u102 Z286 102)⟩,⟨Z1123,Z5238,Z1123,Z1123⟩,⟨(R Z1866 u104 104),Z5633,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6374,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u78 Z477 78),Z4343,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u121 Z1270 121),Z5345,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),(R Z5769 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2956 121),(R (R Z6552 u28 28) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z4709,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1487,Z5452,Z1487,Z1487⟩,⟨(R Z2292 u106 106),(R (R Z5842 u63 63) u127 127),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3326,(R Z6844 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R Z7651 u28 28),(R u1 Z39 1)⟩,⟨(R u84 Z1002 84),Z4879,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z1751 102),Z5567,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6128,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z322 71),Z3828,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),Z5277,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1914,(R (R Z5651 u63 63) u127 127),Z1914,Z1914⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6420,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R (R Z4420 u63 63) u127 127),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨Z1328,(R Z5378 u106 106),Z1328,Z1328⟩,⟨Z2216,(R (R (R Z5785 u63 63) u106 106) u127 127),Z2216,Z2216⟩,⟨(R u57 Z3032 57),(R Z6610 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z811,Z4782,Z811,Z811⟩,⟨Z1553,Z5478,Z1553,Z1553⟩,⟨(R Z2344 u110 110),Z5860,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3375,(R (R Z6936 u28 28) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3649,(R Z7737 u28 28),(R u65 Z71 65)⟩,⟨Z1032,Z4898,Z1032,Z1032⟩,⟨Z1796,(R (R Z5586 u63 63) u127 127),Z1796,Z1796⟩,⟨(R u116 Z2642 116),(R Z6276 u104 104),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z342 7),Z3866,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1198,Z5295,Z1198,Z1198⟩,⟨(R u7 Z1992 7),(R (R Z5679 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2855,Z6464,Z2855,Z2855⟩⟩,⟨⟨Z588,(R Z4568 u106 106),Z588,Z588⟩,⟨(R u75 Z1384 75),Z5400,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2243,(R (R Z5806 u63 63) u127 127),Z2243,Z2243⟩,⟨(R u116 Z3114 116),(R Z6654 u104 104),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z869,Z4809,Z869,Z869⟩,⟨Z1600,Z5494,Z1600,Z1600⟩,⟨Z2431,(R Z5972 u80 80),Z2431,Z2431⟩,⟨Z3443,(R Z7322 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3708,(R Z7763 u28 28),(R u84 Z187 84)⟩,⟨Z1073,Z5213,Z1073,Z1073⟩,⟨Z1827,Z5617,Z1827,Z1827⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6326 u80 80),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z4215 u106 106),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1224,Z5320,Z1224,Z1224⟩,⟨(R Z2053 u38 38),(R (R Z5704 u63 63) u127 127),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u116 Z2911 116),(R Z6514 u104 104),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z651,(R (R Z4645 u63 63) u127 127),Z651,Z651⟩,⟨(R u84 Z1434 84),Z5428,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2260,Z5824,Z2260,Z2260⟩,⟨(R u126 Z3301 126),(R (R Z6783 u28 28) u80 80),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z899,Z4830,Z899,Z899⟩,⟨(R Z1653 u80 80),Z5516,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2463,Z6008,Z2463,Z2463⟩,⟨Z3505,(R (R Z7452 u28 28) u80 80),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,(R (R Z7526 u28 28) u104 104),(R u1 Z5 1)⟩,⟨(R u84 Z905 84),Z4835,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1658 u80 80),Z5524,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2486,Z6018,Z2486,Z2486⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3722,(R Z7777 u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,Z5219,Z1079,Z1079⟩,⟨(R Z1842 u52 52),Z5622,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2709 116),(R Z6338 u80 80),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨Z443,(R (R Z4251 u63 63) u127 127),Z443,Z443⟩,⟨Z1235,(R Z5330 u106 106),Z1235,Z1235⟩,⟨(R u57 Z2089 57),(R Z5755 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2945 57),Z6524,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z4661,(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1439,Z5436,Z1439,Z1439⟩,⟨Z2274,Z5829,Z2274,Z2274⟩,⟨(R u126 Z3306 126),Z6805,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3572,(R Z7596 u28 28),(R u65 Z28 65)⟩,⟨(R u84 Z945 84),(R Z4866 u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1712,Z5554,Z1712,Z1712⟩,⟨(R u121 Z2538 121),Z6080,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z3789,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1128,Z5254,Z1128,Z1128⟩,⟨(R Z1894 u38 38),Z5639,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2767,Z6386,Z2767,Z2767⟩⟩,⟨⟨(R u75 Z522 75),Z4364,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u121 Z1279 121),(R (R Z5351 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2147 46),(R Z5774 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2961 121),(R Z6566 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4731 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1498,(R Z5467 u106 106),Z1498,Z1498⟩,⟨(R u46 Z2299 46),(R (R Z5849 u63 63) u127 127),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3337,Z6852,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,(R (R Z7692 u28 28) u104 104),(R u1 Z44 1)⟩,⟨(R u84 Z1008 84),Z4886,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1771,Z5572,Z1771,Z1771⟩,⟨(R u116 Z2590 116),Z6168,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u71 Z331 71),Z3835,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),Z5283,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R Z5666 u106 106),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨Z2828,(R Z6430 u104 104),Z2828,Z2828⟩⟩,⟨⟨Z564,Z4433,Z564,Z564⟩,⟨Z1340,Z5383,Z1340,Z1340⟩,⟨(R u75 Z2222 75),Z5792,(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨(R u121 Z3048 121),Z6620,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4789 u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1559,Z5483,Z1559,Z1559⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5866,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3384,(R Z6995 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z141,Z3663,(R Z7747 u28 28),Z141⟩,⟨Z1049,Z5193,Z1049,Z1049⟩,⟨(R Z1813 u67 67),Z5594,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u116 Z2649 116),(R Z6296 u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z366 71),Z3995,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1206,Z5301,Z1206,Z1206⟩,⟨(R u71 Z2016 71),Z5689,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2874,Z6480,Z2874,Z2874⟩⟩,⟨⟨(R Z620 u14 14),(R Z4584 u106 106),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1423,(R (R Z5407 u63 63) u127 127),Z1423,Z1423⟩,⟨Z2249,Z5812,Z2249,Z2249⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6676 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z883,(R Z4816 u106 106),Z883,Z883⟩,⟨(R Z1605 u127 127),(R (R Z5502 u63 63) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2448 u127 127),Z5984,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3471,(R Z7358 u28 28),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3531,Z7538,(R u1 Z11 1)⟩,⟨Z909,Z4841,Z909,Z909⟩,⟨(R u1 Z1668 1),Z5529,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),Z6040,(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3750,Z7791,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5226,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u116 Z1852 116),Z5626,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2713 116),Z6350,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z460,(R (R Z4309 u63 63) u127 127),Z460,Z460⟩,⟨(R u57 Z1245 57),Z5335,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2100 57),(R Z5759 u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2949 121),(R Z6536 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z705,Z4679,Z705,Z705⟩,⟨Z1461,(R (R Z5442 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2278,Z5833,Z2278,Z2278⟩,⟨Z3319,Z6818,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,Z7617,(R u65 Z32 65)⟩,⟨Z958,Z4870,Z958,Z958⟩,⟨Z1726,Z5559,Z1726,Z1726⟩,⟨(R u121 Z2547 121),Z6100,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3806,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),(R Z5270 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z1899 102),Z5643,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u126 Z2800 126),Z6406,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u75 Z529 75),Z4387,(R u75 Z529 75),(R u75 Z529 75)⟩,⟨Z1296,Z5360,Z1296,Z1296⟩,⟨(R Z2160 u58 58),(R (R (R Z5778 u63 63) u106 106) u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6580,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z777,Z4770,Z777,Z777⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5471 u106 106),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2310,Z5853,Z2310,Z2310⟩,⟨Z3352,Z6859,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,Z7701,(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4890,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1788,(R (R Z5576 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2613,Z6248,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z335 7),Z3858,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),Z5288,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R Z5671 u63 63) u106 106) u127 127),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨Z2837,Z6440,Z2837,Z2837⟩⟩,⟨⟨(R u75 Z574 75),Z4464,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R (R Z1365 u11 11) u28 28),Z5393,(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨Z2226,Z5798,Z2226,Z2226⟩,⟨(R Z3069 u127 127),(R Z6634 u104 104),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z847 65),Z4796,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1580,(R (R Z5487 u63 63) u127 127),Z1580,Z1580⟩,⟨Z2412,(R (R Z5870 u63 63) u127 127),Z2412,Z2412⟩,⟨Z3390,Z7005,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3690,(R Z7753 u28 28),(R Z165 u20 20)⟩,⟨Z1058,Z5199,Z1058,Z1058⟩,⟨(R Z1817 u67 67),(R Z5610 u106 106),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u116 Z2694 116),(R Z6308 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u1 Z395 1),Z4028,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1210,(R (R Z5309 u63 63) u127 127),Z1210,Z1210⟩,⟨(R u71 Z2022 71),Z5694,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2878,(R Z6496 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4620 u63 63) u127 127),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1427,(R (R Z5416 u63 63) u127 127),Z1427,Z1427⟩,⟨Z2253,(R (R Z5816 u63 63) u127 127),Z2253,Z2253⟩,⟨(R u126 Z3200 126),Z6690,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z887 u20 20),Z4821,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5507 u63 63) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2452 u127 127),(R Z5992 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3489,(R (R Z7418 u80 80) u104 104),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3547,Z7579,(R u1 Z15 1)⟩,⟨Z932,Z4847,Z932,Z932⟩,⟨(R u65 Z1694 65),(R Z5544 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),Z6052,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3775,(R Z7808 u104 104),(R (R Z269 u14 14) u38 38)⟩,⟨Z1105,Z5232,Z1105,Z1105⟩,⟨Z1859,Z5630,Z1859,Z1859⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6362 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4331 u106 106),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u57 Z1254 57),(R Z5342 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2123 121),(R Z5765 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2953 121),(R Z6546 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4692 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1481,Z5449,Z1481,Z1481⟩,⟨(R Z2289 u106 106),(R (R Z5837 u63 63) u127 127),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3323,(R Z6841 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3608,(R Z7645 u28 28),(R u1 Z36 1)⟩,⟨(R u84 Z999 84),Z4874,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1739 102),Z5564,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2556,Z6120,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z318 71),Z3824,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R Z5274 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z1905 102),Z5648,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 Z2809 126),Z6414,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u75 (R Z541 u67 67) 75),Z4411,(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5375 u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2210,(R (R (R Z5782 u63 63) u106 106) u127 127),Z2210,Z2210⟩,⟨(R u57 Z3020 57),Z6600,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z782 u14 14),Z4777,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u126 Z1544 126),Z5475,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2336,Z5857,Z2336,Z2336⟩,⟨Z3359,Z6868,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R Z7734 u28 28),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4895,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1792,Z5581,Z1792,Z1792⟩,⟨(R Z2635 u52 52),Z6264,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z339 7),Z3862,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1184,Z5292,Z1184,Z1184⟩,⟨(R u7 Z1986 7),Z5675,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2850 u63 63),(R Z6454 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u75 Z581 75),(R (R Z4509 u63 63) u127 127),(R u75 Z581 75),(R u75 Z581 75)⟩,⟨(R u75 Z1375 75),Z5397,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u75 Z2234 75),Z5802,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6642,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z856 65),Z4805,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1585,Z5491,Z1585,Z1585⟩,⟨(R Z2427 u63 63),Z5958,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3417,(R (R Z7132 u28 28) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3696,(R (R Z7759 u28 28) u104 104),(R u84 Z184 84)⟩,⟨Z1067,Z5208,Z1067,Z1067⟩,⟨Z1822,(R Z5614 u106 106),Z1822,Z1822⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6318 u80 80),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4191,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1220 84),(R Z5317 u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2047,Z5699,Z2047,Z2047⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6506,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4635,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u84 Z1431 84),Z5424,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2257,Z5821,Z2257,Z2257⟩,⟨(R u126 Z3206 126),Z6717,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u84 Z894 84),Z4826,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1641,Z5513,Z1641,Z1641⟩,⟨(R u46 Z2458 46),Z6002,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3500,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,(R Z7591 u28 28),(R u65 Z20 65)⟩,⟨(R Z941 u20 20),(R Z4862 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u65 Z1701 65),(R Z5548 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2522 57),(R Z6062 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u78 Z287 78),Z3782,Z7850,(R u78 Z287 78)⟩,⟨Z1124,Z5243,Z1124,Z1124⟩,⟨Z1871,Z5635,Z1871,Z1871⟩,⟨Z2757,Z6376,Z2757,Z2757⟩⟩,⟨⟨(R u78 Z478 78),Z4344,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1271 121),Z5346,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2131 u106 106),(R Z5770 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2957 121),(R Z6554 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z745 71),Z4711,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1490,(R (R Z5453 u63 63) u127 127),Z1490,Z1490⟩,⟨Z2293,Z5843,Z2293,Z2293⟩,⟨Z3327,(R Z6847 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,Z7656,(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z4882 u63 63) u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u102 Z1757 102),Z5568,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6130 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z324 71),Z3829,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),Z5278,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1923,(R (R Z5652 u63 63) u127 127),Z1923,Z1923⟩,⟨(R u126 Z2816 126),Z6422,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z546,Z4421,Z546,Z546⟩,⟨Z1336,(R Z5379 u106 106),Z1336,Z1336⟩,⟨Z2217,(R Z5786 u106 106),Z2217,Z2217⟩,⟨(R u57 Z3033 57),(R Z6612 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4783 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1554,Z5479,Z1554,Z1554⟩,⟨(R Z2345 u110 110),(R (R Z5861 u63 63) u127 127),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3376,(R Z6961 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z87,Z3651,(R Z7740 u28 28),Z87⟩,⟨Z1038,(R (R Z4900 u63 63) u127 127),Z1038,Z1038⟩,⟨Z1797,(R Z5588 u106 106),Z1797,Z1797⟩,⟨(R u116 Z2644 116),Z6280,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z343 7),Z3868,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1202,Z5296,Z1202,Z1202⟩,⟨(R u7 Z1993 7),Z5680,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2863,Z6468,Z2863,Z2863⟩⟩,⟨⟨(R Z598 u80 80),(R Z4575 u106 106),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R u75 Z1386 75),Z5401,(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2244,Z5807,Z2244,Z2244⟩,⟨(R u116 Z3117 116),(R Z6656 u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z871,Z4810,Z871,Z871⟩,⟨(R Z1601 u127 127),Z5495,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2432,Z5974,Z2432,Z2432⟩,⟨Z3445,(R Z7333 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3713,(R Z7765 u28 28),(R Z189 u67 67)⟩,⟨Z1074,Z5214,Z1074,Z1074⟩,⟨Z1829,Z5618,Z1829,Z1829⟩,⟨(R u116 Z2704 116),(R Z6328 u80 80),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z4223,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u84 Z1225 84),Z5321,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2054 u38 38),(R (R Z5706 u63 63) u127 127),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2913,(R Z6516 u104 104),Z2913,Z2913⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4647 u63 63) u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u84 Z1435 84),(R (R Z5430 u63 63) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2261,Z5825,Z2261,Z2261⟩,⟨(R u126 Z3302 126),(R (R Z6788 u80 80) u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u84 Z901 84),Z4831,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1654,Z5517,Z1654,Z1654⟩,⟨(R u46 Z2465 46),(R Z6010 u104 104),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3506,(R Z7491 u28 28),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3527,(R Z7527 u28 28),(R u1 Z6 1)⟩,⟨(R u84 Z906 84),(R (R Z4837 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1659,Z5525,Z1659,Z1659⟩,⟨(R (R Z2501 u104 104) u110 110),Z6020,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3727,Z7778,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,(R (R Z5221 u63 63) u127 127),Z1082,Z1082⟩,⟨Z1846,Z5623,Z1846,Z1846⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6340 u80 80),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z444,(R Z4275 u106 106),Z444,Z444⟩,⟨(R u57 Z1239 57),Z5331,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),(R Z5756 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2946 57),Z6530,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z4664,(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R u84 Z1440 84),Z5437,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2275,Z5830,Z2275,Z2275⟩,⟨(R Z3315 u127 127),(R Z6808 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,Z7601,(R u65 Z29 65)⟩,⟨(R u84 Z947 84),(R (R (R Z4867 u63 63) u106 106) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1714,Z5555,Z1714,Z1714⟩,⟨(R u121 Z2541 121),(R Z6082 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u102 Z292 102),Z3801,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1129,(R (R Z5257 u63 63) u127 127),Z1129,Z1129⟩,⟨(R Z1895 u38 38),Z5640,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2769,Z6392,Z2769,Z2769⟩⟩,⟨⟨(R u75 Z523 75),(R (R Z4365 u63 63) u127 127),(R u75 Z523 75),(R u75 Z523 75)⟩,⟨(R u121 Z1280 121),(R Z5353 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2149 46),(R Z5775 u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2962 121),(R Z6568 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z764,(R (R Z4732 u63 63) u127 127),Z764,Z764⟩,⟨(R u126 Z1530 126),(R Z5468 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u46 Z2300 46),Z5850,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3339,Z6855,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R Z7693 u28 28),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4887,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1773,Z5573,Z1773,Z1773⟩,⟨Z2596,(R Z6236 u80 80),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z332 71),Z3837,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),(R (R Z5284 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z5668 u106 106),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨Z2829,(R Z6432 u104 104),Z2829,Z2829⟩⟩,⟨⟨(R (R Z569 u11 11) u28 28),Z4435,(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨Z1341,Z5384,Z1341,Z1341⟩,⟨Z2223,Z5794,Z2223,Z2223⟩,⟨(R u121 Z3058 121),Z6628,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z828 1),Z4790,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1565,Z5484,Z1565,Z1565⟩,⟨Z2401,(R (R Z5867 u63 63) u127 127),Z2401,Z2401⟩,⟨Z3385,(R (R Z6996 u28 28) u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3665,(R Z7748 u28 28),(R Z162 u20 20)⟩,⟨Z1051,Z5194,Z1051,Z1051⟩,⟨(R Z1814 u67 67),(R (R Z5597 u63 63) u127 127),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2651,(R Z6298 u80 80),Z2651,Z2651⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z3997,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1207 u20 20),(R (R Z5302 u63 63) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2018 71),Z5690,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2875 u127 127),Z6484,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4585 u63 63) u106 106) u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1424,(R (R Z5411 u63 63) u127 127),Z1424,Z1424⟩,⟨Z2250,(R (R Z5813 u63 63) u127 127),Z2250,Z2250⟩,⟨(R u126 Z3195 126),(R Z6678 u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z884,Z4817,Z884,Z884⟩,⟨Z1606,Z5503,Z1606,Z1606⟩,⟨Z2449,Z5986,Z2449,Z2449⟩,⟨Z3472,Z7379,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3534,Z7545,(R u1 Z12 1)⟩,⟨Z910,Z4842,Z910,Z910⟩,⟨(R u1 Z1672 1),(R (R Z5531 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),(R Z6044 u80 80),(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3754,Z7793,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5227,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1853,Z5627,Z1853,Z1853⟩,⟨Z2719,Z6352,Z2719,Z2719⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4311 u63 63) u127 127),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u57 Z1248 57),Z5337,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2102 57),(R (R (R Z5760 u63 63) u106 106) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2950 121),(R Z6538 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4683,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5444 u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2285,(R (R Z5834 u63 63) u127 127),Z2285,Z2285⟩,⟨Z3320,Z6830,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3591,Z7622,(R u65 Z33 65)⟩,⟨(R Z969 u67 67),Z4871,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1732,Z5560,Z1732,Z1732⟩,⟨(R u121 Z2548 121),Z6108,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3809,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R Z5271 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z1900 102),Z5644,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u126 Z2803 126),Z6408,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u75 Z535 75),Z4391,(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5362 u63 63) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2189,(R Z5779 u106 106),Z2189,Z2189⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6582 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z779 u14 14),Z4772,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u126 Z1539 126),(R (R (R Z5472 u63 63) u106 106) u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2321 u61 61),Z5854,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3353,Z6862,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,Z7704,(R u65 Z65 65)⟩,⟨(R u84 Z1013 84),Z4891,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1789,Z5577,Z1789,Z1789⟩,⟨Z2625,Z6252,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z336 7),Z3859,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),Z5289,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1977,Z5672,Z1977,Z1977⟩,⟨Z2838,Z6446,Z2838,Z2838⟩⟩,⟨⟨(R u75 Z575 75),(R (R Z4467 u63 63) u127 127),(R u75 Z575 75),(R u75 Z575 75)⟩,⟨(R u75 Z1370 75),Z5394,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R u75 Z2228 75),Z5799,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3071,(R Z6636 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4798 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1581,Z5488,Z1581,Z1581⟩,⟨Z2423,(R (R Z5871 u63 63) u127 127),Z2423,Z2423⟩,⟨Z3412,Z7018,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3691,(R (R Z7754 u28 28) u104 104),(R Z166 u20 20)⟩,⟨Z1060,Z5201,Z1060,Z1060⟩,⟨Z1818,(R Z5611 u106 106),Z1818,Z1818⟩,⟨(R u116 Z2695 116),(R (R Z6310 u28 28) u80 80),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u1 Z396 1),Z4035,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1213 84),Z5310,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2023 71),Z5696,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2888,Z6498,Z2888,Z2888⟩⟩,⟨⟨(R u78 Z629 78),Z4627,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u84 Z1428 84),(R (R Z5417 u63 63) u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2254,Z5817,Z2254,Z2254⟩,⟨(R u126 Z3201 126),Z6692,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z888 u20 20),Z4822,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5508 u63 63) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2453 u127 127),Z5994,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3491,(R (R Z7445 u28 28) u80 80),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3548,(R Z7588 u28 28),(R u1 Z16 1)⟩,⟨Z935,(R (R Z4848 u63 63) u127 127),Z935,Z935⟩,⟨(R u65 Z1695 65),(R Z5545 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2515 57),Z6056,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R Z270 u38 38),Z3776,Z7814,(R Z270 u38 38)⟩,⟨Z1108,(R (R Z5234 u63 63) u127 127),Z1108,Z1108⟩,⟨(R u116 Z1860 116),(R (R Z5631 u63 63) u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6368,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z469,(R Z4332 u106 106),Z469,Z469⟩,⟨(R u121 Z1265 121),Z5343,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2125 121),(R (R (R Z5767 u63 63) u106 106) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2954 121),(R Z6548 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4693,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1484,Z5450,Z1484,Z1484⟩,⟨(R Z2290 u106 106),Z5839,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3324,(R Z6842 u28 28),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3610,(R (R Z7647 u28 28) u104 104),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z4875 u63 63) u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u102 Z1744 102),(R (R Z5565 u63 63) u127 127),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2560,Z6124,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z320 71),Z3826,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R Z5275 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1908,(R (R Z5649 u63 63) u127 127),Z1908,Z1908⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6416,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u75 (R Z543 u67 67) 75),(R (R Z4417 u63 63) u127 127),(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨Z1317,(R Z5376 u106 106),Z1317,Z1317⟩,⟨(R Z2212 u11 11),(R Z5783 u106 106),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R u57 Z3021 57),Z6602,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z783,Z4778,Z783,Z783⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5476,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2339,Z5858,Z2339,Z2339⟩,⟨Z3372,Z6873,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3645,(R Z7735 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z1017 84),Z4896,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1793,(R (R Z5583 u63 63) u127 127),Z1793,Z1793⟩,⟨(R Z2637 u52 52),Z6268,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z340 7),Z3863,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1191,Z5293,Z1191,Z1191⟩,⟨(R u7 Z1987 7),Z5676,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2851 u63 63),(R Z6456 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u75 Z582 75),(R (R Z4511 u63 63) u127 127),(R u75 Z582 75),(R u75 Z582 75)⟩,⟨(R u75 Z1379 75),Z5398,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2236,Z5803,Z2236,Z2236⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6644,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z859,Z4806,Z859,Z859⟩,⟨Z1590,Z5492,Z1590,Z1590⟩,⟨Z2428,Z5968,Z2428,Z2428⟩,⟨Z3437,(R Z7133 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z185,Z3699,(R (R Z7760 u28 28) u104 104),Z185⟩,⟨Z1070,Z5210,Z1070,Z1070⟩,⟨Z1823,(R Z5615 u106 106),Z1823,Z1823⟩,⟨(R u116 Z2700 116),(R Z6322 u80 80),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4192,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1221 84),Z5318,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2049,(R (R Z5701 u63 63) u127 127),Z2049,Z2049⟩,⟨(R u116 Z2905 116),Z6508,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z641,Z4639,Z641,Z641⟩,⟨Z1432,Z5425,Z1432,Z1432⟩,⟨Z2258,(R (R Z5822 u63 63) u127 127),Z2258,Z2258⟩,⟨(R u126 Z3208 126),Z6719,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z895,(R Z4828 u106 106),Z895,Z895⟩,⟨Z1643,Z5514,Z1643,Z1643⟩,⟨Z2459,Z6004,Z2459,Z2459⟩,⟨Z3501,(R (R Z7449 u28 28) u80 80),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R (R Z7592 u28 28) u104 104),(R u65 Z21 65)⟩,⟨(R Z942 u20 20),(R Z4863 u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1703 65),(R Z5549 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2524 57),Z6068,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z3783,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1125,(R (R Z5246 u63 63) u127 127),Z1125,Z1125⟩,⟨Z1885,Z5636,Z1885,Z1885⟩,⟨Z2761,Z6380,Z2761,Z2761⟩⟩,⟨⟨Z480,Z4345,Z480,Z480⟩,⟨(R u121 Z1274 121),Z5347,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u46 Z2141 46),(R Z5771 u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z2958 121),(R Z6556 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4716,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1495,(R Z5464 u106 106),Z1495,Z1495⟩,⟨(R Z2294 u106 106),(R (R Z5846 u63 63) u127 127),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3328,Z6848,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,Z7682,(R u1 Z41 1)⟩,⟨(R u84 Z1004 84),Z4883,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1762 u106 106),Z5569,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6132 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z325 71),Z3830,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),Z5279,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z1957 102),(R Z5663 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6424,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z557,Z4423,Z557,Z557⟩,⟨Z1337,(R Z5380 u106 106),Z1337,Z1337⟩,⟨(R u75 Z2219 75),(R (R (R Z5787 u63 63) u106 106) u127 127),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R u57 Z3034 57),Z6614,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4784,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1555,(R (R Z5480 u63 63) u127 127),Z1555,Z1555⟩,⟨(R Z2346 u110 110),(R (R Z5862 u63 63) u127 127),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3378,(R Z6972 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3656,(R Z7741 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,Z4901,Z1044,Z1044⟩,⟨Z1799,Z5589,Z1799,Z1799⟩,⟨(R u116 Z2645 116),Z6284,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z344 7),Z3875,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1203 u20 20),(R (R Z5297 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1995 7),Z5681,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2864,Z6472,Z2864,Z2864⟩⟩,⟨⟨Z599,(R Z4576 u106 106),Z599,Z599⟩,⟨Z1389,(R (R Z5402 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2245,Z5809,Z2245,Z2245⟩,⟨Z3120,Z6664,Z3120,Z3120⟩⟩,⟨⟨Z873,Z4811,Z873,Z873⟩,⟨(R Z1602 u127 127),Z5496,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2434,Z5978,Z2434,Z2434⟩,⟨Z3446,(R Z7355 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z194,Z3716,Z7769,Z194⟩,⟨Z1075,Z5215,Z1075,Z1075⟩,⟨Z1831,Z5619,Z1831,Z1831⟩,⟨(R u116 (R u84 Z2705 84) 116),(R (R Z6330 u80 80) u104 104),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4239,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1226 84),Z5324,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2055,(R (R Z5707 u63 63) u127 127),Z2055,Z2055⟩,⟨(R Z2928 u104 104),Z6518,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4648 u63 63) u127 127),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1436,Z5431,Z1436,Z1436⟩,⟨Z2262,Z5826,Z2262,Z2262⟩,⟨(R u126 Z3303 126),Z6794,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u84 Z902 84),Z4832,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1655 u80 80),Z5518,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u46 Z2467 46),(R Z6012 u104 104),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3517,Z7500,Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41441 ok41441)
