import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s39411 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408215) (lf 7453376393276635529224) (lf 90117)) (node (lf 15235080355) (lf 131950455947336) (lf 8191327257303536304202) (lf 15235080355)) (node (lf 116561924366468) (lf 1035913684658733084) (lf 116561924366468) (lf 116561924366468)) (node (lf 15504007331) (lf 1080963973643829302) (lf 15504007331) (lf 15504007331))) (node (node (lf 756688309476966532) (lf 92369177477131) (lf 7453340366678639755276) (lf 756688309476966532)) (node (lf 10994520702001000833034) (lf 1035951066443415563) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14027432133) (lf 123156577386568) (lf 14027432133) (lf 14027432133)) (node (lf 15168258218) (lf 918839882200711232) (lf 15168258218) (lf 15168258218))) (node (node (lf 10134659219) (lf 105564391694400) (lf 8560036930209727168534) (lf 10134659219)) (node (lf 132504104607889) (lf 819738699897421848) (lf 132504104607889) (lf 132504104607889)) (node (lf 1531272257522515988) (lf 8043645201829859950636) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023639) (lf 131949851967560) (lf 2023639) (lf 2023639))) (node (node (lf 10268876937) (lf 100064618414134) (lf 7674728331454972461094) (lf 10268876937)) (node (lf 1414164371814629402) (lf 819747501627588636) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1794139) (lf 1008905279020531764) (lf 1794139) (lf 1794139)) (node (lf 3195179) (lf 1080987064327864416) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204359) (lf 3408225) (lf 5534689831825006821388) (lf 1204359)) (node (lf 99517145063557) (lf 1080976068271767563) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486466157489704943750) (lf 819754099502661684) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 65427854647335) (lf 954863185017077814) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 112711552868493) (lf 963853888912556043) (lf 7305586274501646270484) (lf 112711552868493)) (node (lf 96768634470564) (lf 1080990363735162982) (lf 96768634470564) (lf 96768634470564)) (node (lf 14027448519) (lf 116559507652692) (lf 14027448519) (lf 14027448519)) (node (lf 13503584176538181550126) (lf 8486457142587358347328) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 46732801122309) (lf 11275395198) (lf 8191237156723686408214) (lf 46732801122309)) (node (lf 12550856883) (lf 8043645190834743672856) (lf 12550856883) (lf 12550856883)) (node (lf 52232641470535) (lf 954857685714108460) (lf 52232641470535) (lf 52232641470535)) (node (lf 14093884494345342271550) (lf 112158642569292) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 981870491076804746) (lf 1080963975187660854) (lf 7305793452179133595690) (lf 981870491076804746)) (node (lf 69823216705591) (lf 810733699665920028) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843419) (lf 954862083760619572) (lf 1843419) (lf 1843419)) (node (lf 3227961) (lf 7010429355525432049672) (lf 3227961) (lf 3227961)))) (node (node (node (lf 4630618117) (lf 3228009) (lf 6272568601973985820684) (lf 4630618117)) (node (lf 96218610196643) (lf 1080980468130512980) (lf 96218610196643) (lf 96218610196643)) (node (lf 57729259970569) (lf 918834390816620598) (lf 57729259970569) (lf 57729259970569)) (node (lf 135805726941383) (lf 1035927976699265078) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187979) (lf 810733704162213916) (lf 8191120062033862934548) (lf 1187979)) (node (lf 11879702695) (lf 810740302104395800) (lf 11879702695) (lf 11879702695)) (node (lf 101553901283135817486237712) (lf 1035951070872649824) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129454063665) (lf 1008911878103760960) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7822230220957885309060) (lf 981879282806915083) (lf 8191102050933888303130) (lf 7822230220957885309060)) (node (lf 4228309043) (lf 918817893578801176) (lf 4228309043) (lf 4228309043)) (node (lf 122609976631447) (lf 1080958476085919788) (lf 122609976631447) (lf 122609976631447)) (node (lf 3211535) (lf 8855473099850629562452) (lf 3211535) (lf 3211535))) (node (node (lf 2080595991) (lf 102263037575179) (lf 8560172060188781084734) (lf 2080595991)) (node (lf 1581121) (lf 8264979100320919928860) (lf 1581121) (lf 1581121)) (node (lf 69825498701911) (lf 8486511179185817124916) (lf 69825498701911) (lf 69825498701911)) (node (lf 3506497) (lf 7453178234893030866952) (lf 3506497) (lf 3506497)))) (node (node (node (lf 319495) (lf 3252619) (lf 7969732107153134878732) (lf 319495)) (node (lf 97318121824393) (lf 117656200593419) (lf 97318121824393) (lf 97318121824393)) (node (lf 14698520779) (lf 1080966176425508922) (lf 14698520779) (lf 14698520779)) (node (lf 13282160193960349040712) (lf 8486421110491804434490) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5436219409) (lf 85768618082315) (lf 8191291198819703324692) (lf 5436219409)) (node (lf 11216124835161333678096) (lf 7822194189957278826520) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6107603027) (lf 8486313016404165951532) (lf 6107603027) (lf 6107603027)) (node (lf 1666396739890462770) (lf 1008923970718318664) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7896026202252887867526) (lf 963869282075574283) (lf 7969876235535350530084) (lf 7896026202252887867526)) (node (lf 1107989974220161174) (lf 981868288362102808) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287348809) (lf 7527109350565335220276) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326235) (lf 1035945570495938646) (lf 3326235) (lf 3326235))) (node (node (lf 105563586494608) (lf 1080969471201902603) (lf 8560226106682844512324) (lf 105563586494608)) (node (lf 15235342531) (lf 8043744272225569259548) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457315920) (lf 864791188845625398) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244363) (lf 7305676339897124077576) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 155659) (lf 3277145) (lf 8560181037701221892104) (lf 155659)) (node (lf 1351717) (lf 954875276826345483) (lf 8781650092559614853200) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 837764099965665324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778806309) (lf 8043699250522946633782) (lf 6778806309) (lf 6778806309))) (node (node (lf 221195) (lf 810731505138958360) (lf 7969876222341210996748) (lf 221195)) (node (lf 12550758563) (lf 123153758814219) (lf 12550758563) (lf 12550758563)) (node (lf 1695823) (lf 11275321416) (lf 1695823) (lf 1695823)) (node (lf 925741) (lf 1035933474257174592) (lf 925741) (lf 925741))) (node (node (lf 10403111059) (lf 116559507972180) (lf 8191147084731138834454) (lf 10403111059)) (node (lf 8855301943827497320592) (lf 8043600154838469885976) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14564368595) (lf 94564711465004) (lf 14564368595) (lf 14564368595)) (node (lf 16577650871) (lf 954875279644983372) (lf 16577650871) (lf 16577650871))) (node (node (lf 972861642219094152) (lf 954863185621057590) (lf 7969885243834116915238) (lf 972861642219094152)) (node (lf 105015911211163) (lf 963862689703706652) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224209946) (lf 98964502806580) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326251) (lf 1080990362862747750) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335435) (lf 3539297) (lf 6272559594774731063308) (lf 1335435)) (node (lf 774711505958748292) (lf 963886874261880843) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 40136939708425) (lf 918833291304992820) (lf 40136939708425) (lf 40136939708425)) (node (lf 108203214782563847118569510) (lf 8486466144289054965814) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 6346382602072256233604) (lf 1008889885857349643) (lf 8191048004439824875540) (lf 6346382602072256233604)) (node (lf 1433647) (lf 131949851967499) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 981902377785966678) (lf 14966972619) (lf 14966972619)) (node (lf 132507192058031) (lf 963875880085143616) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136283283) (lf 819749699509993516) (lf 8191246163922941165590) (lf 117110136283283)) (node (lf 12550824083) (lf 8855301930079440338968) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 8043744281021662281772) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260675) (lf 963886875201421396) (lf 3260675) (lf 3260675))) (node (node (lf 15944730714125) (lf 100064014286859) (lf 8191291210914331230250) (lf 15944730714125)) (node (lf 96114251527134608856825886) (lf 810733701544968220) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1843413) (lf 8043744285419708792884) (lf 1843413) (lf 1843413)) (node (lf 3391803) (lf 7969660047360073564168) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074084997) (lf 3244399) (lf 7453160222693544607756) (lf 11074084997)) (node (lf 127005338443943) (lf 981902372551442443) (lf 127005338443943) (lf 127005338443943)) (node (lf 57730333745161) (lf 1008906383364194358) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266394310) (lf 1035927978309894198) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1433739) (lf 85770967253020) (lf 8781442893991406600212) (lf 1433739)) (node (lf 12819226795) (lf 92369177870360) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353743) (lf 131952670539876) (lf 132506252353743) (lf 132506252353743)) (node (lf 132506789224625) (lf 8855473088855513284672) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 47832447000599) (lf 94567328940076) (lf 7969885237237047148570) (lf 47832447000599)) (node (lf 3691307031) (lf 8043735262827291246616) (lf 3691307031) (lf 3691307031)) (node (lf 135804653068439) (lf 7084369478396991160372) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326223) (lf 981902373222563926) (lf 3326223) (lf 3326223))) (node (node (lf 6375596055) (lf 954868679756480523) (lf 8191246185913173721150) (lf 6375596055)) (node (lf 12953567408) (lf 954848888547246108) (lf 12953567408) (lf 12953567408)) (node (lf 105785658228184424664121374) (lf 1080962874132430900) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227973) (lf 7305649318299359805448) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1368199) (lf 3416479) (lf 8191102043237306908684) (lf 1368199)) (node (lf 128104984289445) (lf 119853479051275) (lf 128104984289445) (lf 128104984289445)) (node (lf 8043708269824413548682) (lf 954868685393788992) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175145191) (lf 954865384040333370) (lf 16175145191) (lf 16175145191))) (node (node (lf 14026940557) (lf 85770967695388) (lf 8191048005539336503318) (lf 14026940557)) (node (lf 106114751783081) (lf 810731500642664472) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430150867) (lf 7527091331768779194412) (lf 14430150867) (lf 14430150867)) (node (lf 1859795) (lf 117656200593480) (lf 1859795) (lf 1859795))) (node (node (lf 1677910037) (lf 98962757812235) (lf 8191246171619522560036) (lf 1677910037)) (node (lf 4362526773) (lf 1008889886126374936) (lf 4362526773) (lf 4362526773)) (node (lf 53332287332377) (lf 7527136372163099492404) (lf 53332287332377) (lf 53332287332377)) (node (lf 3490077) (lf 8855446081551400173658) (lf 3490077) (lf 3490077))) (node (node (lf 123158188458128) (lf 116557292929096) (lf 8560289157077627813956) (lf 123158188458128)) (node (lf 1613893) (lf 8855401011470265925660) (lf 1613893) (lf 1613893)) (node (lf 15101321433) (lf 8265006136212335362102) (lf 15101321433) (lf 15101321433)) (node (lf 3457357) (lf 7231979435594699227144) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548883) (lf 3473755) (lf 7969930263337716285448) (lf 548883)) (node (lf 10773132750418740527108) (lf 981896874993221643) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 118211393151171) (lf 954857690277511212) (lf 118211393151171) (lf 118211393151171)) (node (lf 13134550210374361710628) (lf 8855355989767643299894) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1269899) (lf 864774695634010123) (lf 8191246158425383026700) (lf 1269899)) (node (lf 26941055131661) (lf 126453166162020) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 1008918477992099916) (lf 7449747535) (lf 7449747535)) (node (lf 1957999) (lf 7896125303430559924288) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 123156577738848) (lf 7969849206241004863510) (lf 14161240211)) (node (lf 3691421747) (lf 8855256894083166552088) (lf 3691421747) (lf 3691421747)) (node (lf 14564368533) (lf 7896125292435443646508) (lf 14564368533) (lf 14564368533)) (node (lf 2015448) (lf 963882478899740748) (lf 2015448) (lf 2015448))) (node (node (lf 85231410240267290920763402) (lf 981884783653765174) (lf 8191291208715307974694) (lf 85231410240267290920763402)) (node (lf 104466155389082) (lf 1035920283741765660) (lf 104466155389082) (lf 104466155389082)) (node (lf 14967070875) (lf 8265060178308352278580) (lf 14967070875) (lf 14967070875)) (node (lf 3309873) (lf 6272523563778688778248) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597603) (lf 3506533) (lf 7305577262904345001996) (lf 1597603)) (node (lf 1368103) (lf 1008922873824018516) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 1008905283852566580) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407277777095) (lf 981884781036519478) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 253969) (lf 1035911484024225803) (lf 7305649324896429572116) (lf 253969)) (node (lf 7449485359) (lf 7895909108658213191704) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 1080981569588297814) (lf 16040845519) (lf 16040845519)) (node (lf 1974385) (lf 8265123235300205346880) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626117) (lf 94562832187403) (lf 8191291199919214952470) (lf 99516339626117)) (node (lf 3557187605) (lf 963853888912949272) (lf 3557187605) (lf 3557187605)) (node (lf 119311441748167) (lf 963864886713696300) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178761) (lf 981901273710936148) (lf 3178761) (lf 3178761))) (node (node (lf 156132597465100) (lf 954865381221548043) (lf 7969876242132420296752) (lf 156132597465100)) (node (lf 106115691405487) (lf 7084369465202851627036) (lf 106115691405487) (lf 106115691405487)) (node (lf 1745053) (lf 8855401024664405458996) (lf 1745053) (lf 1745053)) (node (lf 3162431) (lf 7231799291609604079624) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13221601413) (lf 3342703) (lf 6125012663782550487052) (lf 13221601413)) (node (lf 6715398561535624495238) (lf 1008923973604081750) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99135754527527676485861384) (lf 100066833449014) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9076870068535266164902) (lf 7896071256936496496698) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695919) (lf 954848888546885643) (lf 7674728321559367811092) (lf 1695919)) (node (lf 16040583343) (lf 981877087944785944) (lf 16040583343) (lf 16040583343)) (node (lf 1080987069898670284) (lf 6715425585324827770924) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1085498367650955440) (lf 981896874993221704) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 84023517546408279848181766) (lf 864790088797028363) (lf 8781650062872800903194) (lf 84023517546408279848181766)) (node (lf 105015642841239) (lf 954846692342661144) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571222) (lf 7896026217641687826484) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211543) (lf 1008923970986836054) (lf 3211543) (lf 3211543))) (node (node (lf 15100780697) (lf 1008911878707740736) (lf 8191327250706466537534) (lf 15100780697)) (node (lf 5033746499) (lf 1080949679992668188) (lf 5033746499) (lf 5033746499)) (node (lf 123160269373654) (lf 1080962875072053300) (lf 123160269373654) (lf 123160269373654)) (node (lf 3260743) (lf 7010510420318724866056) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9739988966106397196292) (lf 3441023) (lf 7453250294686092181516) (lf 9739988966106397196292)) (node (lf 1044931881915957412) (lf 1080983766665396314) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 44535388921869) (lf 105564391374912) (lf 44535388921869) (lf 44535388921869)) (node (lf 131957033582760) (lf 1008908577824047162) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1450129) (lf 94569275416620) (lf 7010501420816051503126) (lf 1450129)) (node (lf 97318390276241) (lf 8043591147639215128600) (lf 97318390276241) (lf 97318390276241)) (node (lf 14430134467) (lf 8264961094718503436332) (lf 14430134467) (lf 14430134467)) (node (lf 2023543) (lf 119855223881800) (lf 2023543) (lf 2023543))) (node (node (lf 1677893641) (lf 1080962875676033076) (lf 8781650068370359042084) (lf 1677893641)) (node (lf 1405158271735988248) (lf 1035911484024848408) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 12691792317210438467608) (lf 864790091213045812) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3309861) (lf 8855473103149164445786) (lf 3309861) (lf 3309861))) (node (node (lf 2886000675) (lf 119852807815179) (lf 8191291226307494019142) (lf 2886000675)) (node (lf 55531042054213) (lf 1008892085149630492) (lf 55531042054213) (lf 55531042054213)) (node (lf 1843409) (lf 864791192469504054) (lf 1843409) (lf 1843409)) (node (lf 3342673) (lf 8781505937789120135176) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138821) (lf 3293535) (lf 8560262102494514708488) (lf 1138821)) (node (lf 99517145063587) (lf 112156897542155) (lf 99517145063587) (lf 99517145063587)) (node (lf 963883583311200390) (lf 94569275097132) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 57731273252903) (lf 8265096208204882935862) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 42334217805837) (lf 954846692946640920) (lf 8191327223218675843084) (lf 42334217805837)) (node (lf 97318390292645) (lf 9060728932) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 112161461354572) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574767) (lf 7896161332227578953792) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 29139004497941) (lf 126455112589414) (lf 7305793441184017317910) (lf 29139004497941)) (node (lf 12282405043) (lf 837753102030815256) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 8855355984270085161004) (lf 1761367) (lf 1761367)) (node (lf 1720444884563640414) (lf 8486511192379956658252) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 120407060603027) (lf 100062269456395) (lf 8560289140584953397286) (lf 120407060603027)) (node (lf 35738356244535) (lf 7822194192156302082076) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066907) (lf 918833288486420532) (lf 122610245066907) (lf 122610245066907)) (node (lf 3506485) (lf 7674476113383164837896) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1409359877) (lf 3424615) (lf 8191020978444014092300) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 116557561495636) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874309) (lf 98967321821236) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608413863) (lf 1008906378800791606) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 385055) (lf 83572212875288) (lf 7010510426915794632724) (lf 385055)) (node (lf 4228243495) (lf 8486204919017992585240) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192781) (lf 1035947772337766490) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 981890280339488832) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7822122132367603810436) (lf 954857684640038923) (lf 8781623039076013375510) (lf 7822122132367603810436)) (node (lf 12148162708) (lf 1080947480969412632) (lf 12148162708) (lf 12148162708)) (node (lf 135804250415303) (lf 1008900881242652716) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293449) (lf 8855446078252865290324) (lf 3293449) (lf 3293449))) (node (node (lf 10537312397) (lf 102263910334522) (lf 8781650074967428808752) (lf 10537312397)) (node (lf 105565935583414) (lf 819740900799725596) (lf 105565935583414) (lf 105565935583414)) (node (lf 53332690034775) (lf 8486484157588052852788) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326271) (lf 8191029983444245594120) (lf 3326271) (lf 3326271)))) (node (node (node (lf 7231862348606289805445) (lf 3424627) (lf 7453178237092054122508) (lf 7231862348606289805445)) (node (lf 8486322024707295297670) (lf 1035945568885194763) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175256455500821782538) (lf 963872586113663034) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 57731273498697) (lf 918836583665827898) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3288473613) (lf 963856091493089308) (lf 7969885233938512265236) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 1080956279747117080) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1080987069898670224) (lf 7896017206044386557996) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974899) (lf 116554944118856) (lf 974899) (lf 974899))) (node (node (lf 118209782161559) (lf 954862086109429812) (lf 7969786163542802956324) (lf 118209782161559)) (node (lf 135802505322647) (lf 8486466127796380549144) (lf 135802505322647) (lf 135802505322647)) (node (lf 1777753) (lf 8486322028001467220020) (lf 1777753) (lf 1777753)) (node (lf 3326231) (lf 1035945568885309526) (lf 3326231) (lf 3326231))) (node (node (lf 12953264273) (lf 105562445217856) (lf 8560181070686570725444) (lf 12953264273)) (node (lf 14161584323) (lf 954848889621086236) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 8264979114614571089974) (lf 1843297) (lf 1843297)) (node (lf 3457353) (lf 7969741112153366380552) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9740205143287027277830) (lf 702645113813434392) (lf 8781415867995595816972) (lf 9740205143287027277830)) (node (lf 1044931881915941000) (lf 123154362826848) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 114912724082885) (lf 112161460944968) (lf 114912724082885) (lf 114912724082885)) (node (lf 15235375275) (lf 1080966172667314234) (lf 15235375275) (lf 15235375275))) (node (node (lf 1543675923) (lf 100066832859147) (lf 7231871356900223533078) (lf 1543675923)) (node (lf 132503030833297) (lf 8855247886883911794712) (lf 132503030833297) (lf 132503030833297)) (node (lf 1744981) (lf 837764095402262572) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 126450683117640) (lf 7986798679) (lf 7986798679))) (node (node (lf 119307280507029) (lf 98964502642699) (lf 8191210143922015158310) (lf 119307280507029)) (node (lf 171528109326360) (lf 1035911485635477528) (lf 171528109326360) (lf 171528109326360)) (node (lf 15101272277) (lf 918833285130944564) (lf 15101272277) (lf 15101272277)) (node (lf 3260711) (lf 1080987063388242016) (lf 3260711) (lf 3260711))) (node (node (lf 12013838499) (lf 9060515912) (lf 8781623065464292442182) (lf 12013838499)) (node (lf 954875284410613892) (lf 1035913683048103964) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6913024067) (lf 981884780365283382) (lf 6913024067) (lf 6913024067)) (node (lf 3473749) (lf 7969876220142187741192) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 7674737322161552801800) (lf 155653)) (node (lf 12013887651) (lf 131950724382792) (lf 8191327260602071187536) (lf 12013887651)) (node (lf 1630279) (lf 1080949680932519964) (lf 1630279) (lf 1630279)) (node (lf 1859779) (lf 100064014434358) (lf 1859779) (lf 1859779))) (node (node (lf 756688309946753158) (lf 92369178419224) (lf 8191210129628363997196) (lf 756688309946753158)) (node (lf 10994520702000933650442) (lf 1080987064931844192) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14027432077) (lf 11275108424) (lf 14027432077) (lf 14027432077)) (node (lf 130857051963562) (lf 954868679756546112) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10403094675) (lf 11275395144) (lf 8781397859094644441110) (lf 10403094675)) (node (lf 7084346957107568115856) (lf 7527091320773662916632) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12544182333624451366932) (lf 864785693166534700) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023607) (lf 954875277900152908) (lf 2023607) (lf 2023607))) (node (node (lf 14563877013) (lf 100060390408203) (lf 7969876236634862157862) (lf 14563877013)) (node (lf 1414164371814563866) (lf 92369446305820) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 52232909840411) (lf 98962757976116) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244331) (lf 1080990361923141732) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335431) (lf 3440993) (lf 5682263784414951669772) (lf 1335431)) (node (lf 99517413499013) (lf 112159246762060) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 837768498012176436) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118798918) (lf 8043744286519220420662) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 95118293049477) (lf 981868290710913048) (lf 7674521155976508391444) (lf 95118293049477)) (node (lf 96768634470540) (lf 126452897923174) (lf 96768634470540) (lf 96768634470540)) (node (lf 14966989007) (lf 1035944473802883156) (lf 14966989007) (lf 14966989007)) (node (lf 16175194343) (lf 8855392024062220468288) (lf 16175194343) (lf 16175194343))) (node (node (lf 83417800140907063963435012) (lf 11275321355) (lf 8781532967083465801750) (lf 83417800140907063963435012)) (node (lf 12282388643) (lf 8265006119719660945432) (lf 12282388643) (lf 12282388643)) (node (lf 52232641470487) (lf 8486457131592242069548) (lf 52232641470487) (lf 52232641470487)) (node (lf 3162371) (lf 8855473095452583051340) (lf 3162371) (lf 3162371))) (node (node (lf 981886983818403978) (lf 1080963973643681803) (lf 7969876238833885413418) (lf 981886983818403978)) (node (lf 69823216705567) (lf 7896017197248293535772) (lf 69823216705567) (lf 69823216705567)) (node (lf 1794261) (lf 8486457135990288580660) (lf 1794261) (lf 1794261)) (node (lf 3277113) (lf 7231790284410349322248) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630814725) (lf 3309929) (lf 6493929530858903093260) (lf 4630814725)) (node (lf 100616656707747) (lf 116557293273172) (lf 100616656707747) (lf 100616656707747)) (node (lf 57730333810761) (lf 954863187835650102) (lf 57730333810761) (lf 57730333810761)) (node (lf 135805726941351) (lf 1080963973644058678) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187975) (lf 819740897712504843) (lf 7674638249566820237332) (lf 1187975)) (node (lf 12819243183) (lf 819747501359153176) (lf 12819243183) (lf 12819243183)) (node (lf 101553901350691461298487312) (lf 1080987067146436704) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507192074449) (lf 1035933474257403968) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1237015) (lf 981879286095626284) (lf 8191147086930162090010) (lf 1237015)) (node (lf 3691405351) (lf 8486421091800106762264) (lf 3691405351) (lf 3691405351)) (node (lf 118211661586583) (lf 94566456524844) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244303) (lf 1035944470984310868) (lf 3244303) (lf 3244303))) (node (node (lf 4228112411) (lf 105562176553024) (lf 8781532989073698357310) (lf 4228112411)) (node (lf 4362592305) (lf 864776895194464284) (lf 4362592305) (lf 4362592305)) (node (lf 53332690001951) (lf 8855446060660679245876) (lf 53332690001951) (lf 53332690001951)) (node (lf 3547567) (lf 7969687068957837836296) (lf 3547567) (lf 3547567)))) (node (node (node (lf 581639) (lf 3449251) (lf 7010510422517748121612) (lf 581639)) (node (lf 128104984289447) (lf 117657073336406) (lf 128104984289447) (lf 128104984289447)) (node (lf 13893198019) (lf 102265856704570) (lf 13893198019) (lf 13893198019)) (node (lf 1621353597059760200) (lf 8855355991966666555450) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9731940489) (lf 85771235917852) (lf 8781587009179482718228) (lf 9731940489)) (node (lf 97318524526761) (lf 8043555118842196099096) (lf 97318524526761) (lf 97318524526761)) (node (lf 5704933443) (lf 8855247897879028072492) (lf 5704933443) (lf 5704933443)) (node (lf 2023651) (lf 117654455763016) (lf 2023651) (lf 2023651))) (node (node (lf 963870386017198214) (lf 981883680853491723) (lf 8191237164420267802660) (lf 963870386017198214)) (node (lf 1107986125593821334) (lf 8486484142194890063896) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287348761) (lf 8264979113515059462196) (lf 53332287348761) (lf 53332287348761)) (node (lf 3375389) (lf 1080981566769725526) (lf 3375389) (lf 3375389))) (node (node (lf 123155772539024) (lf 105562176995392) (lf 8191327254005001420868) (lf 123155772539024)) (node (lf 14161633475) (lf 8265105201110486532124) (lf 14161633475) (lf 14161633475)) (node (lf 193520556769360) (lf 7527136373262611120182) (lf 193520556769360) (lf 193520556769360)) (node (lf 3293515) (lf 7010555456314998652936) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 286731) (lf 3359067) (lf 8781541966586139164680) (lf 286731)) (node (lf 55528894275619) (lf 963882479503720524) (lf 8781650096957661364312) (lf 55528894275619)) (node (lf 98531217821732469624815622) (lf 864785697729937452) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 8265060179407863906358) (lf 7047258181) (lf 7047258181))) (node (node (lf 352267) (lf 819738704125280280) (lf 7453376395475658784780) (lf 352267)) (node (lf 6862972516324592599178) (lf 123154631475296) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465227) (lf 954875282463555660) (lf 5436465227) (lf 5436465227)) (node (lf 827469) (lf 1080969471201968192) (lf 827469) (lf 827469))) (node (node (lf 12013723795) (lf 117659019567190) (lf 7231979443291280621590) (lf 12013723795)) (node (lf 8855301943827497287824) (lf 8264961083723387158552) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 119311307530389) (lf 1035922479140896812) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577798361) (lf 963882477154910284) (lf 16577798361) (lf 16577798361))) (node (node (lf 1269787) (lf 954863185889493046) (lf 8191246172719034187814) (lf 1269787)) (node (lf 102816351084699) (lf 981877088213221404) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558295504352788506) (lf 7822338320538517733428) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178801) (lf 5460866824533992112136) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597579) (lf 3375461) (lf 6493920523659648335884) (lf 1597579)) (node (lf 810740302977712260) (lf 963886877818667092) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 48933703852103) (lf 954862088324022324) (lf 48933703852103) (lf 48933703852103)) (node (lf 108203214782563297027211302) (lf 8855401025763917086774) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7526974222789667537028) (lf 83571944226840) (lf 6272631656766815633428) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 756690509505986584) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 1008923975550238806) (lf 16040714443) (lf 16040714443)) (node (lf 16040911055) (lf 8486466149786613104704) (lf 16040911055) (lf 16040911055))) (node (node (lf 99516339658901) (lf 837764092583575563) (lf 8560181045397803286550) (lf 99516339658901)) (node (lf 6863008549520194945170) (lf 864774699795087384) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511405016791359471638) (lf 963864884968865836) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3318163) (lf 8486466160781729382484) (lf 3318163) (lf 3318163))) (node (node (lf 156132597514260) (lf 864793387331960843) (lf 7231979457584931782704) (lf 156132597514260)) (node (lf 96114251527134608588390430) (lf 8486313007608072929308) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1843405) (lf 8265105214304626065460) (lf 1843405) (lf 1843405)) (node (lf 3440955) (lf 8191020976244990836744) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221568645) (lf 3260783) (lf 7674521151578461880332) (lf 13221568645)) (node (lf 127005875314855) (lf 981902375839809622) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485877828) (lf 100066833236022) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266394278) (lf 1080963974583681078) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695883) (lf 85766739034123) (lf 7969849205141493235732) (lf 1695883)) (node (lf 16040452267) (lf 918826693161484312) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353741) (lf 11275321444) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507124957392) (lf 1035933475868033088) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 84022336846697872777953286) (lf 94566456066059) (lf 7969930273233320935450) (lf 84022336846697872777953286)) (node (lf 7986405415) (lf 954846690597830680) (lf 7986405415) (lf 7986405415)) (node (lf 135804116066455) (lf 819754093060210740) (lf 135804116066455) (lf 135804116066455)) (node (lf 3522835) (lf 8486484176279750525014) (lf 3522835) (lf 3522835))) (node (node (lf 6375858207) (lf 963875882433953856) (lf 8560181067388035842110) (lf 6375858207)) (node (lf 1597507) (lf 1008892084880998428) (lf 1597507) (lf 1597507)) (node (lf 105785658228184424395685918) (lf 98964503035956) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162439) (lf 7674584199774221926408) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1630343) (lf 3359103) (lf 7010528436916257636364) (lf 1630343)) (node (lf 128104447385737) (lf 119856096378970) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679437) (lf 963875884648546368) (lf 1679437) (lf 1679437)) (node (lf 132506789404841) (lf 8265105217603160948794) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1187977) (lf 85770362912779) (lf 6125057705276382412822) (lf 1187977)) (node (lf 132503030849705) (lf 7527082313574408159256) (lf 132503030849705) (lf 132503030849705)) (node (lf 14295916739) (lf 7822239236948668891180) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 1008926169741606984) (lf 1859763) (lf 1859763))) (node (node (lf 1677910025) (lf 98965375451188) (lf 7969930278730879074340) (lf 1677910025)) (node (lf 3691421721) (lf 8486511163792654336024) (lf 3691421721) (lf 3691421721)) (node (lf 48933972287513) (lf 7822284277342989189172) (lf 48933972287513) (lf 48933972287513)) (node (lf 3522845) (lf 1035947767908565082) (lf 3522845) (lf 3522845))) (node (node (lf 1335331) (lf 117656804573256) (lf 8781695121958818873412) (lf 1335331)) (node (lf 55531042021443) (lf 8265123215508996046876) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321425) (lf 864791190724673590) (lf 15101321425) (lf 15101321425)) (node (lf 3178833) (lf 7305766411889671651336) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548899) (lf 3490139) (lf 8191291192222633558024) (lf 548899)) (node (lf 10773348923200854310916) (lf 1008918473160097803) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127007486173379) (lf 963864889532268588) (lf 127007486173379) (lf 127007486173379)) (node (lf 1892455) (lf 918834387998048310) (lf 1892455) (lf 1892455))) (node (node (lf 1400971) (lf 83571943997464) (lf 8781541968785162420236) (lf 1400971)) (node (lf 24741897609229) (lf 131950455947364) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 112161461141580) (lf 5302214727) (lf 5302214727)) (node (lf 69826572574823) (lf 8043699256020504772672) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7748434236364146507923) (lf 11275395172) (lf 8191210135125922136086) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 819738703521300504) (lf 3959857203) (lf 3959857203)) (node (lf 119311307415701) (lf 8265060173910305767468) (lf 119311307415701) (lf 119311307415701)) (node (lf 16510681304) (lf 981896875664425036) (lf 16510681304) (lf 16510681304))) (node (node (lf 85232590831888008332066826) (lf 1008906381149601846) (lf 8560226090190170095654) (lf 85232590831888008332066826)) (node (lf 102816283967642) (lf 1080956280015552540) (lf 102816283967642) (lf 102816283967642)) (node (lf 14698569931) (lf 918833286741590068) (lf 14698569931) (lf 14698569931)) (node (lf 3375413) (lf 6493884492663606050824) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7158066364012550996100) (lf 3539301) (lf 7453151215494289850380) (lf 7158066364012550996100)) (node (lf 56628540137507) (lf 1008922874092453972) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933166964745) (lf 98967321608244) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407277777063) (lf 8486484158687564480566) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 385041) (lf 1080947482513244184) (lf 7674584206371291693076) (lf 385041)) (node (lf 3154468903) (lf 8043483061248158040088) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 117659019493462) (lf 1712209) (lf 1712209)) (node (lf 7584211025) (lf 981890278594658368) (lf 7584211025) (lf 7584211025))) (node (node (lf 117110136348821) (lf 94567328710700) (lf 8560226081394077073430) (lf 117110136348821)) (node (lf 3557072917) (lf 1008889885857742872) (lf 3557072917) (lf 3557072917)) (node (lf 119311441748119) (lf 981879283478380588) (lf 119311441748119) (lf 119311441748119)) (node (lf 3211529) (lf 8855419056655101018196) (lf 3211529) (lf 3211529))) (node (node (lf 10537361557) (lf 963872580610506763) (lf 7969885249331675054128) (lf 10537361557)) (node (lf 106115691372719) (lf 819740898920677404) (lf 106115691372719) (lf 106115691372719)) (node (lf 1679517) (lf 963869284760207412) (lf 1679517) (lf 1679517)) (node (lf 3244351) (lf 7305586267904576503816) (lf 3244351) (lf 3244351)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 6272586616372495335436) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 117656804687958) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 864793394311331898) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 8265006138411358617658) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 927837190414745734) (lf 954848892238331932) (lf 7969876226739257507860) (lf 927837190414745734)) (node (lf 8781505959783715651750) (lf 1008898685709058072) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1008921229322190992) (lf 810742495758942252) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 132506722107568) (lf 112156897542216) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 84023517546408279781031942) (lf 98965106786356) (lf 7010510435711887654948) (lf 84023517546408279781031942)) (node (lf 100617327796375) (lf 8043744270026546003992) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076770979996205891734) (lf 8043600170231632674868) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227927) (lf 8486511197877514797142) (lf 3227927) (lf 3227927))) (node (node (lf 12953297041) (lf 1008911876090232843) (lf 7674737355146901635140) (lf 12953297041)) (node (lf 5570617411) (lf 8486421093999130017820) (lf 5570617411) (lf 5570617411)) (node (lf 123160269373646) (lf 837769591081353270) (lf 123160269373646) (lf 123160269373646)) (node (lf 3293511) (lf 7231871349203642138632) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79791760533807327459983364) (lf 3473791) (lf 7674611223571009454092) (lf 79791760533807327459983364)) (node (lf 8560081976655523119240) (lf 119855828156506) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 42336231399437) (lf 1035933478686605376) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040878283) (lf 8486511182484352008250) (lf 16040878283) (lf 16040878283))) (node (node (lf 1712273) (lf 98967321894964) (lf 7305649325995941199894) (lf 1712273)) (node (lf 132503030833321) (lf 8264952076524132401176) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134419) (lf 819749696892747820) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 123152013983816) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893717) (lf 1080962874132037643) (lf 7231979452087373643814) (lf 5972893717)) (node (lf 171528109342772) (lf 1080947480969642008) (lf 171528109342772) (lf 171528109342772)) (node (lf 14564384981) (lf 8486367063997741006900) (lf 14564384981) (lf 14564384981)) (node (lf 3162407) (lf 1035947769519194202) (lf 3162407) (lf 3162407))) (node (node (lf 6644129827) (lf 123154362794056) (lf 8560226107782356140102) (lf 6644129827)) (node (lf 55531042086981) (lf 8486511165991677591580) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101272273) (lf 918834384642572342) (lf 15101272273) (lf 15101272273)) (node (lf 3375445) (lf 7305793433487435923464) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 8781623031379431981064) (lf 1204357)) (node (lf 99517413499043) (lf 112159514984524) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035941177349128326) (lf 1035922483570327596) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61029808365607) (lf 954863183272247350) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 81000833945388945089052676) (lf 954846689523597323) (lf 8781650055176219508748) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 8456536075) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 963886879764824148) (lf 7449731143) (lf 7449731143)) (node (lf 13503521126143398363182) (lf 8043735284817523802176) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 46731190542357) (lf 126455112622182) (lf 7453367393773962166294) (lf 46731190542357)) (node (lf 12550840499) (lf 864774696171208728) (lf 12550840499) (lf 12550840499)) (node (lf 52232775721031) (lf 918828890439909420) (lf 52232775721031) (lf 52232775721031)) (node (lf 1720444884563640382) (lf 8855446073854818779212) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 120409073885339) (lf 100064887078966) (lf 8781650069469870669862) (lf 120409073885339)) (node (lf 69823350956091) (lf 8264916049926136627228) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245001371) (lf 7896161325630509187124) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522869) (lf 7969624018563054534664) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483101701) (lf 3457383) (lf 8559955859918876213260) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 1035944471588290644) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120437257) (lf 837769597523804214) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143526599) (lf 8486511180285328752694) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647199) (lf 774704907143184412) (lf 7305658332095684329492) (lf 647199)) (node (lf 7449468967) (lf 8855139800492854706200) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192777) (lf 1080983768611553370) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856716849) (lf 1008911876358930496) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7822230220957885309074) (lf 954857688331354156) (lf 8560289131788860375062) (lf 7822230220957885309074)) (node (lf 99517749035156) (lf 83571340017688) (lf 99517749035156) (lf 99517749035156)) (node (lf 119311441649815) (lf 8855446056262632734764) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326217) (lf 1035944469373681748) (lf 3326217) (lf 3326217))) (node (node (lf 1286293) (lf 1035930175722176523) (lf 7305793463174249873470) (lf 1286293)) (node (lf 105565935583406) (lf 8486322014807327686684) (lf 105565935583406) (lf 105565935583406)) (node (lf 69825498701915) (lf 8855419039062914973748) (lf 69825498701915) (lf 69825498701915)) (node (lf 3350935) (lf 8559964864919107715080) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3473779) (lf 7674539165976971395084) (lf 1105927)) (node (lf 97318121824421) (lf 1080981567373705302) (lf 97318121824421) (lf 97318121824421)) (node (lf 12175256455500754599946) (lf 981886984623177786) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129454243913) (lf 1008908577555415098) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5435957261) (lf 981870486713761803) (lf 8191246162823429537812) (lf 5435957261)) (node (lf 11216124835161333678124) (lf 92369178312728) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1080987069898653840) (lf 8043591158634331406380) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 811091) (lf 1080980466318344264) (lf 811091) (lf 811091))) (node (node (lf 118209782145171) (lf 954862082686615563) (lf 7969849213937586257956) (lf 118209782145171)) (node (lf 135801968320663) (lf 8855401009271242670104) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 8855256909476329340980) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195163) (lf 1080981565830103126) (lf 3195163) (lf 3195163))) (node (node (lf 15100747921) (lf 1035933476472012864) (lf 8781541999571487998020) (lf 15100747921)) (node (lf 15235326147) (lf 8486457122796149047324) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018385) (lf 837769592960401462) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490121) (lf 8191102041038283653128) (lf 3490121) (lf 3490121)))) (node (node (node (lf 6198790635083801870468) (lf 702645106632753163) (lf 7674638245168773726220) (lf 6198790635083801870468)) (node (lf 1400875) (lf 123152013983755) (lf 1400875) (lf 1400875)) (node (lf 14027432139) (lf 116559507521608) (lf 14027432139) (lf 14027432139)) (node (lf 15973761226) (lf 102263037919290) (lf 15973761226) (lf 15973761226))) (node (node (lf 1812111379) (lf 102265856147467) (lf 7305658333195195957270) (lf 1812111379)) (node (lf 106114751733905) (lf 810731504266543128) (lf 106114751733905) (lf 106114751733905)) (node (lf 46734814781461) (lf 8855274919476792344620) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 131948912345160) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268893321) (lf 837769590141796363) (lf 8560145025396877279270) (lf 10268893321)) (node (lf 1531963) (lf 1080947481909264408) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 954862082686779444) (lf 14564368537) (lf 14564368537)) (node (lf 3309863) (lf 123153758847072) (lf 3309863) (lf 3309863))) (node (node (lf 15235063971) (lf 9328951368) (lf 8560289158177139441734) (lf 15235063971)) (node (lf 112163408068740) (lf 1080949679992897564) (lf 112163408068740) (lf 112163408068740)) (node (lf 6913024035) (lf 1008906378532159542) (lf 6913024035) (lf 6913024035)) (node (lf 3490133) (lf 8191237149027105013768) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 286725) (lf 3473751) (lf 7969885227341442498568) (lf 286725)) (node (lf 15235113123) (lf 9060728904) (lf 8560262142076933308496) (lf 15235113123)) (node (lf 56630687899719) (lf 810742502201393196) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859747) (lf 7822338321638029361206) (lf 1859747) (lf 1859747))) (node (node (lf 1138699) (lf 774702701744422923) (lf 7305793435686459179020) (lf 1138699)) (node (lf 11611234467) (lf 1080987065200279648) (lf 11611234467) (lf 11611234467)) (node (lf 13758931085) (lf 126455112319048) (lf 13758931085) (lf 13758931085)) (node (lf 925797) (lf 963875879145504832) (lf 925797) (lf 925797))) (node (node (lf 12013707411) (lf 11275427912) (lf 6494019608349008805910) (lf 12013707411)) (node (lf 8855301943827497320616) (lf 7822239225953552613400) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1531270608053633044) (lf 8855301941074556616748) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577781975) (lf 8486457149184428113996) (lf 16577781975) (lf 16577781975))) (node (node (lf 119307280490633) (lf 918834388602028086) (lf 8191237165519779430438) (lf 119307280490633)) (node (lf 1414162721943142426) (lf 918826693429919772) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224275530) (lf 1035926877187407924) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260715) (lf 126452293746788) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597575) (lf 3490145) (lf 6051198665889813790732) (lf 1597575)) (node (lf 6641602578041397330052) (lf 112158642372619) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 48933166964805) (lf 864790095776448564) (lf 48933166964805) (lf 48933166964805)) (node (lf 108203214782563847118798886) (lf 8265105215404137693238) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112711552835717) (lf 981868287690473483) (lf 7969669061156398088212) (lf 112711552835717)) (node (lf 95119165653132) (lf 126452293746699) (lf 95119165653132) (lf 95119165653132)) (node (lf 16040730831) (lf 1080980470076670036) (lf 16040730831) (lf 16040730831)) (node (lf 16175194319) (lf 954868682575216704) (lf 16175194319) (lf 16175194319))) (node (node (lf 99516071190675) (lf 810742494416699403) (lf 7674737329858134196246) (lf 99516071190675)) (node (lf 12282388627) (lf 864774698050256920) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 8855392013067104190508) (lf 52232641372183) (lf 52232641372183)) (node (lf 3187075) (lf 1035940072937799756) (lf 3187075) (lf 3187075))) (node (node (lf 981886983751221386) (lf 1080963975456096310) (lf 7969885246033140170794) (lf 981886983751221386)) (node (lf 69823216672799) (lf 8043591149838238384156) (lf 69823216672799) (lf 69823216672799)) (node (lf 1794253) (lf 8855392017465150701620) (lf 1794253) (lf 1794253)) (node (lf 3309881) (lf 7305577260705321746440) (lf 3309881) (lf 3309881)))) (node (node (node (lf 9463472261) (lf 3342697) (lf 7010438364923710062604) (lf 9463472261)) (node (lf 127004935774371) (lf 116556688949259) (lf 127004935774371) (lf 127004935774371)) (node (lf 48933703852041) (lf 963870387090407478) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407143297191) (lf 100064014663734) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433745) (lf 837755296490422283) (lf 7969786154746709934100) (lf 1433745)) (node (lf 16040468655) (lf 837761899868667928) (lf 16040468655) (lf 16040468655)) (node (lf 101553901350691461298454544) (lf 123156577632352) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507192074417) (lf 1080969471202197568) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 30238650343447) (lf 1008900880973791243) (lf 7453340374375221149722) (lf 30238650343447)) (node (lf 4228309031) (lf 8855355973274968883224) (lf 4228309031) (lf 4228309031)) (node (lf 135804653068487) (lf 8855473077860397006892) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260687) (lf 1080980467258097748) (lf 3260687) (lf 3260687))) (node (node (lf 6375596059) (lf 105562444988480) (lf 7674737351848366751806) (lf 6375596059)) (node (lf 175926223028272) (lf 8265006121918684200988) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825498701855) (lf 1008905281033994292) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178821) (lf 6272631650169745866760) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122439) (lf 3187075) (lf 7231871351402665394188) (lf 1122439)) (node (lf 128104447402121) (lf 1008926169741606923) (lf 128104447402121) (lf 128104447402121)) (node (lf 14698537163) (lf 105564391145536) (lf 14698537163) (lf 14698537163)) (node (lf 1621357445551800392) (lf 954865382295502906) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 1187981) (lf 1035913685262712860) (lf 8191327227616722354196) (lf 1187981)) (node (lf 106114751783085) (lf 774702705502683160) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704933395) (lf 810742499382820908) (lf 5704933395) (lf 5704933395)) (node (lf 2023635) (lf 1035945568885194824) (lf 2023635) (lf 2023635))) (node (node (lf 963870385950048390) (lf 1008905281637974068) (lf 7674737337554715590692) (lf 963870385950048390)) (node (lf 1107989974220062870) (lf 8855419023669752184856) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 48934106505241) (lf 837768493448773684) (lf 48934106505241) (lf 48934106505241)) (node (lf 3391773) (lf 1008926170010091610) (lf 3391773) (lf 3391773))) (node (node (lf 123158188490904) (lf 105561572507659) (lf 8560262135479863541828) (lf 123158188490904)) (node (lf 15235375299) (lf 963856088875843612) (lf 15235375299) (lf 15235375299)) (node (lf 1843423) (lf 7822284278442500816950) (lf 1843423) (lf 1843423)) (node (lf 3342667) (lf 7305703361494888349704) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548875) (lf 3391835) (lf 7674755336560062316552) (lf 548875)) (node (lf 55528894341157) (lf 963882476215304203) (lf 8781695136252470034526) (lf 55528894341157)) (node (lf 98531217821735768226848774) (lf 94569274867756) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731139018789) (lf 918834386253217846) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 614411) (lf 819738698689216523) (lf 7674737324360576057356) (lf 614411)) (node (lf 1417261) (lf 126452897726564) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 963882481718313036) (lf 5436465223) (lf 5436465223)) (node (lf 827437) (lf 105561572573248) (lf 827437) (lf 827437))) (node (node (lf 14161207443) (lf 117659019599958) (lf 7305766419586253045782) (lf 14161207443)) (node (lf 8855301943827363070096) (lf 819738701776470040) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14295916741) (lf 1080958476085690412) (lf 14295916741) (lf 14295916741)) (node (lf 16510681304) (lf 8486466156383682871372) (lf 16510681304) (lf 16510681304))) (node (node (lf 50031738724379) (lf 963870384875814966) (lf 8560181054193896308774) (lf 50031738724379)) (node (lf 104466155454634) (lf 1008898685977493532) (lf 104466155454634) (lf 104466155454634)) (node (lf 12765570287405265141786) (lf 7896125296833490157620) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211569) (lf 6051162634893771505672) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3391845) (lf 7010429357724455305228) (lf 1335443)) (node (lf 810742502000967812) (lf 981901273039798283) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874311) (lf 963869287578779700) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608643271) (lf 963870384271835190) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 7527046280383705464964) (lf 83572212662296) (lf 6493992585651732906004) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 6346382606463792283672) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 117659019280470) (lf 14966972615) (lf 14966972615)) (node (lf 16040911023) (lf 8855401031261475225664) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516071190661) (lf 837764098019508268) (lf 7674755344256643710998) (lf 99516071190661)) (node (lf 1482805) (lf 918817891968155672) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215052822) (lf 8486466138791496826924) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3350935) (lf 8855401042256591503444) (lf 3350935) (lf 3350935))) (node (node (lf 156132597514252) (lf 102259413696523) (lf 7969849220534656024624) (lf 156132597514252)) (node (lf 96114251522628260181950494) (lf 8855247889082935050268) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1843357) (lf 963869283015376948) (lf 1843357) (lf 1843357)) (node (lf 3506491) (lf 6124994647185017716744) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 8191029985643268849676) (lf 10000375941)) (node (lf 127005875298467) (lf 1008923973335646294) (lf 127005875298467) (lf 127005875298467)) (node (lf 99135754527523827993837576) (lf 1035927981128466486) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 8781695141208057757862) (lf 864793387868880954) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1433735) (lf 918820090991050763) (lf 7305793440084505690132) (lf 1433735)) (node (lf 12819226791) (lf 954855490180513816) (lf 12819226791) (lf 12819226791)) (node (lf 132505178579089) (lf 126455112515686) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507124957360) (lf 1080969472141819968) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 84023517438318590189256710) (lf 819754091852234763) (lf 8191291202118238208026) (lf 84023517438318590189256710)) (node (lf 34638307581975) (lf 8486457120597125791768) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571270) (lf 7527091336166825705524) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195157) (lf 8855419057754612645974) (lf 3195157) (lf 3195157))) (node (node (lf 10537345169) (lf 963875879145439243) (lf 7969930293024530235454) (lf 10537345169)) (node (lf 4765294659) (lf 85768618442780) (lf 4765294659) (lf 4765294659)) (node (lf 105785658223678075989245982) (lf 8855473082258443518004) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211591) (lf 7969732104954111623176) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122313) (lf 3383707) (lf 7231889365801174908940) (lf 1122313)) (node (lf 128104984289417) (lf 1035947767908483083) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535388921925) (lf 981890283158061120) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257833) (lf 963872583295090746) (lf 15638257833) (lf 15638257833))) (node (node (lf 11879456905) (lf 85771236130844) (lf 6272631657866327261206) (lf 11879456905)) (node (lf 132504104607919) (lf 7822230218754297856024) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916691) (lf 7896026213243641315372) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 1035947767908483144) (lf 1728691) (lf 1728691))) (node (node (lf 48929945346057) (lf 1035926879402246196) (lf 8191291207615796346916) (lf 48929945346057)) (node (lf 4362526745) (lf 8855446045267516456984) (lf 4362526745) (lf 4362526745)) (node (lf 53332287234073) (lf 7896071253637961613364) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195173) (lf 1080983764853358682) (lf 3195173) (lf 3195173))) (node (node (lf 2617548835) (lf 117657073008712) (lf 7674755370644922777670) (lf 2617548835)) (node (lf 46734412161093) (lf 981870487385358364) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101272273) (lf 8486367065097252634678) (lf 15101272273) (lf 15101272273)) (node (lf 3211601) (lf 7674701293364533772296) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 8560226073697495678984) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 1008918476045942860) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127008023044291) (lf 981879288041783340) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029942616135) (lf 7896161326730020814902) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1663115) (lf 918817895927611416) (lf 7674755338759085572108) (lf 1663115)) (node (lf 26941055082509) (lf 131948912345099) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 1035940075756372044) (lf 6375989323) (lf 6375989323)) (node (lf 62129856897071) (lf 918839883811356736) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1220629) (lf 11275108363) (lf 8560145016600784257046) (lf 1220629)) (node (lf 3959873587) (lf 7084387477402337886232) (lf 3959873587) (lf 3959873587)) (node (lf 14295802005) (lf 918828888695078956) (lf 14295802005) (lf 14295802005)) (node (lf 1900760) (lf 8855419052257054507084) (lf 1900760) (lf 1900760))) (node (node (lf 85232590957989897410068490) (lf 1008906378532012043) (lf 8781587019075087368230) (lf 85232590957989897410068490)) (node (lf 855786745484361882) (lf 92369446748188) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14698569883) (lf 8486421107193269551156) (lf 14698569883) (lf 14698569883)) (node (lf 3391797) (lf 7231754255613330292744) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1089541) (lf 3359079) (lf 7674512144379207122956) (lf 1089541)) (node (lf 56628540203047) (lf 116557293060180) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259986953) (lf 1035926881616838708) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805324288199) (lf 8855419040162426601526) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 647185) (lf 1080947480969019403) (lf 7969732111551181389844) (lf 647185)) (node (lf 4228243499) (lf 8264843990133075312664) (lf 4228243499) (lf 4228243499)) (node (lf 53331750395977) (lf 1008926174573494362) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584210993) (lf 8486484164185122619456) (lf 7584210993) (lf 7584210993))) (node (node (lf 117110136283269) (lf 918828887084204043) (lf 8781587010278994346006) (lf 117110136283269)) (node (lf 1387137825643986964) (lf 83569595187224) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610110881991) (lf 8855419034664868462636) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227913) (lf 981901275455766612) (lf 3227913) (lf 3227913))) (node (node (lf 1286299) (lf 981886979388424203) (lf 7969930285327948841008) (lf 1286299)) (node (lf 105015911309487) (lf 7822239228152575868956) (lf 105015911309487) (lf 105015911309487)) (node (lf 1008926177527169180) (lf 8265123228703135580212) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3277119) (lf 7674521149379438624776) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221666949) (lf 3359091) (lf 7010456379322219577356) (lf 13221666949)) (node (lf 8486322021408760414342) (lf 117657073123414) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99739700883462732043010058) (lf 102265856262202) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1908841) (lf 864793389747929146) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 963856091224653852) (lf 8191237155624174780436) (lf 1187857)) (node (lf 1450033) (lf 92369178099736) (lf 1450033) (lf 1450033)) (node (lf 1080978823360118928) (lf 7527082324569524437036) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 974947) (lf 1080976068271767624) (lf 974947) (lf 974947))) (node (node (lf 100615582834835) (lf 98960878764043) (lf 7305658340891777351716) (lf 100615582834835)) (node (lf 105015642742935) (lf 8265105198911463276568) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061472918) (lf 8264961099116549947444) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3277079) (lf 8855446079352376918102) (lf 3277079) (lf 3277079))) (node (node (lf 15100780689) (lf 105562176782400) (lf 7969885260326791331908) (lf 15100780689)) (node (lf 13356277955) (lf 8043735265026314502172) (lf 13356277955) (lf 13356277955)) (node (lf 123160269340878) (lf 7822257256844736544822) (lf 123160269340878) (lf 123160269340878)) (node (lf 3342663) (lf 7305658325498614562824) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740205138888510980100) (lf 3506559) (lf 7969759128750899150860) (lf 9740205138888510980100)) (node (lf 1044928033423917192) (lf 119855223881739) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535388872717) (lf 1080969474960392256) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040878251) (lf 8855446063959214129210) (lf 16040878251) (lf 16040878251))) (node (node (lf 14027202705) (lf 98967321927732) (lf 8191093041535610290198) (lf 14027202705)) (node (lf 106114751766673) (lf 810731502521712664) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569923) (lf 8855256905078282829868) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 1080987063388209224) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893705) (lf 1080962875944468532) (lf 7305766428382346068006) (lf 5972893705)) (node (lf 171527438237720) (lf 83571340247064) (lf 171527438237720) (lf 171527438237720)) (node (lf 15101272279) (lf 8855301945472603127860) (lf 15101272279) (lf 15101272279)) (node (lf 3211559) (lf 1080983765792981082) (lf 3211559) (lf 3211559))) (node (node (lf 11208532131) (lf 123151745351691) (lf 8191327255104513048646) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 8855446047466539712540) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 954863182198407222) (lf 1859683) (lf 1859683)) (node (lf 3391829) (lf 7453367386077380771848) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335429) (lf 3342687) (lf 8560289124092278980616) (lf 1335429)) (node (lf 99517413531813) (lf 1035940071326973963) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575395639430) (lf 1080958479844114476) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 56631493189671) (lf 8486457137089800208438) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 81000834017446539126980612) (lf 954846693215076376) (lf 7010438369321756573716) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 9329164388) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 981901278274338900) (lf 7449862223) (lf 7449862223)) (node (lf 13503584177088541343790) (lf 8265096213702441074752) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 46732801155093) (lf 131952670728304) (lf 7674728322658879438870) (lf 46732801155093)) (node (lf 12148170915) (lf 7822284261949826400280) (lf 12148170915) (lf 12148170915)) (node (lf 52232775720983) (lf 7896161321232462676012) (lf 52232775720983) (lf 52232775720983)) (node (lf 1720444884563509310) (lf 1035940071327170636) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 120409073868947) (lf 1035927978913873974) (lf 7969786166841337839658) (lf 120409073868947)) (node (lf 69823350956087) (lf 774704904525938716) (lf 69823350956087) (lf 69823350956087)) (node (lf 120410684874907) (lf 8043735278220454035508) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178809) (lf 5534689829625983565832) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4630585349) (lf 3506535) (lf 8781316788803793485836) (lf 4630585349)) (node (lf 10847144912193109417990) (lf 1035944469373550603) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57730333745221) (lf 864791195288076342) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407143526567) (lf 8855446061760190873654) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647215) (lf 810733703893778460) (lf 7969741118750436147220) (lf 647215)) (node (lf 7449600047) (lf 702645113209454616) (lf 7449600047) (lf 7449600047)) (node (lf 53331750363153) (lf 119858042749018) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584161873) (lf 8486511185782886891584) (lf 7584161873) (lf 7584161873))) (node (node (lf 7822230218758660702340) (lf 963864887317676076) (lf 8781650060673777647638) (lf 7822230218758660702340)) (node (lf 12148048020) (lf 8043699234030272217112) (lf 12148048020) (lf 12148048020)) (node (lf 135804250415255) (lf 1008900882987483180) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195149) (lf 1080980466318475348) (lf 3195149) (lf 3195149))) (node (node (lf 1286285) (lf 1080966172666970123) (lf 7674728344649111994430) (lf 1286285)) (node (lf 105565935550638) (lf 8855256896282189807644) (lf 105565935550638) (lf 105565935550638)) (node (lf 53332690034719) (lf 981883683269722164) (lf 53332690034719) (lf 53332690034719)) (node (lf 3375425) (lf 8781325793804024987656) (lf 3375425) (lf 3375425)))) (node (node (node (lf 73735) (lf 3506547) (lf 8191048000041778364428) (lf 73735)) (node (lf 92919941079177) (lf 1080981567642140758) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893214411) (lf 1008908582387449914) (lf 13893214411) (lf 13893214411)) (node (lf 62129454227529) (lf 1080966172667084858) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3288473609) (lf 1008892084880637963) (lf 7674755343157132083220) (lf 3288473609)) (node (lf 11216124826914795126800) (lf 6641602569237720039448) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728595) (lf 8264952087519248678956) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 116556688949320) (lf 811059) (lf 811059))) (node (node (lf 819738705199775878) (lf 954862086377865268) (lf 7305793448880598712356) (lf 819738705199775878)) (node (lf 855784546461073558) (lf 963853891597418520) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 48934106603593) (lf 819754096684089396) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244315) (lf 117656200708182) (lf 3244315) (lf 3244315))) (node (node (lf 15101075609) (lf 1035933474257109003) (lf 7969930296323065118788) (lf 15101075609)) (node (lf 13624729795) (lf 8855392004271011168284) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457315920) (lf 8486340043499488362550) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162443) (lf 8560036922513145774088) (lf 3162443) (lf 3162443)))) (node (node (node (lf 684626317392527492) (lf 702645114081869848) (lf 7969786150348663422988) (lf 684626317392527492)) (node (lf 90067113590792198824411146) (lf 123154631262304) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 117659019165768) (lf 114912724082829) (lf 114912724082829)) (node (lf 15973761194) (lf 8855473085556978401338) (lf 15973761194) (lf 15973761194))) (node (node (lf 1812127763) (lf 102265856811066) (lf 7969741119849947774998) (lf 1812127763)) (node (lf 132504104607913) (lf 6863008534118911098904) (lf 132504104607913) (lf 132504104607913)) (node (lf 48933972254741) (lf 864785691287486508) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 8456536136) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563877015) (lf 864791193073483830) (lf 8781505954281794551846) (lf 14563877015)) (node (lf 34638576050203) (lf 774711505353801756) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272217) (lf 963869282075738164) (lf 15101272217) (lf 15101272217)) (node (lf 3326247) (lf 8855473106447699329120) (lf 3326247) (lf 3326247))) (node (node (lf 11476983971) (lf 126452897726536) (lf 8781650087062056714310) (lf 11476983971)) (node (lf 116561454579844) (lf 85770363502620) (lf 116561454579844) (lf 116561454579844)) (node (lf 1892579) (lf 100062269603894) (lf 1892579) (lf 1892579)) (node (lf 3539285) (lf 8560172030501967134728) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 548869) (lf 3490135) (lf 8191246156226359771144) (lf 548869)) (node (lf 8338730055520019054755) (lf 954875280248963148) (lf 8781623070961850581072) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 819749701456150572) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778806341) (lf 7896125297933001785398) (lf 6778806341) (lf 6778806341))) (node (node (lf 106507) (lf 810731504870522904) (lf 7674728317161321299980) (lf 106507)) (node (lf 12550774955) (lf 123154363039840) (lf 12550774955) (lf 12550774955)) (node (lf 936861435992506508) (lf 131952670539848) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 925773) (lf 105559827742784) (lf 925773) (lf 925773))) (node (node (lf 14161191059) (lf 116559507939412) (lf 8191120063133374562326) (lf 14161191059)) (node (lf 8855234388183685070992) (lf 7896026202248525037592) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1531272257522401300) (lf 918828887084433452) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16577781943) (lf 8855392030659290234956) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563877001) (lf 918834384642424843) (lf 7674737338654227218470) (lf 14563877001)) (node (lf 105015911276699) (lf 954855490448949276) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558297154224275482) (lf 1080962874132201524) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309867) (lf 131949851967588) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3514795) (lf 6124985642184786214924) (lf 1204363)) (node (lf 810742502202319010) (lf 963886877550231636) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 57729259987013) (lf 98967321378868) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214755541699262988326) (lf 963870382527004726) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 112711552966797) (lf 1008889888475185176) (lf 8191029990041315360788) (lf 112711552966797)) (node (lf 96768634421388) (lf 131950456062064) (lf 96768634421388) (lf 96768634421388)) (node (lf 13893198023) (lf 116559507865684) (lf 13893198023) (lf 13893198023)) (node (lf 16175194287) (lf 8043744292016778559552) (lf 16175194287) (lf 16175194287))) (node (node (lf 99516339626131) (lf 819749693805658123) (lf 7969885235038023893014) (lf 99516339626131)) (node (lf 12550824099) (lf 8486367048604578218008) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 954857687458938924) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3252619) (lf 1080976069211586636) (lf 3252619) (lf 3252619))) (node (node (lf 1286173) (lf 100064618856502) (lf 7969930282029413957674) (lf 1286173)) (node (lf 96111964126363120197550110) (lf 8264952078723155656732) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1794205) (lf 954862085505450036) (lf 1794205) (lf 1794205)) (node (lf 3359035) (lf 7674512142180183867400) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3162479) (lf 7231799293808627335180) (lf 10000343173)) (node (lf 100617059377319) (lf 981902375571374166) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874249) (lf 981884785599922230) (lf 57729796874249) (lf 57729796874249)) (node (lf 135805189808295) (lf 8855473083357955145782) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695889) (lf 864776894657298443) (lf 8191147083631627206676) (lf 1695889)) (node (lf 11745452199) (lf 864783497632940056) (lf 11745452199) (lf 11745452199)) (node (lf 123709085573325) (lf 126455112319076) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507191877809) (lf 105561572802624) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 47830836387863) (lf 1008900883859898412) (lf 7969849208440028119066) (lf 47830836387863)) (node (lf 4228309015) (lf 7896161310237346398232) (lf 4228309015) (lf 4228309015)) (node (lf 122609976533143) (lf 1080958477025542188) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293455) (lf 8265123247394833252438) (lf 3293455) (lf 3293455))) (node (node (lf 4228112407) (lf 918839882200645643) (lf 7969885257028256448574) (lf 4228112407)) (node (lf 12953575601) (lf 864776897073512476) (lf 12953575601) (lf 12953575601)) (node (lf 69825364451415) (lf 1035926877187637300) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195205) (lf 6493992579054663139336) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1237127) (lf 3219847) (lf 7453232280287582666764) (lf 1237127)) (node (lf 97318121808009) (lf 1008926172627337306) (lf 97318121808009) (lf 97318121808009)) (node (lf 14698504387) (lf 918839888374759488) (lf 14698504387) (lf 14698504387)) (node (lf 1621357445551784008) (lf 8855392020763685584954) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 11879456909) (lf 1035913683047514123) (lf 7010456384819777716246) (lf 11879456909)) (node (lf 132503030849709) (lf 8855211858086892765208) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107619411) (lf 819749695013699628) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 1080981565829988424) (lf 2023603) (lf 2023603))) (node (node (lf 1253401) (lf 98965107015732) (lf 7969885242734605287460) (lf 1253401)) (node (lf 9076653868811560468630) (lf 981868290106933272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332425) (lf 864790089333997620) (lf 53332287332425) (lf 53332287332425)) (node (lf 3440925) (lf 8486511200076538052698) (lf 3440925) (lf 3440925))) (node (node (lf 123158188490896) (lf 112159246352456) (lf 8781623064364780814404) (lf 123158188490896)) (node (lf 8338874188302428700867) (lf 8486466129995403804700) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179345) (lf 7896071254737473241142) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440973) (lf 7969786148149640167432) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 286739) (lf 3440987) (lf 8191264170624869285896) (lf 286739)) (node (lf 55528894275589) (lf 963882479772155980) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217821735768159698950) (lf 918828893258481708) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6778560549) (lf 8486421108292781178934) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155211) (lf 837753102634795032) (lf 7969885229540465754124) (lf 1155211)) (node (lf 26941055131685) (lf 126450683117579) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 981896880227827788) (lf 6376005711) (lf 6376005711)) (node (lf 630829) (lf 7822338327135587500096) (lf 630829) (lf 630829))) (node (node (lf 12013756563) (lf 123156577706080) (lf 7674701301061115166742) (lf 12013756563)) (node (lf 1466419) (lf 8486322012608304431128) (lf 1466419) (lf 1466419)) (node (lf 14564368581) (lf 7822338316140471222316) (lf 14564368581) (lf 14564368581)) (node (lf 2015464) (lf 8855401037858544992332) (lf 2015464) (lf 2015464))) (node (node (lf 50031738740763) (lf 981884780365135883) (lf 7969930279830390702118) (lf 50031738740763)) (node (lf 104466155454618) (lf 92369446535196) (lf 104466155454618) (lf 104466155454618)) (node (lf 14967070923) (lf 8043699249423435006004) (lf 14967070923) (lf 14967070923)) (node (lf 3244337) (lf 6124949611188743929864) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3457381) (lf 7231790286609372577804) (lf 1597587)) (node (lf 810742502202318980) (lf 981901276328181844) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 44535120453641) (lf 981883686088294452) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608643239) (lf 8265123229802647207990) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 7527046286980775231620) (lf 1035911486239457304) (lf 7231862348601457147924) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 702645109585575960) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 1035945573314510934) (lf 16040714439) (lf 16040714439)) (node (lf 1080995317645164718) (lf 963875881829974080) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 117110136316053) (lf 864785690750451723) (lf 7969930271034297679894) (lf 117110136316053)) (node (lf 3557187621) (lf 954846689523990552) (lf 3557187621) (lf 3557187621)) (node (lf 103367511432038389123694614) (lf 8855401020266358947884) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3383707) (lf 963886876946251860) (lf 3383707) (lf 3383707))) (node (node (lf 1279038238836817932) (lf 918836583665713163) (lf 7305793455477668479024) (lf 1279038238836817932)) (node (lf 106115691405495) (lf 810733703289798684) (lf 106115691405495) (lf 106115691405495)) (node (lf 1745101) (lf 8486466143189543338036) (lf 1745101) (lf 1745101)) (node (lf 3522875) (lf 7010438362724686807048) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074117765) (lf 3309935) (lf 8781325796003048243212) (lf 11074117765)) (node (lf 127005875364007) (lf 1008923970718318603) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135754527527676485877768) (lf 1080963977402253366) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9076843046387410583718) (lf 7822284280641524072506) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695879) (lf 954848891969896476) (lf 7453367392674450538516) (lf 1695879)) (node (lf 16040452263) (lf 963862689435271192) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353681) (lf 131952670654576) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507124760752) (lf 963882476215304264) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 84023517546404981246148614) (lf 837768490630152203) (lf 8191327230915257237530) (lf 84023517546404981246148614)) (node (lf 105015642841255) (lf 8855392002071987912728) (lf 105015642841255) (lf 105015642841255)) (node (lf 8191327264458147414166) (lf 7822239241346715402292) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162391) (lf 981902374967394390) (lf 3162391) (lf 3162391))) (node (node (lf 12953297049) (lf 981890277923356683) (lf 8560226103384309628990) (lf 12953297049)) (node (lf 5033730115) (lf 1035913683047874588) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926708973774) (lf 1035926878798266420) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3227975) (lf 8191093033839028895752) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40133852209157) (lf 3408255) (lf 7305676342096147333132) (lf 40133852209157)) (node (lf 792726454291169416) (lf 1080983764853276683) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5436448843) (lf 1008911880922333248) (lf 5436448843) (lf 5436448843)) (node (lf 16175145129) (lf 981886980059775034) (lf 16175145129) (lf 16175145129))) (node (node (lf 14026940553) (lf 94569274638347) (lf 6493992586751244533782) (lf 14026940553)) (node (lf 106114751766697) (lf 7896017195049270280216) (lf 106114751766697) (lf 106114751766697)) (node (lf 14698602707) (lf 8043600165833586163756) (lf 14698602707) (lf 14698602707)) (node (lf 135255098540210) (lf 1080983764853276744) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5972893719) (lf 1035926879670681652) (lf 8191327236412815376420) (lf 5972893719)) (node (lf 4362510361) (lf 1008889887871205400) (lf 4362510361) (lf 4362510361)) (node (lf 103971162662587912732344344) (lf 8265006135112823734324) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3227941) (lf 119855223963738) (lf 3227941) (lf 3227941))) (node (node (lf 2885984291) (lf 119855827861576) (lf 7969930297422576746566) (lf 2885984291)) (node (lf 55530505183301) (lf 8486484144393913319452) (lf 55530505183301) (lf 55530505183301)) (node (lf 1843417) (lf 8855301946572114755638) (lf 1843417) (lf 1843417)) (node (lf 3244369) (lf 7969849198544423469064) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1106053) (lf 3277151) (lf 8191327221019652587528) (lf 1106053)) (node (lf 95119098552483) (lf 112159246549068) (lf 95119098552483) (lf 95119098552483)) (node (lf 127008023109831) (lf 1008900885806055468) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029942616103) (lf 8043735279319965663286) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1155085) (lf 918817891967762443) (lf 8781559983183671934988) (lf 1155085)) (node (lf 3020201997) (lf 131950724382820) (lf 3020201997) (lf 3020201997)) (node (lf 7449731147) (lf 1080976072030158924) (lf 7449731147) (lf 7449731147)) (node (lf 69826572574799) (lf 8855355995265201438784) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46732801122323) (lf 11275427940) (lf 8781505945485701529622) (lf 46732801122323)) (node (lf 3691405331) (lf 8264979098121896673304) (lf 3691405331) (lf 3691405331)) (node (lf 972894631594852500) (lf 8486421102795223040044) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 69826438225983) (lf 1008918473428697164) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 102814874558611) (lf 100064618643510) (lf 8191327237512327004198) (lf 102814874558611)) (node (lf 1564735) (lf 6641602571436743295004) (lf 1564735) (lf 1564735)) (node (lf 14698504347) (lf 8855355988668131672116) (lf 14698504347) (lf 14698504347)) (node (lf 3473717) (lf 7453115184498247565320) (lf 3473717) (lf 3473717)))) (node (node (node (lf 872488965) (lf 3408231) (lf 7969660049559096819724) (lf 872488965)) (node (lf 10846928735012479320070) (lf 116554944118795) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852101) (lf 1080962877890625588) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805324288167) (lf 981884782781349942) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 253963) (lf 83571944439832) (lf 8191093040436098662420) (lf 253963)) (node (lf 7449468971) (lf 702645111464624152) (lf 7449468971) (lf 7449468971)) (node (lf 62127843418185) (lf 119858042536026) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 8855419045659984740416) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6641530511650192507012) (lf 918828891312324652) (lf 8191327228716233981974) (lf 6641530511650192507012)) (node (lf 12148162724) (lf 1035911484024619032) (lf 12148162724) (lf 12148162724)) (node (lf 122610110881943) (lf 981879285223211052) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260681) (lf 1008922871475208276) (lf 3260681) (lf 3260681))) (node (node (lf 10537361549) (lf 102261292744715) (lf 8191291214212866113584) (lf 10537361549)) (node (lf 864796144299327662) (lf 8264961085922410414108) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1826911) (lf 981883681524891700) (lf 1826911) (lf 1826911)) (node (lf 3309887) (lf 7969669054559328321544) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221798021) (lf 3391859) (lf 7305604284502109274124) (lf 13221798021)) (node (lf 8486322024707362447494) (lf 1035945571099918422) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 12175202411205714526218) (lf 954865386858905658) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 62129454243941) (lf 8486367067296275890234) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1140957193) (lf 963856087935844363) (lf 7674737328758622568468) (lf 1140957193)) (node (lf 62126769446957) (lf 1035920283473330200) (lf 62126769446957) (lf 62126769446957)) (node (lf 8855446076609906966672) (lf 7822230229749414133804) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 974931) (lf 112158642372680) (lf 974931) (lf 974931))) (node (node (lf 118207768879251) (lf 918833285130780683) (lf 7969759141945038684196) (lf 118207768879251)) (node (lf 135802505322663) (lf 963853889852588056) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 819754094939258932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293463) (lf 1008923972731666518) (lf 3293463) (lf 3293463))) (node (node (lf 15101075613) (lf 105559827677195) (lf 8191246189211708604484) (lf 15101075613)) (node (lf 13624713411) (lf 8265096193911231774748) (lf 13624713411) (lf 13624713411)) (node (lf 122610177982670) (lf 7896044233139708969014) (lf 122610177982670) (lf 122610177982670)) (node (lf 3408201) (lf 7674593206973476683784) (lf 3408201) (lf 3408201)))) (node (node (node (lf 9740205143286557491204) (lf 9060286475) (lf 8191120057635816423436) (lf 9740205143286557491204)) (node (lf 1044931881915957384) (lf 119856096591962) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 12248998395249496195084) (lf 105564391587904) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040681643) (lf 1035930175722520634) (lf 16040681643) (lf 16040681643))) (node (node (lf 1204243) (lf 100066833522742) (lf 7010510428015306260502) (lf 1204243)) (node (lf 132504104607917) (lf 8486313005409049673752) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698569875) (lf 819749698637578284) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 123153758814280) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268893333) (lf 98965107228724) (lf 7969849215037097885734) (lf 10268893333)) (node (lf 171528109342744) (lf 8855473066865280729112) (lf 171528109342744) (lf 171528109342744)) (node (lf 14564384921) (lf 864790092957876276) (lf 14564384921) (lf 14564384921)) (node (lf 3227943) (lf 1035951066443448416) (lf 3227943) (lf 3227943))) (node (node (lf 11476967587) (lf 123154631229512) (lf 8560262136579375169606) (lf 11476967587)) (node (lf 116561924366530) (lf 1008892086894460956) (lf 116561924366530) (lf 116561924366530)) (node (lf 6913040483) (lf 963870381587365942) (lf 6913040483) (lf 6913040483)) (node (lf 3424597) (lf 7674728314962298044424) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 8781650052977196253192) (lf 1597573)) (node (lf 95119098552453) (lf 1080976068271767559) (lf 95119098552453) (lf 95119098552453)) (node (lf 1035945575865442438) (lf 94569275310124) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 61029808136231) (lf 8855392018564662329398) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95118293082253) (lf 963853892201398296) (lf 7231799298206673846292) (lf 95118293082253)) (node (lf 792728653582860428) (lf 1080990363466727526) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448523) (lf 1008922876038611028) (lf 14027448523) (lf 14027448523)) (node (lf 110621361578709332299202606) (lf 954868680830386240) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 46732801187861) (lf 131952670761072) (lf 7969876227838769135638) (lf 46732801187861)) (node (lf 12148170899) (lf 7896071238244798824472) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 8043735273822407524396) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884026638398) (lf 1080976068271964236) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 837755303000948874) (lf 1035927976698888203) (lf 7969849217236121141290) (lf 837755303000948874)) (node (lf 69823350956063) (lf 8855211860285916020764) (lf 69823350956063) (lf 69823350956063)) (node (lf 999919527894007962) (lf 8265096207105371308084) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211577) (lf 6124985639985762959368) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2483134469) (lf 3178857) (lf 6051207673089068548108) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 1080980467862077524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 100066833006646) (lf 48933166948361) (lf 48933166948361)) (node (lf 127008828350631) (lf 1008906380545622070) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81605370723245044590002182) (lf 810733698323546123) (lf 8781397857995132813332) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 774711505085366296) (lf 11879702699) (lf 11879702699)) (node (lf 101553310987325458780586000) (lf 123156577419360) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7583965233) (lf 8855446067257749012544) (lf 7583965233) (lf 7583965233))) (node (node (lf 7822230220957683957892) (lf 963864887586111532) (lf 8781695096670051434518) (lf 7822230220957683957892)) (node (lf 1499191) (lf 8265060162915189489688) (lf 1499191) (lf 1499191)) (node (lf 122609976631495) (lf 1035922479141126188) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162383) (lf 116556689080404) (lf 3162383) (lf 3162383))) (node (node (lf 10537312397) (lf 1080966174479351866) (lf 7969876249829001691198) (lf 10537312397)) (node (lf 105015844192430) (lf 819740902544556060) (lf 105015844192430) (lf 105015844192430)) (node (lf 53332690001999) (lf 1008905279289163828) (lf 53332690001999) (lf 53332690001999)) (node (lf 3408193) (lf 6125012661583527231496) (lf 3408193) (lf 3408193)))) (node (node (node (lf 188423) (lf 3539315) (lf 8781343810401557757964) (lf 188423)) (node (lf 128104447402149) (lf 117656804900950) (lf 128104447402149) (lf 128104447402149)) (node (lf 13758980291) (lf 102265856491578) (lf 13758980291) (lf 13758980291)) (node (lf 1621357445551800420) (lf 102263037689914) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 5435957257) (lf 1008892087766876188) (lf 7969930269934786052116) (lf 5435957257)) (node (lf 91882494649641645491191824) (lf 7084324427007554584600) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5839167571) (lf 810742497637990444) (lf 5839167571) (lf 5839167571)) (node (lf 679987) (lf 981902372551442504) (lf 679987) (lf 679987))) (node (node (lf 963853893275631750) (lf 963869285364187188) (lf 7674728330355460833316) (lf 963853893275631750)) (node (lf 1107989974220161190) (lf 8265123213309972791320) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 48934106603545) (lf 837768491569725492) (lf 48934106603545) (lf 48934106603545)) (node (lf 3277083) (lf 8855473100950141190230) (lf 3277083) (lf 3277083))) (node (node (lf 15101075601) (lf 1080969472745799744) (lf 8191291225207982391364) (lf 15101075601)) (node (lf 14161600707) (lf 954848891365916700) (lf 14161600707) (lf 14161600707)) (node (lf 193520556818520) (lf 8855274924974350483510) (lf 193520556818520) (lf 193520556818520)) (node (lf 3195211) (lf 6494019600652427411464) (lf 3195211) (lf 3195211)))) (node (node (node (lf 756683911430455428) (lf 92369178386456) (lf 7305766414088694906892) (lf 756683911430455428)) (node (lf 10994466657705893576714) (lf 1035951068658057312) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13758980293) (lf 119858042454088) (lf 13758980293) (lf 13758980293)) (node (lf 15973564586) (lf 1035930177333149754) (lf 15973564586) (lf 15973564586))) (node (node (lf 82814444134824463330082835) (lf 105564391661632) (lf 8191102048734865047574) (lf 82814444134824463330082835)) (node (lf 132503030800529) (lf 7084369463003828371480) (lf 132503030800529) (lf 132503030800529)) (node (lf 1531272257522516036) (lf 7527136367765052981292) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023655) (lf 1080990361923141704) (lf 2023655) (lf 2023655))) (node (node (lf 119307280507017) (lf 864791188308672523) (lf 7305793449980110340134) (lf 119307280507017)) (node (lf 1414164371814629418) (lf 810740302372831260) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1008925627905638552) (lf 981883680853655604) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3162411) (lf 1035951068054077536) (lf 3162411) (lf 3162411))) (node (node (lf 12013854883) (lf 126450682888203) (lf 8191291228506517274698) (lf 12013854883)) (node (lf 954875284410613892) (lf 8855473069064303984668) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15504007363) (lf 1035927976699035702) (lf 15504007363) (lf 15504007363)) (node (lf 3359063) (lf 8781532959386884407304) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p39411 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17496b539b8d7613029ccc08b26414e5e162937ca72b03c49c153938f961cc29c8c05d011a1cac9b6531980d24c629c7c3d108b54bee97d80bea71b0acc96e538b9ee6101477853898f9a1f7e43387dea70f024c15f80d2a6ff0d1411f473f80ba02fc39f88650e6201d4002822ea5fb03c40f145cd8e2e17323e7c0bf25fa05323a1c0bf0e7e1d0c43288610e621f3c9bf8406a70b48c4262446f88de13029c1c0690582034a9c0c05d26ff001c03a537d81e2034a9bdc4a30bad4de61a6877aa6ef0d349905375885e1c9a9b9c0c706154dc62ec85caa6c303742499360a6db122c02e83d126d94dbe02e936d885e10229b2d365017d4dae3f584c0a6d31ac417052e1a5c202fa9b3c0e501a54d963a1873500e91d263a480bea6c71c5c1d65361886a1c9e02e8726a6bf1cfc05f422f845e08e29aec16b0ef5215e43488570dc14d6e1cd8c3aa6b31b24185535780ba00ec03852e78e6a1e3a3bdc05d2616206c3bd8237001e0014973530b80ba1ce43ab930aa5f74bec11e53558e2e0eaa3dac84d0f694d4e3648306a6a30a34181478790361e1a9a7c53b0ca54d36033853702bd1f2643087c8a69708ac0fb82a28fab1eec3ea474d8d8a0c2a3a0c741017d048e3a68122a693039c181427d86fa09f29a3c4e70b72161a9a2c5b91ef54b3e03492cea6870b0c1dd5341811609f299fc86f0f5321a43d44785909a1e1298cc639083d0a7604780e7053a4c6299ec2c104a14cee080817702b94b3e16092cea673161c931c86f101b21a440647478e8e02fa3fac807104e21d23dec8690fe91dfe3bf926305b11e9e3de87a6a66f1bd42e0871ca66b097c387533384d21c3a998c31507420e0296ac0e525a91d363a688670e654cbe0bd8080a65b1294069532b8962174a976c0bf25da1e02994c8650efd4c9e2f38552a64b07c430f823ea64721843bb473590c21cd2990c05f017e4bf40a9531f90da1e9a98ec0f30be607a298dc781260e0b7239ec8670e7921ae96c82dc8e5f1cbc435871ca633013c054531190ce1e0297dd2fb0eed4bd603093108ee717cc269472d81b20a5416e472b8faa02fc39687488e4b1dcc3bd87250e561cc43e992f4a62f1d0c05f4727817e1cfc3a187250e4e1cc43e792f5a5ea01d298ac8610f9d4c4e3bd881b0fa54c460f88238a61f0f44292840ea61b05ac96b525d808e49723a9c05f01ba05ac05f873f0e861c9439387310ea64c2e0388003029548ce0249232a5ef4bdc05f53098e7a4c1e433878ca60b011c0405303812a4c0624f80d2a5f34be405f52ff90c21d4a97ec75325f721843a152f98e8a49640a552f78e8e0b7c3c8c72b0f214bd60038408a5ab023c0dc92d48e9f21943a752d780e202fc96b8730a5e721343af52e3a5c61dca978c1c1029501f6032807ca5df21943b9407b80ca01ea3adc8670eb51f2e43287caa5db219c3a052eb85864ba61e383baa5c34b843a341a38122068a3aac755109a1de2973c14b00e24b963a792e390ca1cc2970c23725bf1cac3bd422f8ef602fc3958746844f089c00e822e834b02440d252dd83e208da0d2c10903494b6e16c92d9817e1e2c96bc8650e7d4b5602680a8a5a703141df52d180d20b34967c1f504a102060328080a59b01a416681f504a54b2e0259226a59302440d252c785a20eea962c5730e214b0e0ff82010ddd4b06336870ea57f05641b152bd831a06aa3cac8690f294aee09592b4a57303cc0f352b78df2101429352b586320ce2959c7030e214ac6435872f255f207c2ef52ad8cd21c3a955d2950bbd4aa69288032a54f4a6c1de47bd8e5e1ef2952c5df09be208c951c7f70a014a8638085770e214a7e37b871ca53b04ac94c529b81a2175294cc31b06714a5e2ee92958fea21a4410529386364a460978338a51f1384280528d89be140242cc8590dc14a2e3b387f790c61fda405c80b10da1d8a944c4a301e6034a943c669250b1bfc38752839026209c3d652818fe649fe436880a8e1b19a4386527d81e20c0a93dc52724f31fcc3ffc86d0ffd0c0618082ed01a549de37e8563029214a226dc2c90515134626880c709b549d62ae927389be13fa844d089052a46c20fcc1f903ee0e4a938c5470a7e044a937c06501da099c03d526d8b52078a935c5ab03c515561ee8554a4d349a4808842d200949a692f90150862400a933c2dd24cb1dcc931c8650f151ec643287b0a4c3031c0f1525f888610ac804524b80d6492a92ec06501d6060403e525b8fa249664268754a4af106c31ac62d0c6a1bba92ac31b066d494e06580cf006549460fc81fb0ddd493e03584a70831493638085d0a4971bfc3808420a47f0194079923ea49312c406952478dc61ba42a852458dfe1c4a261c48b0985490e075817b03c549060758065247f061c03e523d820204e291dc5eb2473128c26c52378ce248d637f8710a4670194135807ea4631f2c43287eaa45f049410d80328aab025425384688a9f1554372854e8bcb17940f1521f812a0f5c90f522d894248ae03583d5083548a625084d8a44f0194077807ea44b17ac25185d2a4470194250841aa4430194077807ca43f11e424f8468a43b128420c521b83fa0a2a416c869105948663229212a42f21b443544ed82220682275c4eb09da00ca90ac31507320dfa909c1fd058e0962908c5b909ce1612907c4050895) (ReplayFast.packedGroup 6 0x12b429f84ed0b3207542e7546d80be149442f925b02a551ae01e80dd088201d2a34c5fd0cf5519e01e842908124e4c0395097a12e46cc21f91aea12f10a421991b0a117425c30f908aa8cb0114055546382124c1a276c59909d9518606385fd27d9517e35b86150d354d4e1349352a8bb0d1c0a5545b86060c243628274a8b3043c18d819ea88f03b40259446a8af040c0d9819ea8ab089c114831d0671514e06d804108ea0272a28c4430cc94c6e14781ef2635513e3988074a5c3022403082b903864b821b2c2b303e20df41a68364a78318149e04641805e041408384210c7718ec32086ee87bf0f841ef86eea89b1f5420352ed81160ad41be92eca8974b8c11c54498942106aa23c26d00fd5116257841aa7ff4ffc11d544386320cda9acc0f526b151062568420a87f1cc49779436a87b1cec3f884c4a8771ac434d53e7856607c40458061262e1d1c991878727cd50e616286c5060d50de1a2938ca86b019c069543381ae00dc038543181a2134aa17c5eb03cd50b61be81c3032150ae34086eb03f60ce4115542985864e92a13c1390282041419b54258d5e508e2fe8680a8430f34203541f8d8a1c52a0ec6a501a5506e3dd877ca83304040b254178d121a6aa0ac0672785504e309841aa823057c0178418a81f012403f540d87b20ff2a05c01b00f94bee3c892faa81312c49f6540787aa1062a02c33f04794dee2c0937a86a30d641a886eea8070ab430b94018d721a6a924c2d124914ffe989840ca7bf4f7c9c653fd8f461de21bfc31306fd4fee3588670a7f3151c20c4015a4b200529fbc4a109a54fd61ea853508314fce01883faa7e3111403c5267855a185c35c926704714fbe2928152a6d7209c9b553ed85a21aba9f5c6810c0a08b29f4c3d508414f9e11b8283067e0dec1db53e58a32184c21053e38e6a01d29ecd3d903c14f861e68408a7bf1de43d18370a7bb0b449edc4af01a54f662d681e8a6370aac98d827ea7af0b441de53d5900e21529e9c0e300fd4f461bd83c1076d4f3e1ea83fc8eff022c14781ef0efd4ea60b88070a74301243a2539181e6078a972d2e500e10f661ed83d90ddd4e3e2d284d2a6df01c497292f0a6c303ac0c0804700f54d7e41285dca64b03cc269530f809201f297dc2e10d120b62935c5f109b10d961418783264608da1aec35d0dce0d92934c23d24bf4c4c204477f85561dfa117c061045d495e03092faa45f01ac92b486d808e01f2434c08d26c1219e24993908e4b018c3924865825a48ba3bbc0610eed09f6045827c90c702349c745cd893a1732430c0632649217e24a930e90bb1954934485b8b6649aa42cc5b124d9214e03593a090a301ac9d4484f891a4dba426c44524bd01d602e807480e30174038407780ba01da039c05d00e501e602e8078832302240c8423780c208da04ec087013909fe045827e832702240c9419581120652205c06308151026031840888af023422b440780c6101a207c063081d1036031840c8477018411d423f80c208fa11cc061047108f6030823c82a7017c0a9414d80be05320a7c05f029d054602f81508297017c0a54455811a115222cc08d08b1026e043809a8507022c141445b811a116a140c08b0501211e43188589073218c41c480390c6200a3b2c8690ec9210643088408f4321843d0476f90c21dba413c86526bd1c8e43287228fbb219442347c390ca1f7207fc7c301fd1ebe3e187ae8f371f0c3cd476b8f861daa412c8271049204e4138812900f209c40347fb904e1fea3edc8270fb51da641387689077214c41d47e990a61fa23ecc8530fb120be429882e8e5321b4394483590da20d23ddc7bb10a121163dd8844903b1eec40e47f18f761fc240dc81b109d210e40d88428f4b206c3d2477190361dc240bc84d102d202642688088f4721343d147c790ce1f1a3b6c8670ed91b8642f86e090ab2174370474b90b61b82394c8550dc103fe3a580fe802b1ca400a47238e4600529e6c37d03860ad41d3538d80c24e32978c0fd00be4bc29e5c0e3008a01ea98cc4a126314cf6034933ca58b1c0496244db8126136a90ec06b243948a60779228a47703cc91d4469812a11a2057c08f015d02b604780aca43301a490c425180d2094212cc06904b10956034825484a701a4129425780d2095a145c0930515486e049921a883701ac20d415d80ce05720b1c06702c5059603381648107019404140ab811e02aa054c08f01510586033816082bf019c0af44ed812213b20d0c0910341067e048819e883b01ac20e441f80d6107a20cc06b08311c3637f870ca49f0f7492753c981de48ca9e3c04b2481484e0349212a78b0114071807ca7870b44996477f8efe09fa99dc06726754f063018032a74f21343d18376a60f019c9d34781a60e1e029dfc021005e106a3afc0890ebd4ef62f984d8a77717a40f147858bd20792210c06b08411d7e0ca82830f0a1d7a9dcc0f309a91ede40d87b6a6bb03749ae53b782d6070496ec3490ef51dde15c81c306fa4b741d6877710c21eca9dac5c11a511f963dd87e4a4df012493753b381224e929d8c02f00360ff203fc06500fd4ebe0fa8228a5db4bb414153ad809648829d5c4ad0ca54dfe030937e8e8b03ac03e40bf8e8a02fa9d4c0f50942034a9d3c17b02b94e9607a93a38946034a9d0c26d00fd4e7e3648670a73b)) (q (ReplayFast.packedGroup 6 0x16c401580190b660fe406580c109a624ec471893f113a24da471c8e3126524fe25a83ed23020d2488e493b91c624ea18ac31511b224fc471c5b32a39236645c8315117624a4a8588e30b464b144f688d891c7238c45c8315117624a4a8580c11372251c4f6c0cb0122292c2e78a76937322eca85808f00560064a94893f145627b42d28a0f01320fb41fc8991a08e0d2483248b9862a032c060808f0056006445c85a32a52169c49f8a5111b228ac2d283f909a6283c4f6809907da12d48434947a542078a45cc31511721c3c0648095012619fc4c886c5128d264606580c9012a024ca124947877e0f2245cc701149629442dd8a62862b0c5445c85a7128d250e4a1904b08da411a4a1c47108e6447245cc315117224a2476c1cf0afd22e628c88bb2a16032c06483bf0baa073c45c48bb819200a412c8943250922e604980911176234c1d0837d1172052488343158a3224a4a8580cb019200a404889b90b9e0c5437f8259077e251c45d88d3074226440c688ec91a7444c1a49178862b030438883150af6078a18ac70f1286146406589b90b9e24a4a858091062a234c5198a2f0b7229de0c688bba1d20d248a04315aa1624a44dc88bb0e1e250c38885590a32032c2e78315128f251c53385c71515251e2dc85c114ed0c5637e83152a1603240478947209a0d241a383bf22f1413626f80c1012a024c294910710020a441498857221243d42fa868304d250e24a3d04d069241a24a1c0c90052094433682589177146406585cf062a02444a388bb1276250c0c684e10b72161c87483472a2220524dcc5a513721694a8e552981824a84a93c5a703c554962ba8810aa47485c38d552190aa1fec27f551f8ff62152a8ec68f1139546e348871a937324dc34589488f2f20bc3cb495d8d1a26e2460c8f5041a245a44ec68d143522262b4928e90fb21f44608889023e2272460c11b0232257243ec87d11820474469551989be157c28055178f361ff24c8ca7707422642a38c49328e1238e45d868d11c55456047809305ee0a8a4cdc6870d0a286a494c99b1251544e3d287388247035c0918070aa231ebc1c0499b8d1a266aa87c5bb0b0d54364238870aa17009c0ae92a102c9542616381fd04a5541e16081f504b6094aa82cca119160fbc63d46d58daa1b6c293420384060814377550381160aac3a3550183ea097c12954ff89260f442079389a712116aa7ec5e90ba953ee03081ed0e4553e624b83d10c3e103aa7bc61f081953d607e87cea9e7023424a8826a9e30ae40e59316842307b410854ef825a0cf2a76c5db0b9553ae1c4819ea9d31bcc38d54e7895e107aa72c2bf0532538e0fb828aa9c303ac024807aa9b3019ca6c54df80ae503250bd4dd13ce0fc450b54dd87e60fb44fc54db88e211b4817416da06e05b481054d980d6153aa6bc0f301ca40d2276c48d085e13b420650bf855a0ac485f54d5888a10ec88f54d38c8a0962a68c0930592034aa67c0f901fa408aa66c10f25911f3e02f87cea997015c01954c98bfe1c1c37754c785ea028415154c5855607bc147827ea987126c30a8408a98303440638253003a01faa5fc6bb05c152f60848164a97714d4a5cc4ad083d10062538400a8fb0e2416483b6861b0e2426d4305861a031418250fd875e0c841c64aa5a42e1c62547c57d0e292a061a390fc94db137c2ad850091cf137c4734a5989be156c2e08a3da556140250ec55b13ff17044eed2b1266d267e412887491cf156c99b850111631fdc438482982560ce20a0c6e7067104ee0a0801b027511dea5c8a3d08ee267c4738089010e15644148a810afa15d44588a590236137c0d7928b0a0120a64cf88e70112021c0d6876b10521d9c3fb8559133e239c55285df0b8229642bb88b113fe046c547850693771d94410499f88ee169c5368aa5011202342ac899f143a2a024cfc5a714da267c0eb89dc933f15645528089011a51f4540857d0aea15e44588a59147a1bd426f85c728f6203c409880310ea14a438e814302920e5c1cd899f1376524e381832106c151f655285590112023450ec5bb0b122034a3e47e985920ef23f3c4b10d5d10061ee841a87ef0fdc00f840088ef27fca5c8a3d08ee2a04a4985ab101e28743fb83ed297511de044808d010e1fa4a3d8a6d0b4a287425a83ed08ee1f9c3fb94bba4ea2964408c7010e211fa6046808710221fa4a5d8a6d0b4a287425a83ed08ed52ee40787f70ace138427f8a8f87e22a3aa5cca8f0b5e1a2c50e54b78b76177aa5ac31b072552ce2e3858ca963137ca57c7bd09fd52b61cd8382a9570c6c19d54a98e12155aa53c70906c152962748516a9471c240ac8360a9430a1c1c947ab8fee1eaaa4fc7bd0b82527641085dc8b1316ec2c452a381120234a3d84e12546203a1c2c6df0709526e16483baa9331f1c3f65497843a510aa4ac11f035d524e044808d0b4216a4536947b1479524698f8762a91f0a1c33e548d850e0e32a45c28729130c6c1c6548785ee1b3aa42c3130709520e099833ca9030bbc1e4547f8112021c0d6547d9042177aa3dc4e10b1551e61648389077d51de03087d3262a4b7c98b800b047151d60468497104d4d9e0479366a8e720ec3a5405180a202aa1d6c37d075950be079942e8e7b1cf43e6507b81be035c06e907aa8e30f4421a946f881213b69c9807483ab) (q (ReplayFast.packedGroup 6 0x8cc2fb80db00b600f41f580750e621c8c18b84e52a72177a0dcc43b01b7009400b83fd02d6033403580672242446421789030cda19bc4fe87e70c3e448a020c19b00d2019c8cd85190082036c0b5954b21f1036e01e843b01be01ac034806702d643ec03a848d079a026e39887cb080d0106034806502ce01ac0338021002e3f547d6848d02d23e7c09c81b9034e3e3c06d954b1fa6108c1e6804108ea101c39e809aaa97009400b83fca337228c0b3857ea277551489d501d80ce01947dc901d0692466a89dd54b2275551e03580652a8e47ec2239006aa97066c032870f23fa44a4aa3c42f085a4072894c06b00ce0194803816b225144ee035806900ce2604aa3870f0dfe47f44fe90ff2252186489d554993020dac4a95547829227aca9ec7010e1d54d608e85069313229c25d88b29147228c0cd806b00d2019c0328989202e44dc8cb91f5069210bc9598980951b240c25d891c914701ac03388a3121e26242a7890b0ac2240a451c19b13121c44033806b0a9e033c06686ff0e061c5433786af2a6a228c5468445140227f43498a04aa6b26344f5842b111d549e381953ca417482c3809526a8cf0f34a3344e98e0213a2a95d52b0ab6159c4f5552b93e61574526520baa56549c274920aaa57229ca93889309d2159c44c5527aa4e54ac526856d13d554ae2b1856513e5549e45388930ac2227a274c06b00ce13a42a9520ba41615ac2b489f2a41728c42b689e8a3fb033c38085d4914701ac0338065202e3ee428f90068337066c4518710951b01ac033920b23fa147c89e48a383362624033806b0a9e033c06186ff0e061c54a93866f09b22a34451899caa4f242c48188f7123210144474989819e20442ea419b8336549c4c45529847e1d540a9538f819e030c9c75527819e48362e9920982ce030ca93498980ca066c0b380671312030c067885b09a5466e30c899ca333033c066806b00d2184c357918ba41246648c586152335482690491fb0c2e47f2904c6190c3e48324c4d13102d6404a0cdc989033615649048577114e22dc37985dd103e485c38c86931166544e337887ea413066c4c480cf0baa2a3433786130caa1564a9a8aa58af621fa546c613019e0334061806b00d21364357919123e2187c9044989833626244578669115526260cd870b019e0334061806b00d2019c0328025002e15ec2bb85d513122a3426c901323e254ac1ae836306420ff41dd91df078200f421483772a2601da546c66f0cd224624c4c0cf018601a40338025002e228c26c866913fa28ec54683fd07e246141a49120914701a403395288337228c0cd48e5954a207a451c5770af61564aa29285114626244ce48a3a50a551406785770baa1564066806900ce223c47283bd11a6551caa486fb080a228aaa4ca05073a270aaa3c9db073a2a8a472c0cf0aee1754447857b0ab21c3c37386f10dfe228caa3840514fe28ec2ee88210f7a073c0c18a6d11ca0ce408f896caa8f15ec2ac89e913e6177441087bd039e060c53688c90672047c4a948a3819e17540348a5f149a295c2ee881f242e1c6430f86152331223e035806900ce44a41a4918a8bc34d7c38e419b8ab2033c45388b72a8a222c38786e70e02227c2ea819b072e551a0cdc8a7018601a403388d30742223c1c7818b03c617840cd8821114620349a35547a53e4d7e9af8874aa8b1c0c38748bd85320c0a43cc8bd10f1550e93c84feaa8316c40f1553f915e224c202889e91e723dc43f836b11e554f6034806706320d8aa9dc87f11fe0dbc4795539908e208a455c8b30d0a22aa4c4c98113262634a978988aa6f0fc48bf553592062464a9a8405121554d648589071226137c1f892b708961f64402553394021a144fc55318d0a2a329eac6f927aa4adaa97c4df256e1774a96c7ff103d54ae4c0898d2a5610144ce866d11ed54ae4c4898100d6009400b899707fa0fc48e95529a3220d24898551d8b2e11a2a88c7d31086198aa25c26d0105508e00e8250a6c71cdc3e8842f080e001c03952dd8cee19e4324517d855a08ba8bcc16b25b9454e3928238a2830f342128406a21307b4883c2bb0471440e09e85b1026d43d69f187eea1d3012c0405065a4a6106a826c6392a01412e063817d03d12f661eb84688b3316649644a8ba586094253bc3c305c1299e2c1819494c7072c15e936281fb070407e815294a3017c0e48746949713c41f2c3e50ddd28be082801d063a04da0bbc17702bd28ae2cd8554942b0acc11f4a0f821a150c0b249f7838e054a467cf230d163e0a443c887119e2adc08e8bd8919f046408f8b4a910f2bd45d4811b1b4121e643c8899023e221a45ec9f7117a047446749f7823604644ac49ed80ce057c01380d2901701a4129802901a506b640581ac93731c2437749918802155a4aec7090a9916162dd8584928f05d42f1493f83624a2c282493b812a024ca114937862a545445c86710e1d24ce047809305de087414f492d8af61c4218ac31512ba24b2494d44b00e9238e1a391529177445c1a29102862b22ec18a48d9869245f245dc5ef0e2222e604a80930dc61a0244ec11b2a310c56494950b01960304047802b003222ec45c88d90b620c5440895290ab216cc26983f9113a28cc4fb8a67142a13841f684ff13221fcc93f858508e2250c1a49180913b542c49488bb11b2) (ReplayFast.packedGroup 6 0x1c29d4c0390eae496496f8737047a02cc9d4556386922602ab0c6ed06c54b3e12d92ceaabf0f34205515387fe454a5e6c1ed046d28560f88a1482e705cc7ce4895885e3e8a42ec89510b9213644a9015109a40624b8cd831db2047c5e6489592e22252aaec11f11cd556e1f983f118f116660888598aab302f405d82372aaf1d540a855558862186411d87790efa49643ea815101761032a32c1ed057208da071c0e328c9554e13482992aa307dc114554f8dde0f64aa6c6010065551e1ea921c88ab0f3c2368454aa870e4c1df553b8c625112a9cc2b9068a495a2cec1110b3a4b22a89c0eb010553d6131863304ad010e02184390c1a0fd2a6ec4a90b36174aa2cc60308be19eaa25cb7d171e08345bf53d981e24f6297ac1f504b149e614382a0a41b1b8c374826325860b04129421583da08dc10a876d0ee93ea67d4816b214947f6025807ca33703b4a25519981060204063801f0831441e30f9106954b019c5528429085e447289dc423202544a627084fea2431ef441085e2a1f307b48be501d8bce16042e74fbf867e51f27dec1c90a4a05321fcc479243e168c1fc4fb987e215748ea4fa39f4610ec22091f29f47474c22391d89f33009400b85a50a1e0fe27c7c06b00ca3e3c7f99003087240227c7c88f1ffa108c80a4aa580ce01947d88a9388463ed2447c42d111d027614a809c951b1a4c3114a3f8d260e74a744a358dda1b9c2ab4a1781ba0ab441387cf0e62000c0384a07886210f47f949e793ce475422491d893cf10fc22091f6930b10a421a843323c925c6219842f086a48124b6c1f1045d259e15992f492cb40242128ffc92b3004420749538a26552a464d00d08e63e62451ca17140e0fbc51a46d58daa188a44ac895088a111c8fb4895a3de11248f9488f884e3fda328c6e90dc6154a326c7df0ee90fae15c937884671944371864c83730034207419b8dbe1b6429340db88c219ea02dc1c129e9010644a805b0082228c0cd81b90cda19bc44783eb01b60db4119857b0aee254c25d88c892a7009400b83fd00d601a40338a3f15262a7c52d83f1080a44641a4917e87d7066c020889500b606e4337888f2a4e0fac119836f12e212ec4b240db81b6264a1f5c8a30aee15ec02d81b90cda2254385855900d2019c1b18959061e0fac5188a4d14f229fc26f89e687d7228c2bb857b0336225402d81b90cde19b432a8559097628fc5498a9f07d626141f885f71062241e1998610911f274425d89de8373228c020888f12a6241c2bd81b892b3228c2bb857b112a016c3858559033601a4033952706c625944ac895f061e12ec26f89710cd2259c4b689e78bee4f524a9c167120f54eca9388f6911f010444788a3154a06e644a805b114615640cd887f121e241c2bb81b91226242c48c83f109be550c95b489580b6240c3379532911f0db447f43ff80260014a37405b8082030c02d816703d1016e1ff80411146033c066806900ce55141de8a051302270c449839d0aee175446940418082228c0cd805b0af6229c44984b50b5e22521ffc19b0e1e47f4aa3405b8082066c02d95450e1e1bfc8fe954713ce27f44c0888f12a6037c8cc86b12a8e01a40128017091a2a3403c873b0fe2130423583fe951b47a430c918493cf551c4f489fd1302466444786b1091a254c06f803d00e61cec3f894dd0981254e0348065203a3f6a02dc19b0082254c02d81831145262626f92b691931a1453c405b80b6066c012801711920ff43f3498595062a7c52d84df256e49e453648c980b601044518559112627cc4f48577254a27aa02dc0410782066c02d80df007226140e7898913ce01cc4648a018e6e1e8c1bc49e7833601ac034842f0876552c8bf49898072037c0358067004a005c03887370f460de41bb834907fa2324217843b223123264f4811f11912616020819b12a721fc119c66f1312224a02dc0411146016c44989e90aee073c464811f12a6549c19c94590466033c061806900ca005c7ed8fbf0b9e06a47c785a5015508ce4c080cf00ce01941a4823280b701040cd805b2a26262202dc8a30aee016c0678065004a005c2ea83fd1ff5016e0cd80cf00d6019421185d5200d010645180cf00d601a4033913b0e1601041b186ed00b648342ab47e780d61f9c217843b21991f9e03580651f4a108c7d1405b82ce016c2bf88a280b7019c451806900820d741cb85590336033c2b985d500b627cc4f589dd14090fae41285de80b744a40338065085e108c7dc8ffb02d2144c7d540419146066c03580670082016c1f5842f087605c40b590a10a2644621f5c0412276066c4f989030cde280425c85af13cd0c5e09981e280b7228c020857300b6260418b89ea80b7228c02085732276066c02d84b509760fac18b85af13090c5e0a4831687d7296c337890a862f228c2b980cf00ce0194119c5d51f71016e035806700ca264c52681491f66243c202866d14fd010689d806700ca009400b804100b60ff418b899313e628c41198a78862f009400b819b07fa06e418b8981120627f433780cd00d6019c03283491f723ecc3f3861f1f790c5e033806509760c5c33788f7120e08cc489431780ce019451f89a1152608ce1f883491f6106e633686691519036e25d89a080b7066c06f913b0082228c2ac81b910ee27cc4c089e913f2240c33689fd0df6)))) (q (q (ReplayFast.packedGroup 6 0x30e2b34d66916be171c5aa56c996ce5b1e2dc8b5cad8b17042dd8ca89c9f393c1d08de4ad873c0425a8f26ad8358bc6108c2506da2b02b5fc7032d7d041608281070ddd5afe192835ea1c730e48718c76ad7b0e84469471fa42e1c7ab5dc1f125d959162dd9644ad73019c1dd835cad6f12ecb158ed0ad130e74b444f2f8762034a76ecedd2d6e15ac2ae8b5c9dbb3cbc5a885651db95ade774855f16752bb6582836915d9596eb2d8d9aad6b195438a511d8e0a192a7d8d11d1f6210bc88c56b3818a0ef2b58c6e70e215abe1f38328ad5b0f5420e56ab84ee4c3c13856a989c2137c7a656a789be32a2b52c2c307795a3eb478336949713c452583e6ad47138426f8ea6ad433a946d383691c4142268449160ad3f1bd436f8718ac47139cb1153398dea171c27393390e315a7606385d6ad3715f438856998d1a335ab4bc7050dde55362ff954cad2b586c0195693806208a236fc7f50a51161e36f8586ad231ef4af4568f84320884019568d882e194a95fc709257d5a2e27894c8ad1316eca879263253d21ae07086bb056221aab11c6fd2c455a1e37b86fd1ead588e0a49622ad0b083460f568387e60fc476a5623ac46161ab40d51f0a0959fe2b98712acfb0dac5b7567b8dea139c2e393390e3959e62e394b324c6561ab3bc57f0e2559d6722836b16e959ce1b58e1e96a7388c1b58b52ace34ac438e55d98ab65762b37c053275d59b636b858691cb23942ef566b8b7617047a653b58b764ed2b34c5bb0b822d4ab17d62f06de0da456156679d8e0dbc5ba566586d238d2677c36919dd598e1b78b72acc30da45845623ac4614a2b2fc06b27b559766f983691af1596e1b48e14acb30f7c2105657822a1564280565586d231bab29c5611af5594637e8528ac9f031c2ea564daa5a177aaf4c82110de57a2a91c3972a461fcab25c4f10ddd59262b3949f24e9591e38787150e0215fab22c3ed096a159c94b9128abd31bd42e095e8ac871704adf5627ac4e3a6ab20c3691c6d3b961c987e9071d22263798ee48f8b0fb493a4723823a22221fac7230f8a0fd2a87c4e12a1d58fe193838cac7b1064119563b82be0d72b1cc4b9097635e2b1bc31b02660ce2b1ad6351b7a16e46d956358b8216ec6d44391871e0e440498328ac6702440498390ac6303040f44329864e0ca4019562f958e0dac61e4b2396462c2c1b78de896470da41b58b22ac5b15ec38a562b897212d477755778b8e55dab14c4af0831589e1b48e16ac4b15dc922c66d248916162708584ac47200c407562182ba155ab0fd1df23e210a480955d38b76574ab0ec39d266d3b061068c169c7f38fc1b48ec0ac371c1c30086eeac33083460a5617888610f421891d2ac2b171c7a856138dd60e32b08c7072a9d583e33782fd04e1583619087030ddd582e1f69280ac1308346055607823a1402af4c7192bd21772b02c56707e213fab01c3d72b5155ee125957a95f7046c57d560190861f4aaffc01d267957f62e08718abf71c0c1af55f986221bec39455f785fe1b4aafac2fd079156be41288070ff61bd426f85c12b5d57ce3838362abe315dc3808712955f047455755c3ab860cd2af7c70902b21542af6c7032bc957ae1cb838ca55b1c1c95655e98966579e34886ca815f013c05743e587c60f92af2c66f0e1d578e19083af071d55ee383957aabc3013c05547978f2e0cd2aefc0e90155568624f95a0abbb19a4ada55db85e61b4aaecc3f324e5575e08f92a2abab1bfc32955d38b823d22a4ec80d29395746017801f0279573e00f822aab9b0bbc15355cb89e200caae4c6f7073a1c6aae3d28328f5571608481a0ab871b7c28055c181e61362adfc6f30d261c62adec1830e2956ee0c18710ab7303d418555b7830e09dc14c8274ab6b1bfc32455b398ea0da462750e386d2314235ac6bf0d6a438a55ec11f023a2af2ad8c0c703cd56be27f85270846177242ec4f30ddd213642e884ca5031384940947a8b0b1614940d28109fd3d4e2e38f52ab5b04041b155ab89e6056ca5455a980ae0ff2ad3c3691c615696070936aab4719bc36955a189561b3aacfc5c10bbd567608f8a6cab370fc493a55998832194a890c55b023e4484536559786d2391aacac69329d1564e5f8868517e956466df958f8d0a370aac6cf290ac23b62a78c5670ab635f2a76c2f707914bb60e192ec951b1bcc546536381be4d8a53bc2af14ed52fe07094bea8db0184a78545f891e53b2276c0df09d94d760e4946c875b0ad41d649e78936517a320c4af0c812256156935c90cf037c433409d8966225201fc03f0139223e21a888e930b26144f34a67838a299a108c03b042153de24d94f6ab170b0c9be535381ea4d4aa2ec1c728b952ce27394b284fb0ad413e48638926218a2e6c1cb0b99218615b886090bf018c42f555380ae554a22ac48b08a956260c39512a9eb0b04a7a54d3859e534aac3c39d253d214e0768852a41b18bc90644e98ae613a29e9c04527a5486e163921aab0b015c1fd466b8cd6106aac1c17d24c1560630f9152aaff02240459484aafb0b2c06953f5895a4fd2abdc32106bd55e608e9518aaef1bd438c55758cda4a12ab9c2c104ad55c6016801b045555be0fa8254aadb209c0068406aad70d245e6556987fe08eaab3c6eb0c9d4ea61a4816b01f200e49d4814b017202c4ab2c23d25c6) (ReplayFast.packedGroup 6 0x2440799300a73703849cd536580ba4d92ba7c63924555d360fa8250808711b4021574b86924e32b6fc48d0a3e45029d1c0ef00ca4e8ab5cc3dd0cfa17f4210553781260b1c06954fb89260f4420342058516081433d53ef83924fbaa42c0ef0bce5b62904c2f3045945d62fb8f9f8df254824f1c7bd0fad25de06e807491d317f4a4748d591aa010452390ff0042005c47485a7026d23a6010801712ed235647480410a46257c87f88a313c6227c2bd8a79144e3e7c4e581cf0e1e235408f890b144e148c06780c3004a005c3378a5b09b20ff452984bb07e243427cfc06900ce0da44c683630dda3e7a7cec36b131923a647489e38082482452348e9808222dc87f88e90042005c52389778af6169c09f48e9916e019c87f88a30a4601a4020857b0b8229e4521897711d2278c1b489a706c60c84b6f48e98b8201ac0338065039e23a408f8a6d0ffa1dac0d581b122ea3e742928fa4a2eb01ac03380d7006e45d48508405154655d4490517580d601a429290bb06924dba45bc523116e010288bc0d7006e4dba87fc8a30e213e7e1e0890f819a01a4487960d2d71228e02088a31f32148c7cf87030e0228c41b4895e9f3f148c2e088a31f321c0c4bb8369134d3e6629180410e02278c2e089ca9f1f19f413d9484950f126c0f6925e9343265c34289a0950706349a34a7f81be178a526c4df0a4d228e38085231146257c02085c112ed264e1a391749147293438085230082264c3858a470a46228c53c4a7388524782451c06b00ca3e642d2938f1f1e228c7d1809d111e4782523c52314e617042dd8a4693271c0c518806700ca008400b836b132622de45b85c1113d29e64f585c11409297e035806900ce445c87b861f22192936380852300d601a403380410e061bfc518836b149a2a8c50288b714be10142b0857b23120d248934a4d8b8216ec2d18a46946326342e089a693e70d1c1a290fe93a3047c28349938312073c09f490f80d2019c453c6eb0dc60d8a3a5c03b29f6513a291c523008216dc03480650042005c4f9890f0e96293427494d90aee229c0b4816b1f3e254e0dd8138921f148c035806900ce01947d690fb086a5d2c880474b8a460104035806900ca149428e91891faa05ac453857b146227cc0358069004a005c53c83fd2a6d148e02085b7121e01ac034806712a627444c987032bda55141b18a830caa19b4376830f14fe29e44f994a90bee293437c84050a461d2c41d8a8d150d27461a48953ae9e243c4a988a72e9a55144c9806900ca09dc06780cd018601ac033834513a2136417e86c7077a08cc45d91150c2a29fa4e8c9f32e9a01ac0328025002e21344e88aa4ae9f243c4a988a72e9a55144c9806900ca09dc066806b00ce44ac1a2910d077a55d417e89f314fe196c541574d921e033c061806b00ce019401280170cde5d2c4f984d9224a3ecc21d84452232449c4e8c57b07f9254e48780cf018601ac033806513a219bc4f984d92e9644947d9843b02e2111488c90a112a6449aba5c90f0cde033c06184d913e619b453f8025002e2a9420283fd09d229324e8c90f00d20194aa2899304ee29e41b689d105fa1a14541574985ee1b32ba3c3490a4a45fab09d48f050e584aba2d2b504554d8e2469362a97f0ac4a5f43ad83860eb244ac34911295cde3809736807f036401f4177820205daba1c7032d35555628f9554a5f3017c97c545b858a516aa15c29928555d061a29464ae7f0abc3a3879114ed5cf630f94f9262608f292fc61f24be441ab9dc43b007a01cab9cc7790e6e01c4002823880b7022402d42e585ea0b9406957378aea1c4ab9ac21d066d5cce0b29731863e0ce2b97c0f326595cb6270811b0a024a2c95e572b8b764a7ab94c67d2436194ab78c9851ff25bc480c572782b6154cb7b8550ae4b056c1b15723adb65b9ab90c6e50dce044ab8fc6eb0dc60d82b8ec243040d5c6e32186ee8a0b13842824afd87362bf2b8cc49f09a55c5e06281e8ae2b030c06784d2ae2700cc0cb8390ae2313c41f3564b8e12592ab87c1b31dc95c360fa92bea9930c64a6457018d4e5c24367519d8836174c2ab51598d4619f28abc6d90e392176382885ca0fb02440498392a0eb0254b805061a0c2467483e829322b14186830828f052a41d2830d0610522455a62dc5bb18b55c2e1cd8380ac7b128c2ea511da23a58f2b82c0d12e095c2615f82c50cf95c1e15f828aae0b031c1814fa99f5205c40b48fb6ae0704240ae570187ae00ca3dcc7bb0f715bfe3768338adfb057c1b156af8dda1bacb5756fb82b24afca5396f9859a094ab7bc4ad08355bd6292805a93730c644dc56f3868a465ab78c42720095bbe2798112addb31ec4738c80add71c1cb6d86eeadaf0e6c6e9535b98a2318c1cc8c76a33f5b5c9ad8c3ca2b746b48ad828f233d5ba608686eeadcf1c2442e56e58d021a9c14556e3824e00cab70c31d063e00cab6dc3232db55b7e03480cd2d7114f629e96dd8a661bba69bc3132a4134c669e8d370b7234c2b6dc32500655b6625184d2adaf0e741d08c52adab0b3c1294a1780c2285ab69c4b50bc50e0e1cd871d267e0e0a539ca8714e616e452f56d19486156c52f56538e1213cc19286eea9e353c4b298d9aad9f139c2e392b6ad9b04ac19e495d92ba1c24376835e9baf0e6c1ce8dd696330e6458c56cb86de)) (q (ReplayFast.packedGroup 6 0x1eec979878708d613142ec869b0c3e409ca0b90392eea53742c090232b0a0654812837b298a40a490d828d10d5505e07086bb098a0ac42ed9037278e4d947c549e78d760ac407089e705ba185424697f11092505abf8c6bb056203844f382dd0c2a10b442097ef8d1a19824f3c2b10f161f744f357eda0561aec070842f2fd240ecbf693818fa61ce49c094c2afdb1854bf5c8430cc95fa615880e1085e560481386bb091a097c812803b00ea1ce439d87910fe20b74347939a950f09941359027204a2a1c211842b2fcf40bc9e39036afcb05f481b57e3857a124420c841b0a32151c29d8613207240dc38b81cb26e31a7ca2f8817109543bebe386b70d7240d481582c310a1410e30f83cd0936103a335c5190a8e19ac81c84d9093a1c5c0e59370a07f124406f86bb287a01e273fce7f1ff210bc8ee4e7f884610a48084e65866e4ad472bc053027139567618dc706de2dc268dc68d0d16346a62bcca70736315a6eece9f073639926edce571cfe0e647244cd79c8a3b1c1cc8e7a97332e646f583a11ca92e661ce839b1bb52e5e72b839d073637725a8c5390a621bba29fc53f0a8a4b0a58cc29316322caa57dcb5104ad0a4e57d8b1285230a44149828f20850a4681f829121dd2d4697a827895c32af45a84add8a961bba556caad15ba2e6408e8b9695bb046408d8cd6955b2b84556811f15b94376a6d90d088e75f8486e847320695f8623a846d20655f7e1579364a1eb037c87a8bc48fdb11b45e287ed0fbe115abedc055027d2f162368bc497b70aec39f4baf809601fa5d5d5092a0e0a9257fc3d707f92bf615b869c93e727cc4694ab995722f6c08e8baa95f72bf457f4abd957a2bec5d757d18dd619d4aa156d7adae1c3a67ec68d19f95b5ebed97d12fbd3abe1ce96d69cd3388473483991d4939b67368e2d07323abab04cc252c1231c2befc7012c79222637a8888916322c4894569189be5a4427f57dd885e108c7fe57db8d961c54352870f0e0253f2becc43923dd5f5e2be85770ba15f562d283f6afa7007401883fcafa3179c38a5209af9e48247d157cf811e024c1525209803200a4904822aa15b0a4c14890acaf9b4a0c2c549339f8a24cc18a4fc78dce1bac3244fa3811e024c1514f938caa10d47d14f918e061c4a7c6cf911f8e3e341478f929f8f0a441498fc6aacf1b9cab341418e2a06140a0870eaf974094306902eaf9316842ea507d864241f2a5ac09501261a027efc24b0c9e1bac1af4fc581260244a5a4f919f223f1414a8fdeaf8f195445c870eaf8b0874b6657c3a4aa4a64029979caf835424906867caf7f194c927867aaf7b1a3469757bb8d0a3d72bdcce390d0a38f2668c68d19a15ede3468c04af6b1a146e857b38d0a355abd8c4af28695ebea8a8314af5b1a1459a57ab82fa0d82575caf50d162baabd4c17106662b02bd3c59b0b9d5e960f6823a9d833b0465f57a38d0a2d3a5fbc3b117ed5e863988070ad934e4c03b4b478d0a1a1c7854aef82ba00b412c4ab195de2ac408f8b46acd359a4b648b6ea5b3038496c579f8bfa19f2bcec287051208a25ebcbd72ae61b32bcdc2f1054d5e6692795d4af2f194c545834f0ddd5e5612881ff066d5e4e29a924e95170b3454557918d0a2db28b2c4032f0d3f2e7e5843322c94fce00e93f2af1f03ac0f15723ae4600ca9cbc4b1272d5e3625884a928d14b9e97393568aa71c240ac85528dbf1bd436f871caf17137c37a93370b82156c36f57898b4216b40d05787a4e649ee26f927aa2b317f48ac57858d4651a2bc1c3452efd5e0604982cb2e5d5dfe15c823ca4d3186415c92689caf3b2c72b83a11bd95df626d92990459560624d9580ad6b1564b5a566d8942107a38cc5bb242e49fcb368718aef719bc38a525fa05e409c818849b03da0f34212925eaef300ec039577784060a2abbac4a917b15dce3198252aee316040d0576f8f220b62bb6c20309b54b9e97382d89a131a243428d08aed704340b2576780365d9a829c08b0112414a96cc2b125b252fabb4d02b204a1dfc8145767805e0fea1b2d02d2042408c813836520514b6e04582ab051e4b6abb2c2ab05c143ae1a290ea93270d244c9576381de020abb0d3072ebf006c997575d83fa0b1c128575b81da0b0418557598212057ababc0eb03d15d5625383dd08415d4e11393af2e1b0c640298338adf7185c884877d108a1982b16c6192a235444204560fa8ee1024ac9c00d002608baa86c49d0d4151ce9e2826ea7fb04040b04bd7859e095a5e5c5b90bbd2f1624584c097835b84019812506712ede08d8506974f0c64b8696fa956b04cc95a48dfaa1a1c72439c3452e824ff41b9444f87660f221d8cb8d089e0ec45d3821d11be2fc21d8cbc5171a0ec45e0831310e62fd417e95750cde57b45f9870f0d9a2edc37987010d220dac5f18ab52c5a2f2c5eb840509be2fc42fb9753173751cc31148df8d1a2e6a1d8cbc511be148cac982fd0cde57d436986cd07625cba439c68517e120f6ad086a50cf51f6e352867c889f2f142278b8c8c5720ec439444f97e255d45f986f30bee1a145fa82fd0cde1b4c315870f0e2a09e4259883d0e0215640368bcb0fb62f8cba98405089d18aeaba8bf305fa19bcb0786cd0e1e08c434887010c562f2c2028be2aea71964aba8bf2aea3015c83a439180ce0e440848032a603) (q (ReplayFast.packedGroup 6 0xfe61fc854f0ae240ea1fcc069206a0fe424d8493093240f48199039059e025494443f9a28240bc02592cb04ca40ec21894fb080e40cc1e583f892b305bc156834912b207b45e6903d2ab21de43be92ef24b21f5439880fd029e05448118011000602c40e381c90122101c038902d20725fa47c582d1274640d2435c54f204e03acac48baf206e40bc156816f069221ac81293c9206a5b7c3e887d324b24b7c0a7800f046d21ae1a4816f03da2f34aac877d0faa45022a7c2d50b1e40f4075806508060b3c31982652a12094c12b95012b1240a400e80290646409414f903700f64cbc14790210a3e304c2a792492945163e3488a870b1e408485f902b10d6059c4ac902704ca2a1c348858f204242fc815886b02ce25648138187206e126c0758baf205e10948a087d1262a49643f79221067e0d1c81682cd28454886032814f02a2533c0e381c9012240b481c82cd2746034c81a84a92fc24e6a4acc2b10936187c1a4823d0ef21df492c87d512b2053a85fca870936511c136902f2b1240dc21291410fa21f4c98a925925be1fbc8cd8167217e409c15d861f069208fc007814ea17f511c817826d01d642fc19f95fea17f03ac07e8151204602c40e381c901224e0c8169039078e12a4251975b206640d43588bc490d703ac8fe902f079a42fc910807b10d640d285fc0eb23fa40bc5438049204a42fc813826501054c4ea629028a17f410c30f87d325be44222c7d03d150e03ac0bd91fd205e163c81a93c924424094041801b04da0994983902b204e42fc19f904326262f322c7c17b0b1e466c815458fa07a126c54380eb02f647f481783cd2fd2101c98a87ef0966602435d80e1273640dc26284730bb2176c81c84a90b1e174a543c0eb0a326014810817b150e47f41e6902e950f03ac0bd815f0036488403d8a87206952661e8849329f6102428c93ff207a187c81382652b1240dc28f902102f65d7c0af53ff8a324ffcc0294992041601628c80eb0a3e149481b9039030e17a49dd962d8b6215faa4cc0eb02f6057cbac816313da006c811833f058a0b4416582cf244240ac8169029204e40d407081f125c14ffe28c84b12072146c29290372042061c0af801b248118361e697e9091a5f1c3e392310c1a40ac07086c127fe186481382cf2c5a12ac8198bc52932010ab16c0eb00ca034aa88c0df00e94ffec028408a4631f1c2b89037278e40bc1e6818701d65fa4246926f2f9658b4813826100f60074b6a86132a211f1e2b89037278e40bc1e68187207a279c35b902b24de601a2b8c0eb00ca15c481783cd24624ffc81580490f8e40f435b98068f8f5f2c812902f079a100c2ac97c72fd2123416293972072146c20387cd0f8e010c81984ab286a153c7714571af8e03ac032804b27fe003400983d1206660342b884ab302218648139813859e034ac08c0eb2fd20194246840d0a32147c28d9021207205ecbac89ed272e492481182cf205640b40e1902701c245f2c06c5590caa5fa4246903d0c2a603420685190a3e40840bd8f9102c5603635b861530194ffebf493ff207a1854a6186b7301b1f4c4219450a7ff03acbf4848d0ae2102420386190a32147c28d9027204240e4167817b096227b22b8d7c701d601943e992df301a4c543f787d325be1f4440480eb2fd2123406884b12072146c2ed980b205615c40b3926f00f6409413090270c325d040f693ff301f40b419f83c70779602e07086c1098948c64f3903d0d825fa4070980b096212ac81c90330a362f1491894fab017279c81e97c701d60194c0587d325be603606982a905960b3c814902703e2186411c580b879a03acbf4848d2dbe450420490210a3218640bd89ed059e409ac04d3c7205e0f344f3903b10d65622bf4c42f0856108cbf38f8a90d72a1cbf48f8a8fd70a3c16e4789885e126c427936d081a21ac81985c30fd640e216fc2ab01165314147878926221eec3c6874115fa0e7c16f5423a84601fac03c615205e5f2c21394c3300b580433055ff84c257fc03f5803a49e40c2c00c0610e9208bc3f2801308b525b6045896caf4308f492b92ef00025e82bffd3c920765ffc21384312fcd5ffe9e4903b0d72187c24d8665107e1f2c97784092ffb004c88357fb93ce40ecbfc8f8b01d648cabfcc0e105765fde2179580afeb124c2469033206a02549d157f388f240babf7c0eb29a1499ebe394030936124424e9031206a40e4035926703e240a41649288a4cf1ae430b82ad24ce08e43be88452fdd5fc615680612eeb1d1cac2c81b0d352f6e30b892917b5505e0e581c32072166c81149298002002c494536b8c2612b403586450c62409c81d82ad2f8e4dac94480d3206a03ac7c584472836505c819541b811a122c39f5417895a01ac318903b2f8e4dac06980eb1f161914813924f0a8e4de644a9020a6d718c481d8645204e184c16882cb0d5240b4814896726461e3c91d90350d8229da424d02102da4de23f5c48d282e21243ee93150fd610249cd83cb00260f34235936b205d505e15886bb091a1a6a9b5c4a9012a0ac435d848d2eea166c811958503860704812902d20424dac813861f0d36506c11c536b80ce279c81d86bb01c20b341aa80d301d63e2cbf4931b2eba40a2435c3d120660f348178011000e00341e582b10d76038424680630e9202fc3a3936b0fe2) (ReplayFast.packedGroup 6 0x9c603582d5055e0f0c1d58717207a12bca22953b01a6092413851fd8a3e05bc0a84a51895e03ac03280932af916f60759233204a5d043ba931104da40ac2c7903d0b7a40a4165809301d60194bc090352932034a2dec0eb2466531481244c380ca03aca68902924664094261826d20560acc0f68231281608dc3ba93112989130e03280eb29a240a41599233204a07b411880832b122ebc03f817b206e40bc00c801f006a4084069958b06920b44815829f046e40f4147877524be30343b68419042652941f88c1088ab115481382650c72530222ac4a72066128481a84ad091201940759831207a1154815944704da5dca22ac2bb01d648cc81281ed04620184819808d207240d407086bb14a240bca6d940b046e1dd43be93230fbe1fc498b84550b7a130a528d02503da08c407591fd02f6502c810823725be2942c18c2d12a7612bc01580d2a7bb5f1c30c861720624f7481e540b867e03ac813834920424c1c0bd940ab05f038481a80b301aa01944b3823d047240a40f68093204a0d141a4902d20425344a0a84a1207a5ffc818582d8c265f8c81a82c720520b0481582cf207a017c154950310361a84c15c0d10e2e40e42f5c5eb0ba95f8e163902901160b0481582cf207a017c15480e109221aecbba5585a07a1aec24880e10c260aa406885192fc6408402f81c73052409c16390292b0a540ac14c1c700be0d34a94931726424c8c007823eaa5300240059528a4cb1aec07082a9059a0b2481390292ff640944b392650fd55f8e20a97e2a2fb022c0f8917cb04f0aa416082c3204e40b40f8834d304b08fc3aa80fcab4b1aecad2582384f61ab4bcf5821853e0a3c606581fa0420d5481656e986aa059408596e8b03b07bc1598238a5c74b8c03a53d182ba40829a0c2ab051e4b9c9e89340a44314642929220b03707240e290212046518cc0cd4231f15605e166802d021e605c37796e70e0a0962c0bc0f7005e00b40a180910a320b3403486e30c7a096419f9817029e1d643ea9445206256ac9248673206653ecbf494d6b02f40840b7816b206e3e2c39580eb27b6155ac0ac7cb0e9e603419f835530274084c08c16b02a1603690c92132062184c319840d301310d481d5805867e0d5407e9020b007195438957f58a8e40e2bf0d7c90bad5f7e8bc9026aee75624817848729b640dc21b8c78aad7146415d97732ebe185c81d93c92ad64092bb9c77924b20d240a8575f85760d2411e55658022004c0a6875504714d8e3e887d324b24b7c0a6800f04712f8e31c94c1083524fe30986190d5e1b1481d480980ca03b4069456f885e10cc81a85e7206d07360e6903887a710bca6b41cd82b205543e5816729ae07340ed817d085e40dc2ed851b17c64d8c8a0840710120f4c49f856ea72710d4204939300f14e9e04582b5262d093e1e19199274e1cda0aac06702ce0cfc244817b1f16559481b97df02aa40c4249849b2ee640cc81e9027012a604a0aac1590912107c033815902f65594bf09035206e3e2c05a8167067e5d7c81e8497093a40cc81c809502aa4a241279026aebf184cbc086450c6240a4813903b142a1124baf57e1816a02ec246848b091e12448189033207240f404a9755272e4dac815556582f63e2c05a80bd091205640b3833f2aca40d4246848b092240c4819903d280e5d5481786130c8a5cec813873125de08f2ab2c17b1f1602d405e848902b2059cab2903109325f8481c5565867e501cb368419205e184c38383df007a0d4cab2902682ab0564bfa9039300612cc0aa8167067e019cb6a94d72ee640dabfac49930055f862f385d4afbf056405a80bb29ae03c4246848b091e12448159031206640e481e936b2ea95dce05a80bd091210cc249849b206640f404a80d3059640a40f882372ebf4b8c03c56d582fa4d32a65c3d929954666034935700e2409401a81f5007a00cc1ec902e9307059c0ba934d206d01ee20494c30c26186481e902704c25b5400e807a8e574f1c8178187233240c407593bb2ebe40d4211848d079a018c032924101064c3c00c801b204a4d3430690212076163c8cd8265207a40ac813924927fe0384aac8349205a0d742038983038e1caabafc5b329094666a5d85352aea4662affc355204d556615482ab055a0ac48149027207a07f41329772a93307b415680e1096212ac81c94992065533e0bf9036a933023424680632fd252643e9931525be4c5c11b81c9038a0cfc8109463204552661e894990812186481d5423afd2018c81580e1007601d439887cb25de508c81382ad03da5fe411b903d067e12c42559039206653cca7d81c9038a146481094bd2045508ebf4902b01c200ec03a873b0fe21ce43c887310f961224a118613294640f425884ab207240cc04694fb0a32149428d9021206e05f4577975906aa408c81681c32fbd528e81580e105625fb435d950905ba0a3c8145423891203849b69033095640f435d87898f1213129d1c0eb29ae3e2cbf4803b2a214e6e01d9470a443059481050bfa0524094815829f051e3062543c1f504ba094a4acc4992fea40e21fcc959204e05bc1fc80690fa21f5492c873b01fa053c0a89023000602c40e381c9012201c481690391f160b34075854f2746492481d87c720690fe64ac902702de0fe47c580dd08664d5c398874f029e054400880bb080d))))) (q (q (q (ReplayFast.packedGroup 6 0x54481a85190bd5010e03d860d205a40840e380e1207a0af438b821504c2010c815879d068e0f0c3d883aa842b408407082150c2601ec306902d207a1c5c0e380eb2b1240dc28e823b1032517c81a858f8b7a488a11dc07b2a1240a4070903d093a1834816871708aa40ec40d823b094240d435b8afc8477206c03d80e1207a1274306902d0e2e0af422a903b2f8e03ac9c1902b0d721a72021c07b0c1a40b4130902b068e0f0c021421580f618348169021038e115481d903d057a1c5c24e821504c240ac1a383c30d720eac3dc869e842b40f424e807b0c1a40b438b82bd2042071c22a903b2b1240dc28e8215094240d435b9370842b127403d860d205a1c5c15e845520765f1c0758065270654dc81586b90d3e212c40b945f206a4b2ca0797cb217d038603d845520765f1c0758065059e4f6a03dc455207603ac813807b086240dc0c393c70e5640e4070903114a249049879029003e00d481297cb03e25114b1486130a76259c81087750eda084c147902b06920852070c431206e1cac81c93c7205e01ec813845520765f1c07580650c32109c1e6849908121f4c98a92df0fde259c81482cb04764084a1a972f095640d48199231205603843608bc48477409c22a903b0c3210c481b93c7205e109c1e6872b2072126420487d325be1f4492c83490476003c9f7443188aa099e2ac871480f7409c22a903b2f8e019481e861700f64f1c02590370a9e059c0bd90210692099cbaf844308621de481a903124b248b4aa384a107aa1c1488e85190dd21bac0a780f72a9d099e22a903b00f64f1c81b854f204e05ec810834902ce012c81e861704ce40940f691090efa2114aaa866520621ac435b83d5206a0ff42d492288a9f012c3a2426788aa40ec813903d0c2e130c133902b0d72197a03dc4552076409c81e8617098640bc03d858f206e10f42a782672056197e332883f25de1f74bc1982f24ce40b22c7d03d00f6115481d90270c2e163c81297cb22121df4422865e8b1f061c9d0407ba05e115481d90270c2e130c07586b10d6e1ae481a902b04ce4094be591090efa1f54422858f206e061c39585f3207248a424e9031084e0f3403d458f887a198a2a7d0252f965bea261c0eb0986061c04144c38e2a115622a90310b1e130c81e902d0a9e40ac1369447058a56248179037084a1d3481383450f8e5d84810851f038e47f43ac87d52abe4504244893e8f8f01941ae817b265e006400d939712ba057a3a6d2b329e911560758455204e09945f185bd803e01fa22ac0eb2466409422a902d0b7a09b481583452e820f0c3bc87a30e9a40f4a9d801f00fa49040bd90370cce40823a6c0eb246640942de8455205a5d043bc87a304da40ac1e183450e9a4084021c0430cce40da3a6c0eb246640942de8455205a5d04991878f04da40ac1e194bf206a12843bc881702f6504403e801f0cd5199e0b783768b7b1154816823101d656245d7808300fe40dc817816702f6007c810835d2a760d340e3903d187e10dc81a956b2439153e2c7854f207a409c33390370b7a1d3424c848d207240d4361923a8e9b03ac5d7902f0a9e409c2c7903d2ab24ffc8a0886b0fa6408496f874c8ccf16f4ac444c38b1e40f430690270cce09ac13690252056130c25294992069199e2c7903d05a225649ff860d204e03acac48baf206e40bc8a087d325be199c81582ad10d640843a6d76102f60cfca708bcd2049199e16883c70e99183607587c900fe1f2416680eb00ca09741308265204a40ac81d97c70cce034c81887c7094a40d42b8c60d0ae25f9a3e3d7c700ca40f43e386150d7240d4944923f093e40e481b90330862146ca7d96010cc91f261668065003201240259025205e1f241308265205640ec3339031079a183481a8841ae5e40f435c98068f93007416682530f9240ec31c86332062163c81e47c9809640bc02486672f9640c42138c828ccf019407597c7059a034c2509035095e40f435b84a7206612b481c84890caa1f2481586d101c2199c81b93c7205e121ca6d84391da9199e22185db098a1fbc420866728a2184c54397cb07aa012c1fe85a91de91f2603280eb2f8e0b3406984af094219541e382610d965d6a22ac455098508560c38215205a1dbe1e393d8842b4f1c0c3926f233640ecbe5902f01da050c1cb876f2062085492080830a32007c130924f243a0d7424384731c191dbe0c3919b20764f1c8178499079a48c4213903524d25d8c1309026842b49bc81280ed042a020c3ab826125be51948134697880240ca195c44104e3106c1ea902e8087071c15783c300863e2c06e917902d6409c98587b70f220eac1d382d905c20dec14686b1243640a4045875309121a5c81e82cf0c8a1aba021c1c701d6061c39593c7261e01f40419039205e409400c801f00861ecc1384043a5fe4c8c3e4821528ca1464813924f243a0994819903520760f3c021421580d6071c02f80fd02a227dc811816702d603dc0048003001e3e2c39593c701d640e49878083204a08543d987b70ede4c8ca32902704ca098481d902b2f960abc109828f205254dc24484a10e8e038481a421582d63e2c0758167010601f400f801d261e409404881c702860e5c138902b04c209b4813835d20760ae4be58215065a0dbc1d583a70e2e0dec81e92c906565114b1484ef0c75) (ReplayFast.packedGroup 6 0x496ca7d4a0fa6ba4082429c0f12055207631e971a8ec3409c15c902d055a40ac01387610042562a3b0d027055a40ac15c902d05524ba415d903d095640cc257903107a212c481c82b320520ae481680bd01ee0dec1c490230b06299c3b087e508b5130e26182b3204d172e0ba90368b8b059c0af4201840207f4018841b094e1a0a286c617057608e43be87f10f76171211fc69103d600c4016801d0c2618042e5833f0646586c383824d0a86192c813815f10a60aec11f81671f164bbc398921d206a2f14b9d902f0a1a0ff22e5c6010c261a4401680290046059450790350a32105c2a3870501ea214481c820324a24b0c32582c3093a40a481290270d9240b426c81cb0e2e1764c0e85cb103a1df2011c6010c261a44018802d003a2f14011902102ca057450784170e0a059c1019251258644748149025204e214c7c593853039008e2488bc50c26017c9b88023204e07f431c90292076022c15b86b72ee9008e9b8802900464dd4045808d205240cc15f84a726f94e16977873126ad4dd615d805f09222f140f5931726460d2411f53718052008c0e481c7207240b4256958aa6a70aec292861f30494cbe02f80612bfe4082996c4910936125c81a903120660254428530b84c640ecbe39395095e0fe481843d9978a5cec81783d900e610bc2238445206240ec81b920d0c722d4420e52ed89220af498b52e180c207c40458bc5068a4b849c69023264651b49d39039038e408408496d513064fc481b526fa05250fc81652698c26187c81382632a11499e5e284b3206611cc24584bea4bf5f1c81d5241858a4cb249fc691080608cc813861300863e2c219849b02ea48fcbc1910912ce40b48129029058624fa91fc77d25de1f543988409000e01da918c17d2639197e136826104650e8e2178bc509360adc1d181cb03920714816902120460b0c1e380910862197c30992312b02409c131825b245340ec1fc90248cbf03c4161842f178a126c91492312b02409c13183552076197c12c523181e22f149ec830b02fa1ac481b851b0bb64e1420652298c2a187c81d902704c60d54ab943a3885e2f1424d8063056e022c4138731074648c430f90272a0e48a2918c08b056e126c5e2937487472f1421786130e4d0a061608263060e0a34348920d091a100c254914120664db43e687d326221f7c40d92230c6e48c481482b710c6219c350828106f60e8c0c7902d20461664bcb5231895240cc9b687d50e7610bc5e282992453409401d8074a447542412991fda05207ac13fc2b704fd45065e2861300863e2c2179141204e0b0413195072a12202c1298307204a40a425881eb051a00ec81e82b704fe4f8c3c1514180863e2c309848d178a018c30f903d09620b14a04902d22824e1c0699029012207c49769022a2830ae40339021038e45e285fc34d2aae5dfa5f1d2df14292f3628c8418978b037c41f4a878c261aba528c4232841257600f807c92b340f481983dd2a7524fe14c935290d71b1c26c484181ba20fe0218f8a8d7b0ac435e4819a05e48b481847c9883e40c23e3c16b1f151ee601d90248f43205c3e8478182d640823a6c49b093a125c81890392f2640ca3a2c52508191cae14c83068d7b1ae4170469fadce1062333d407205d199603597c701a6534415482cd058640a4813902b03e24f7411c877d0f76500a2e2c2bb091212b425084a70d3e40e481a9033088e037ca0d85c50989197e01697c7059a08040ff81f506aa50d4812816502ba122401d851902ce18348188a0f15b9183630a84352d9210322ded039206e15c625894fc8a9f12bc210446faf8e11bc81684c3205202f405982a90caa03d49c18851094a127c818903d206618541e8854f1f1615c4967939b204915c61aa902102d64e4a2a7c2612a8a5d72237c2af057a11ba261c2ab056e11be815903d01ea12949c14455886a1864ab4443181e250d21fcc48d0076111ca88873b0fe21ce442180df07f240f435b861509821a2c33043f9891a00ec22395110e761fc406f84ab20661af4237427d859e0994131825f0c663e2c815902504fa40c4a1182db859e1aba13ec03b0c6612cc257922b205e10eca88873126521f0ca6290290cee40cc239848b048f0f3c22b42158d6e1aec81d82632055038613082652056279c81d407ba926486a021c455207601ec306902d008640c4261825d204a15c481a80e1042a40bcbe58427086240dc91f801b260e37f411dc3472041085603d84c304c240ac12e9025008640c4306902d278e153c81b817b20420d1c28f83f881c3115407093c71f21038603d84c3048e010c8188455207609748128571206a098481597c700ca40bc1e68840808701ec22a903b008640ac13095892d6a40da021c0eb08aa40ecbe3807b0086085481e817b0a9e183481686b904fa03841e1823a84fb40ec81e86b9055e0b548178489095a12842539039206a1b44819848708e6072c21c808d143e569211dc07b04ba4094306902d055e115481d97c701d601940699537048e40a4a31828f03de408c16d878104f9085616797b081c3010c0bd9512808701ec306902d08aa40ecbe380eb2042010c81c872b095a40dc9c1902b01c20d1c1e1866681c301ec03280eb08aa40ecbe380d3059e40f49c1902b0e5640dc306902d0f421e3c3ce874f038e0d1c1e1816f297e)) (q (ReplayFast.packedGroup 6 0x64c1ec81092046022415b81c3042a409c030802f02160434013802101a6133c3a487e50b924bcc07b903915ba40cc2c18a6706fa40a433a86ef08b60f44818854b0a9d2b76811884b80c219dc3d0d6bb2051133e26790390932125481890330a9e19cc56e44cf8c8e40c42469035099e124c81944cf8d5e133c33986ef0a921752323c5470a9d17260c983d90212408c0e18215204e0184044810d02160adc01780bf0b9240e4323848d091640c481985470c765d52323c1930212408c0e18089056e0854813806107b202fc01380210912197a2e4c499206218eca2243d98042009c06a8bc501a6129481a41938212408c0e18215204e0adc07b8021004e40f41ec80d5178a034c81a84a10946127c81890392066187c38b85830c8e146c81b8193109654320c9cbc5206a128c81c849f2066160c05a92f3102e064c2e481a70bb2560a323d4f90f4217321ecd03d0212408c0e18215204e018404482b707b2191c3a380bf262e4b7c40b931526e214649ba90310c3e103c009937ea6eb14640849023038600bc2a3853b207240dc38b945f289240d29b8c1092046022415b81c3042a409c03086470e8e206c017937120724dd430f841d20614dd638b82b72a194dc610a90270212408c04481c30c8e00bca2092dda062187ca9c46478216042424e849b092e40e4818903324e25d521ecd03d042a409c0308109005e0f64382870702c6191c248849b206a487481846478c2640f481181c301120adc3a3881b0d421c5c81c978d0042009c06981db0ba90f66086810b0bfa1bba10ac10d02160f641ad86ef0bfa085481883d906aa40b40ad81092046043401080270c8e03545e280d3206a127c25284a32066167c81e90390b061c5c9c58f4e8c8f00b412982152062018c084902307b20d5481681c3021604341ad86ef067e022415b8647207a4b7481a848d0e8e1edc9b883c32056541c13097e9204a3e2c01d9364a6e34f3433a9028a5bb042481183d906aa40b410a9031005a094c323903d0ec30084013972e8c8f018c0e18089056e0084013849b0e921f9407086470cbf535c0694647a06a126c24f84a30c7f40cc81c863d87a2172e2c1845a81c3126c0708f8b2fda10bc13187270c2a40ea10ac10920460f641aa902d021604341ad86ef02b600bc016863f04a6153cbaa8421207a40cc25084ad206a40e42cf82150b061c5caf68f7487b30434085802d04b20f6481884c38c7e191c37743d9821a042c0168259103a40f430982510212408c15b84030986010c7c585cb07b2071481c84a9094640cc81a865f2fd9172e24d8bc501ba40d4815849f0946098c819903920760f442c18435271210221ecc81d00863e2c81e849b00c6184c04483d90b95130e086810b005a096440e903d04a2008401380d309863e2c07080ef2069130e086810b005a096440e903d098609422e5c72725ae10d401d903b04be4092261c0270042034ca6b937d2fd90f6640e903d0936184c044816702c61c14377862f207610d439381c5207214dc2e542b7805a0aa43b082b7207a130c12c83d92042042c086881c87b30aa415b903d005a1d8426182590d560f6481880b901ee18f40218f8b02d63ef496e814ca6df4fbc0a992dda072146492dc51f0baa1ee62f490368c7b009c1548021056e40f401687610986096435580d30c6640ec30983d9206202f4017801b0eb21f54a6b842d08121d1420683cd2072146481785d70b4a0fea261c2b7207a0f648188761017a03dc013833f064a1ee430986330c7a1aac40e903b2dce043427b90210bae40e49f7935d0eb240cc3ea86770e8a40a421684c320691ee6192833f056e40f41ec90310ec202e405982a901ee00b412987b920560aac1579029205a19d41aa83570dde40840889023107e05ac0a5936f24b200ec39b902500f25404c0447b9aa0e098413190251f1640ec985846f20690ade1ec90310ec202f405982a9005a1a4415e82b1205a40ac15b903307a2197c1aa902128d2094c13082631f1640ec0b586152725197e818825904a24b3c309865f04c640947c5939b20750ade158902b056e40a415e902d0d220f6481887610552009c01687b904b20944967865f04c640947c5903b25ba11bc1de94792e4240d417d83f928691ee615b90290cf20ac481582bd205a1a441ec90310ec202f405c80b3055203dc016833f064a0d541ab86ef204213dc08890230f72184c324883f02d6519c0a5902f24b2487caa98737206a409421797788f73094ca838261204a3e2c34fc03b02d64dba1ecc76107b240cc3dc903d057a1a7c81647b9805e00b4a6986450ce60c943dc469f804e0aa401083d92066129c0698761005a0ac4815869f04a20becb59469f87b240cc25382b7205219e401783250d3d0f663b080b9016603dc92d833f064a4dc4816835507b240849ba903d056e0ac4814902b29ca40940218f8b02d64b9601d92e502954dd6810802f0c8a153c279981702254dc61928761005e0af415a903d2052191433a87b9adce153a1ecc83f24b61d841aa8325005e009c1ec9035098612848148389022613cc20c43d98172496c3b0835520420cfc07b816b0296496439b929906ae0c9401783d9207a1914a2243d98ec2006c01682b7056240a4815828707b208b43dc525b88a61d84154802d04b2534ca34511d82a6) (q (ReplayFast.packedGroup 6 0xd963aa8a14842b0084013937c8327009c0c9902b042a409c1b293948477018411d4365832640ac10a90270582018481081c70116017c15b802d091212b425780bf0e8e40e481e87b51036298c38b833f0d42184c12c421580c240840e3808b00be0adc1a68365091212b425780bf207240f43da8a628327018481081c70116017c15b80f7005e064c811843120661724813834d0c7608543d99317074e122c24a83c1206a40e4a178199244918ee24484ad095e540c81c863b207917260c990230222043c0309021038e017c01684c30b92034424484ad095e0964a819039207a0cfc31dc7b714c517260c99023021e044426193be8863064c8118111021e00bc2538431204e160e261841a8863129c1b2c0612042071c15b80f7005e07c41a682150f060a0a10ad2ff2646054c9f28a148327018481081c7072e09ec07b818b032606541d4821506c90ea625684a72072160c819421581160adc0309021038e017c13d818b042a02fc92c9503103600bc01683a9207a10c43098639280240ea218c0612042071c15b80f7005e108428c834726410ea6167864502190856030802f005a122410a94d30c8a0c94b778420842b122481e849d092e40e481996b90cfa1bac938419380c240840e3827b0116017c15b802f0eba4bcc97f80bf0912042c813819308360b3cbcf419389120184810802f0042009c01680d3021a191481e849129ad043612c8421067e146407e410b8eba4c8c0f88109869a08da030c19300c240f4167902705a240b41659029286e064c030903d059e409c084902305a240b4165902906fa07c415b884a80c3064c030902b05860afc160902d2052409c0858775021a184c1a28a14821b042c3ba819300c240ac1609027058640b415f9029021a40c41a28860821b064c06893be82170424811819300c240ac161902d057e40a41be82c1204e07c415b87a080c3064c068810d021600bc0168061204e085481883a9098610840ad8254875308548188061204e064c068802f0492106a10ac0f70212408c0c98061204e0b3481682c720520df4218884101120adc0218f8b00ba126c05f92f3032a16043da83c307524b6438b903502af489481c4061908210c40c980d10212408c04482b7005e085481c849d00c23e2c0ab9031282621044b69029059254e481641579082187c87c90252ff65ffc81a406188620184084902301120adc98b93150e8e4b7c0ab90310c3e441c92b8013000a0cfc20792d70a32059c0b14157886204248118089056e064c068810d021600bc0ab84cf245e504481d853b0a9f112481b44cf8e7e4d943098271807a09c20abc02f02ae106210ac02f042a124424d90350c7640c210ac061108210c40c9810920460224086810b056e00bc3a392df042a40b42188109204602240c980d1005e4fe496e421581a20314164902903e2441c10a90308863064c06880c50212408c086810b056e00bc0108027016202ec0e281c3207240b492480432b160b3481e8f8b2056409c10a90312b025fe4219856f206a40dcb6c85370b4a175a10ac6650a8e40ec31a842083270424811802f0b92133c8188193038a4fe481c4193804e00842e480d329ae064c81e843120561aec24880d5042a409c08490230112153cbf8463b8a8e48722a7c4cf206217240179412899f064c81e8027004217240698215204e0adc06a804329ae0d66bf495811f15064e01380210b92034c06a8193205a085481380610212408c044810d02160adc017863d206618ec1ac84cf0dde19d4be89029067e056c0f8938d0eea4c8c98887df262e0a0c0c7854e86b3172431d86af0d620424085810d032640b431e9033004e008406980d520460adc07b8359077e0ef41bd83c1060240ac170878d0eb6299c81c85492fc118ee084810b021a064c816863d2066184c31d863f206118f633986770c7a1bba31fc0270042172406980d5042a409c15b84930086535cbf491531f15153e2fe845b0a9e0f44818463d86b2550a2e4c5c9032640b410a90270212408c0868bc507b240d481e84a10946127c81890390b3e40cc30f858300863e2c06e902b078e48c481b8433127e3bb22e4c489042a409c0849023056e17240e29039096212b42518043207a40c481a8f8b0c3e5fa48a945c98912085481380610212408c04482b700361d1c98b874925be4c543f285c9207a18f4253849f206240d430f97fd0912031c204884f08563e2ca67807c8c7b04248118089056e122410a902700c21d243f285c9206640f42448089056e01843a487e5262e4c543a3881b0c7a160c81c84ad094640c481a861f07a21a6c20484b708ad18f6244802f0036116c22c83cf08d60fec81745c9891212bc25884ab0c7e40c20c9c215204e0184084902301120adc0e1819307b2172424484af096212ac3a49031207240cc3f2863c8b93064c1ec81092046070c10a90270112043408582b70b92184c31d903115ba40a43238677207240cc24c858330012b7615b81f106fa259c425c7750f434c4414146478cea1bbc38297c915b91726013802101a6064c1ec810920460854813810d021600bc26785c9109640ca2e4c02f03261724323903107b204248118089056e070c10a902700c2042c08680270042034c26787490fca0f44030845b0b022b7437786750f412b762a485d68b93) (ReplayFast.packedGroup 6 0xf642a787cf2642059c19f834d205a0f1c07883b7032e07822a7c08b011a40a433b9032874f0e9c41f43ad8c3e05321d3c84100c2408415b81c922f10536a3b9593081d042e0a6810a83271234a6b414d832640f40a6902700c240840e082b7004e0b141ec83a7101245e47c543a7832640f403090210382022402d903100be0adc24484ab096212943a49033207240d43ea83d10a4a5fa4203410b80c240840a69027069240ac085805b206200840138551074e40aa085c841032640f40a6902700c2062cb9090210382016c81882b701ee034416882cb205a40a41a6837d0216197c0ca8499091a160481c90350bae4cac27993268327053481380612042070402d9031056e187c24d83ad0a9e40ac4208193069a1d54816454f875a034402d9031029a409c30f80612042070407b82bf058640a481681f1304e0df41a693530a32147c4308193207240dc3ba8bc50eb640d480e8194875b016c818814d204e187c0309021075a0d240c843ad80c240840a690270692064a0f4d36d2065064e02d90310936018481081c1056e02240a690270c3e495a0c8c05b2062018481080f70042009c06a8bc501a640d4251849f20724d74819414d80b640c4030902101ee0084013802d029a064406a8bc5108240d481582c1270649049d2825904a6127c81e9039067e098c819903b0c2a4d720c8c18b029a0644030902103260b1c1669029205a0d1c32f4193832640f404480612042070415b805f031605340c880bf24b2016c81880f7005a0964129833f064a038499093ef022640d428c851f207213dc81b84a30bce173a0c9c08900c240840e082b700be062c0a68191017e496402d903101ee00b41678259067e064a0c8c05b206201840108027005a122424d8499207a40e4167825901a60c9408984f709e65a720a6c18b00b640c40308021004e00b40c882cd03d240ac0a68251067e0c9408984f709e60e9c244849901a65a7481c43a780c240840e08089056e1d4c41f414d8316064416683a700c240840e0808900b640c402f82b7075a40f40a680430936097c7c58827204a1cc40b59356875b0eb481a8191059a1d821d6c24b03d240ac0c58191059a0e9c03090210382022402d903100be0adc24680e10e8e40f43c8863320761b0417083c127ad07a60c58191059a0e9c03090210382022402d9031056e00b41d6903503d24cf496780e104c2409481e930b1f1507a604480612042070415b818b03220b341d3805f00b640c41d69035091a02fc92c80f7067e601497c93ef0a3e059c81c9037078e03c42f481e8875b062c0c882cd00b60184010802701ea49040a68263078e4d621d3c61300b640c4030902101ee0084013802d01aa2f1442083d901a640d4815814d0946127c131933d207240cc19f935c832301840c59721005a153c81d819110820e9a0c8c54f207601840c59721005a06441d3d02b04c64cf41928360832301848108613205a153c81d8633207a08ec02f805b2062126c0e082b701121d1c3db80f7264214641d6851f206e149481c881b005a197c814819106f60a2c146978d0d42016c818849b00c240840e0808900be0adc1cd92f70d7617542f390348323016c8188061204202240e080f7056e4c8428f90370a4a40e497c816700be1d1c3db87410eb60e9c32481908cbf016c8188061204202240e080f7056e4c8428f90370a4a40e497c816700be1d1c3db87410eb650b49e68649834e0f043c243ad83820b1cbf19029206a60ac1d6454fa05a062c02d903100c200840138655029a0b3c2a785518912123432f454f80c2016c0c58655029a0b3c1ec902103820224818805f056e03dc05f92590476064e9f7903909624dba0a6d7211f8e1924374811280b7016c0a6823b20590536030902100be05342a8854f204e1e3481181c1056e02240c98747103618e481d8645207a184c877869a8327064c2a8854f204e0924010802701aa2f1406987a1894240d23c6c10f0222130a3aec061069240820c9c05b00c240840c982148eab0b0c164902b205221044b64193829a154402d833f00c2408402f802d0c8a18e499e975d04a240f481d902b20520b3435c8841205a071c0c9950307321e44bb2454f80c240841a4805a829b20fc030902102d61d5405a80bb09121544309806120420adc07b802f00f2106428c814d24b25ce481386450c7240f481d874d0a9d1d56017848901ee02ec03090210e621d3c5e6814c8e7f40b4a6890288ceb01848108021004e19d22a8c02f0aa2106a33ad42901ea40b49c1834d204d199635886bb281240f2260c03d178a43d4260903308d628aa2e4c3892051154602d833f00c2408401680d104b208561a4902680b7016c256903900c2408424481c9094240d45e280f7056e129c819808d25f2059c063801b00fa1f1a02dc83f042a40ac017841909e6146420d8061204203dc2a88535207207240a9925902d62104309806120420adcb9c902709861914087903d2046127402d4551842a40ac420802f0836184c20c84f32496018415b90370aa205b42e492590e6e5ce481386392076112403c4647908201e231fd74f207518ee31d80748c7b25dc31dc005046d1726030902101ee146429a816d029d10c64949256842b018481080f7005e085416082c3057e409c81690290832106c28c861313ee)))) (q (q (ReplayFast.packedGroup 6 0x184c343869a8333098c166932924460a34088c0f1078e0c0a085c3d1092e1f2c204861f204e184ca7d851900c61f0c994808d001a042c81488630b02044481582c104c6094c0f5828306f60df40c8d2c920450446994800d108253144139025038e072c0e19501204240e481180d102be57140e885ce82170f4424b87cb0812187c813861300c60234934950920565fb442090350216209a087c4352985042e3e187cb001a071c0e5902120725b5481b843329f6218c28c937a80e701a4a9b90290e721e4439887dd00ba5f1c0699383059e0b34815903d205a210435c849728ea1af41cf8afc80c303d4920405b801a00a400c802b012a5f1c819903b092640c43189064801b016c818810b2046003424c8493091a40e481990350b364892006c021004e003481c8111033240f425880d329ae04440cc903d0a9e003481c8191021e01cc813805b20620184810805f056e00840138043272e5fa47c5902b0e8606743e987d525be1cec31e814500f1067602d90312fd2066481e800d2072043c258810b204600bca7d840720660f342cd846908fe40ba0ccc111001a40e4010810b2046066481593b3206a016c8188073204e064415b804306b1066602d903100e6409c006903902220084013804325123e2cbfc90348223043c039902700b640c40309021056e04440ce8199207a187cc14902d05860b24815902924ca259c81a877d0faa53e48219033243e40ba0cec0d1021e01cc813800d2072016c8188061204203dc0588bc5108240d48158675058a0afc0a9903d20521d5c30f8be28333043c039902700c2408415b80f705a20b2c8169029038e0d349cc4111821e01cc813800d2072042c811806120420adc07b859b206602340888199207a0b4481681c726ed06660859023001a40e42cd90330b02043c039902700b640c430f94fe82230344087800d2072018481080f701622f144209035205619d40a987510fbe0662087c073204e003481c805b2062018481085190a3e40dc0878bc51082064481a902b01a2179c33a82c5057e173c81e90290c3e28543268198821f016c81880612042147c81b851900e6409c0069039056e008401380430ae23e2c81e810f251240d4bf49580821f0344a7e40bf8ae240f2039c00d2072016c81880612042017c15b807301a20b1c16682c1205240b4815808b038e21043a487e5033202fc28c851f0f72173a05fc0431f1602fc30980612042017c03982c12056210415b82c72052022c166902d038e4c5c98a810b20460444087805b206260b42068705086a0f620ccc10b2046016c81885810b36218c81940bf80e60b1c814808b056e0b04815884100c2408402f82cd205a071c3a487e501a2003481c810b2046016c81880bf0a32147c81b85e9076e173c819858110c502fe0218f8b00e60b04815884100c24084166902d038e0b1c814808b059e40f4062800d2072042c811805b20620adc07b802d26421f3c19f816702da09549dd97ed0332489481a4073801a40e408590230222043c0309021056e03dc0108027005a064403980bf207a20742a784b104b2034c19f9321038e40b4c0b969d0baa06740ef83ba817f01cc1b2800d2072064402d903100863e2c21780bf0c2610343ea873b00b640c42178061204203860b58078817f010c7c5805b20620084013802d04a65fb4a83826324524df2039c365001a40e40c8810b2046016c818806120420adc01685190a3e40dc0398147017e40f40218f8b0bd20edc819808d10ce03843098252817f01848108073028e052400690390322016c818805f056e03dc2a784b1017e49649b74073907e016c81880612042147c81b851906ca003481c81910216408c15b80f7005e006c0108027005a01cc1d381c7205a17a42b8903d0aa2031c2e8819d03324ba49dd94232fda2f04ab890248aa3146402d903100c2496c81043d98dde18bc81d43b789525e9a039c05b206210bc00690390216408c017808d000240cc03984a90b3611a439d85cf08d61fc42ec84be874f017c97c8749273a0cfc3ea800704b2184c4274365801a40e4010802704774a2481a41918042009c06a8bc501a6128c81a400d8216408c088810f00b640c40309021005a14941b2902704760b34006833f04b2094440e903d0322210481592cf04c60984812903b1f1600ec0b5860c8323042c811823b001a0cfc0168365204e0b3412c8111021e2074a3c9029011640f4309825100c240840e4805b2062017c15b80210e9203843ea903510be4c04819400d86ca409c11d82cd00c240840e4805b2062149408590230222043c15b80f7005a4fbc3ac87d503224c84045808d001a40a4819840f0c26096433c83570ddd064602d9031005a21041ec819120560edc81e423b86ca409c02d90310042009c016902d04760e9c06a8bc5108240d48159241058240f40c883b78c2a184c81d826304a50e9e816805b206203dc030902104764fbc3ac87d525fe0d9481381c90a4a042c811810f00be0adc0169321274e0034814840f058e184c2a78259207a529c38b8a608373184c0dc43658eba0e9c815805b20620edc81e861f06ca018481081c90a4a0adc07b81912a524c821b2c05b2062018481080f7057e0b0c814902d069a0d949f743b7874e40ac03090210392016c81885250216408c15b80f7058a) (q (ReplayFast.packedGroup 6 0x1f4c98a92df0c8651c401d90252a0e11548134643af8e018481a80431f1612ac81984af20624db43ea873b0fa64b7c98a808d096240e42448447178a0b1422a90270c8601d431dc0431f160034001803d007640bc81292cf03ea532c19f8353141d11560218f8b28da603c22a459bafea40822c7c0ef0b1d14fe29d815e8a73123421193e080c740c48138063204a14e481e97f9107d018e1568063178a1224063800d2ff640f425584b1206640e404683d12fd214fcb078747104e4c5c30c92df0e624c5481d840724420cfc31d92331f1514fe00681c92042010c13a8f8b29f61f4c3ea92df0e7601e431d81670b3514e616a80d129326062298c2d5207a12ac81984b1207202340318bc5091207d40fe902520520aac29887470f0e5312298c0d106b2606a210d02b0d82210421081f503fa409498d90288843129c81984ad207212bc81e8841001a09641ac883f048f111c12343598392072cc0f424780ba023415884892b4a4d94a6d803507aa494a11dc10d2072123c5e29507204a00ec12384af094e40f4819823b2076111c35b807521ea1cc439d902f0e9e1fc41ea84c50bb640dc20e85190a7614c429c90212586072412c833f30210436256810d0582091e078939506b2497a086d4bb206e1114256806900ba40ac12384210a32151c29f902102da191c398873b0e6a1d3c3f8864904b2043419f902302a2024405d81c701a640b42f3866520761304ba7902e8c932f1416682c7059e40b4814903d038e022c976424787aa40bc01e83dd206652ec81b8445095a2f1412380748c6f07ac9a090288bcf40ac2f387370f4619540368559018a05d457d833f06ee0f0c81683570e25179e06a817500f10b6e21980c52076540481286370e621f2c21980c52076540481286370e721e4406a80c7018219242e785e7205a40ac15782db07864da2324c433018a40eca8090250c6e1cc499494fb206603c481590250cee4c4a31bc03b01aa01d2306c1ff06a609622f3c2cf00d2146c81c84b126f9173e00685190a3e40841aa81648b9b0ab4420800d0e6a4c8c03c863d02ce05b42cdc33f02b915c61ea88413016131481d86bb2a7640f22a8d03b0c6240f22a7d02f007a111433290f50d2d11fe81081c71091091e39887c3091648ac81794db048d10261f0867a87b310cc21f8818874f48b4817439f80760ac4420958100ea409c398806926520ac4a629581205254dc8134365859e18cc40542d986ca40ec25994d705b10df697d873885b340ac36184a506fa40dc16c83a701a6024c814839f204e18cc35743a7a06e0194033806b1f1606240b690310866224a1cfd03705b2210436184a5074e4bbc3988043073d0e9e543896685b3210415482d105960b3c8169029204e0d141e1938d26464bbc3c7873105b20a3c81293c9073f3e2c0ba8079087e10cc817903107aa54ea1bec6c3094a4ef21bad3791f150d9681d86c3094a03d4935435984c6202a12dc33f0d92098c1aa95b9016b40b41e093548167019c036884120562f1481a80b501660354be3823f248221449d282b7207a40c481c87d30c2a4b7c13a860d006a001401d8239204a409c0fa825b2e8a4b3a13ac00d0a32146cbf2815e81635f1c420902b178a40d4036823f10a240c421a80b5016640843c080b10a4a40e49d28069204e18641a4923f047902c63c090212f8e21048158bc5206a01b411f8851206210d405a80b1016609d481c93a500d2409c30c956526c6102213ac78120425f1c420902b178a40d4036823f10a240c421a80b504ea0adc3a280690c32409a13ac4350fa21f5492c873b1f7a000c03b423f9f1621048158bc5206a02d406a800d01a20b1416082bf207a409c814861712ce1df43ea823f206210d408794f7247e0f441e6851902ce40cc817815f08f21dcc0b6423f9f16210481582c1204e0b1481e8617057e40a44b392ef0e621df44228779102e1ed43d182c3205a2f1481a8275061a059c0be9037068a098422483750cc601dc196820f006a00f4812822b047e40ba186c00d02be057428c8547067e40e438b8a630b9a1ddc1bd8581032109d6810884120560b0481382c5207a185c15f902912ce4bbc398877924b20b0c8168bc5206a02c40b590bf28ba146400180770882551c81742619f1619541308275204e0d14be3884120562f1481a80b501aa019c920903d0c2e5e0c3bc877d25de1e8c3ea8731056e0b8c1749231206e05d4224807706ea48fc01a803d065a40c4817822d047f08fc91642b781aa2f1481a97c7108240ac920903d10a2034c818849f021e0f448194261af8e21048158bc5206a02cc06a8069058209849c19241274a21447c5849f207a40e481890330e2e18541e8810f0fa6206ca8642b580ba484c97a9029204a022c15a803b25ad06761e186bc82230b0c0884199a6521a44166819d205206648188639209a4094a62902b0477098c1008252833b125c049823b2056098c0ce9508847707f404982cd011a0b54420819d2a02484c1aa932f2042209c0e0902303870a9c186419d859a01a43e586130c7218bc31b903107a2103c20485192dd2408442f90392fd208ea0ccc2cd072e0f4403187dd0f861f2c9948497011a218c0cc8841298a209c812950104be4b4430983550d42103c81081c12cf5066624b87c307a2115c3ee902b0332) (ReplayFast.packedGroup 6 0x10bc5e282b322a5084e15f872a84231b14140903c83d30afc45e40b5a0620184011903b01a202d410881e904264d64185903d206a0a04813920d2bba2eaa0f4c0610046096c0f4902685030aec14041e98782034406780cb078e40b415c83452f061de43be87b50faa07a481e8281206a4e9481c871703960eaa140c0431f162f14bfb41e980863e2c16c84ab03d240d212dc2110046018405a825b175509d62d483f684b7008c81d8633207a084417b828d00c202d412d903504ea03fa12dc48901a2033c06593a5093e40e412d903284eb0af40118061016a122481d80431f162f14217828120721c5c0e589230e4d08460118061016a1224068903b00863e2ca1c8307207a1b2481a8bc5085e1c941ff9107204e09d4812803b09da043c39887cb26da40cc2548211207109d6ba992ce84b70f440218f8b0422103c3e687d1262249643da8275067e0d6412d981284eb4cf4bae91fc84b70d6412d8355057a40b2108c525042102d606880cf019640ec0218f8b04d2098c8129027007602d481e91090efa4bbc3ea8731021e40d49d2849f207240cc42f94f9042309d4810410f885e544205ac0431f1600ec00682d9096240d481c8bc509da10bc910833f016102ce259843b08e60f3ca8887310f86115a030c0232076043c134902500c2409c30980b505d202cc81a8211206201dc5e28489095a129c81c9033011a0f1c816946d26465d02108c02300c2409c08782e9016640d40218f8b207609a4812803b085e544439892ef2e8203fe1e3902c816b010c7c580232076043c13490250076018481382eb01a212240599035178a0e8c184828d016a40c430f86210c3a10bc8a0903d2a2240e425587310e6640cc3e587c30eda02341e894fb04221d2c2908525065e1b842e580fe816b40d45e2848900863e2c01d84ad095e40e481e82bb016a40dc15b83f922f2408205ac03b088a098434280b487f3129c819808d095a40e424480431f16017400682b70a76171496b43a3978a12240218f8b04d2409401d861300ba003435886c5207a0aec30f9031080212b48199039011a098481b82b725ae45e4195c167061b14fc81042eb821e01848138613004640ec18686c505d640f403b861f20610c36186903500863e2c011903b021e09a4812803b00c2409c309832b206201ac9159387205e0a9421d83092a220b0c937432b861a40d40218f8b004640ec0878269204a00ec03090270c3e10bc8a0903d2a2240e4a2d8731054a1f2c9c3867700ce40cc810852529f50c36011903b047f1b24935410f80c2409c011903b021e084c81e861f206208fc81a86c906071284935423f804640ec0878213207a0184813861f2062184c2009033092e023403582bb00863e2c02e8bc5047e0afc9c38303061612b414c86b12072409401d8261206e0adc96b816727b10ade0e490210bde412a130c4450bb650f4a88423f804640ec0878213207a0184813861f2062184c200867e8467125c21d83cf27f61fb2109c6c5058a0c2a087c061204e184c011903b021e1ac436286c905da40f481a82bb0c3e40c45e2932d00863e2c02e8077080212b48199039011a0f1c816871703961d243dd869c821f008c3098671207502d60f6803b2a22084c3b8873880ef01ac03b80d28167184c16c903d0c3e40c4250885100ef00ac20d40618c26008c81d826300c24e7c81a40618c26008c81d82632a1240a4030903d0582202c059903100863e2c90683a3207212a4340406184c62eaca1c402380863e2cbe380230c2601dc8138069272a541c81280b32062185481e8061065502ce16080431f1608ec3d0407780465f1c30b8619207a40c4162965e8047008c0218f8b00d640c421a89fd004601ac03480670caa559caf9807681635e9401d92e280ef008c035806900863e2c8188435204e019cab190208047115481e97c70caa010c7c580b30046409c11982bb056e4e1c0699029047e0b0c0458967205a1de499192ef0f6a205c398807700f2059c186902102da071c1a6874d086101de0218f8b08821124817903727ea1d34a369038804702cc22a903d2f8e19540218f8b001a4e0c244802320623f1c21a8261206a127c251846f206640e41e8810f0faa1cec05a92cf204a00ec1fc8077016209c60b3815c816b010c7c583d1021e1f5439d87d10f6a023421a97c7067e1c1c1ac863b0e4e01dc058816706aa02d49ec426180863e2c21a97c7001a2f141fc9025259e07d438394cb205e14e401e87d50e765442011c2c12f8e00344288413206a098401a9253049a008a130c0431f160b04be38851206a111c35b95112fd61ce2059d7c700863e2c1389027272a0b04a83902501660fe48188851047640d2059c0431f16003405880b302ce2bbc0af817506aa1c2481b902d0a660984286d2c304a50fe60218f8b007651c4819849f06570fe481a427188aa40f4be380431f160aec15b938701a640a411f896725de1cc413890310936190a138c0431f160cac0218f8b04e201d215bc2bb2f8e010c7c580d109120adc321903110a212b42539035207240cc35b8447283614340e281cb03e2408c8169029071253940f690248c8710d48a942b780863e2c00680b1056e02cc3e9816725be50140ae4455af8e010c7c58061058a40d40698bc5091212bc25584b1206240cc81c936d011a))) (q (ReplayFast.packedGroup 6 0x4c8c28c8079046e059c1a6807782be4082039c48d00863e2c217802300c2409c1568841001a071c8108073046e1df4977873112ee01e4003816702be1464a26407380c20d1481340618046018415482cf207a01dc81a8073206203fc30980b081ff010c7c5802310820184167903d058e40a4166902d00ee40d40399031085e03fc81282d52fda055c817803d0217010c0858f8a80e701dc81a8061059a40b41639029059e40f415480d1004621040218f8b00e65d3c31c902f080200f421d9033042608ca039c061059e40f40118077206a1aec163902910820b540218f8b20761b442238c8701fe0924812840100e5042e087873907861e44a5f40b185aa010c7c597ed016103fe01d80750e624ca4a62407780c20b1c81482cf207a008c420807720761ae407f931b204903fe0118061059e40f403b903b0d72010c7c582c700d200340fa807301fe5d448178441190e45642008c850c2a40c207fc0431f160b3481682cf207a210412484012062067421a8791270101ce0fa802300863e2c03082c7059e0aa406880c900d20034819807328d640bc02b803307b61a0a03bc061058e40a404582cd205a0b3c81e82a90046010c7c58077206218e498c944908020f84819849701fe097cab7833f2c960d4c81081c70ea503fe8148841204a0f0c3bf407780c20b3481682c70046210416a807704be0f0cbb4407780c20b1c81482cf207a042c03b849b059a40b406880231082010c7c5805d02ae409416f839f0d6203fa0abc1f500ae5d14ab7410b80c20b3c81e82cd205a0b1c81482a9004621040218f8b205e00f4214821302ae40cc085944e842721040218f8b04be01d4812873907860a3cbb7415780863e2c817842900ee0184163902900460b540ab956f304240920abc0431f1640bc214803d00c20b3c81e849b058e40a404582cd205a0aa4011884100863e2c9b28359282e055a03bc061059e40f424d82c701a2008c42080431f16184c317807720660664817803d079a10a4a374199a2b2084203bc4530d0501860348061206a4c0c819819900ee40c20ccc061206a01a425080d300565f1c81d8639289101de030903500d2114c03b9039094654dc06997c705b219fa03bc061206a008c0218f8b001a01dc21a843320760b6481b903d03320d640e48201a04205f40ae419985620f44249808d1082010c7c5805d001a4c5c3a393150f6e066442f840f204248841aa833f205a0f0c9aa41998562210404680431f1601743a487e528ea1e2c39886132a0240949ab80b582ce0ac42f9931d07820b8435884d108d6115a03bc493011a018481a8069004621040218f8b00ee40ec16c903d056202d439393650c2600eca809024816b010c7c5800d06b2072c0e4902d204206640ae873102ce01e203bc0231082010c7c597c701a6129481e86150d725fac9c0406180d2008c42082d500863e2c02e806120765f1c360844701a6122403b84212062279c81e8531096212ac12c903920660cfc1ac808d016a40841aa973f205902d6292911d29f6000c3ea873b021d01de0218f8b2076111c01186c10966210416a800d00ee40c432284ad094e105c81e86d1207240cc643824b048a0594109824680ef008c4f386ab2079018601182d500863e2c030903100ee184c319903d2fda0ac4058c6bb016221040218f8b021e00d4003803b109e40943e981f50f2208a414682dc81631aec24680431f1610bc42087310e761f2c3f8878880ef0184818802305aa010c7c59501204a00ec08787390f22528c03b82530a62202a03bc0612062008c16a9501204a010c7c5803b021e1ce43c894a3207a210413e86b1016201dc81440b185561faa03bc06900460b540218f8b284654da030c0231082010c7c5805d001a18e4826810d204a40e401d848f00c240f410082b10d760964130833f06b240dc2009033011a1d4c19592d680c318e425780768047010c7c5902b004640ec05880b5206a018481382c10c7208ea109c1c92041018605a9035205602c4035806100863e2c11f9025042640a44b3877525de4c44398827f04b640cc04a80d3058a0b0c81e902d09224b8212dc23f204a084c814902b00c2259c3ba931125de1cc413f825b016a40d4058806b004640ec0218f8b08a6122c970902d0586034c48d862d0c621a0a13fc1f104b602d481a902b0162010c7c580d1091212bc970903d205a09fc1e393508427096c05a9035205602c403580232076010c7c593870426554c25386b1205e40cc140c03d087643d211fc0b5206a40ac058806b00c208fa12dc0b5206a40ac058806b00c2008c81d826904c64094813823f847e1cc4977981d221240a481e84af270d08fe0218f8b00762f14006951126ae11140b3816b061a40da05ad02b004640ec36483030163008c81d80b5047e02c2108c47909a903fe0218f8b086613642f99036816302d48188061004640ec0218f8b206a2f14217825b20660a048148093270e4e0c81380ff042202c207fc0672042010c7c5829910ce0ae407f4299838e03fa140c27b04b640cc8189035016a008c81d8281204e098c90683650d050a0603080431f164db43e992df12cd096e12d9034816301840218f8b057e4e1c18480670532408481283490161096e05a80952706409c8188061050240f412d86772051096e24680431f16) (q (ReplayFast.packedGroup 6 0x153a0a2c073206a016c031903100c2409c011884100863e2c29d8547206e40e422285db0802173481987ef097e15c4a6d40b58016018c81881c70396166a005c073206a016c031903100d6008c0309027055a010c7c58841016a40a40a2902f007a10ec05893650e62023400592ef206608dc25394d1068a40b20a2c0b52052024c039903500b6018c818806b0046018481382ad00863e2c420805d07aa051498b808d2066129ca6880d3205a0b2c0a39585249d051e0319031011a40cc253922a828b02d4814809300e640d4031903100d6008c0a2841b29a2034c20c902d059656120a2d32300863e2c02e80231082016c0309027055a018c81884a7206602343a0875b095a40e4a79878b00e640d4257903d0d760b841e080d1016a40a40a2902d077a526c19f837b071208dc811800f075206520a2c02300c2409c156884100863e2c02e80632062129c81984ad207253cc3c58073206a12bc81e86bb14ed02d6039903500b6018c818802300c2409c15680431f16210402e808b03e225b4a8193170c261e1c40d8735016240bc1ea9445083640f406886bb25b20a0c34e83c107364f9c81640b1807a10eca88407380b6018c818806b0046018481382ad00863e2c420805d094201cc16c97c701a60b2c814808b01624c5c4b687350c2651ac1d340b180e6018c818806b09420b64be380d305a202c2039c0632062128403580431f16008c0309027108202d405894d12052051c309922d205e00f403987e10e6a4c8c0388145271901ce03190310942051c309841b079601cc819805b08ae11ac2f893f6828f01cc819903d00c640c4250806b016a02c4a68902900c2409c0f8805b00460ab400689670eea1df498887df0f760a0c34d837b0d62135423584590b02063c0c840b580e640cc04680632062128402d806b0046018481382ad108202d44b681470e7d02d60118061204e0ab44208073206602340218f8b00ba016c3a487e5207a51d43c58063206212842678613245a106c1ec902f079640dc01e80b525ad051e02d802300c2409c15680431f16210402e800d045e495c002833f069a4b5c1389020816340b425081c70396408481c85470bd501ce03190310802184c0308063206201ac981802305aa40f403982d3205a0f7404a84a100b6409c15680431f162104006924f24961464c1490210a8614ec2a38203206e40e401981cb006a02c481d844917b502c6039902d00c640c4927805b004621040309027055a1464c1490210a8e40e438b81cb0a7640dc1ee84a100863e2c02e807725ae5ce449188170cd501de02181751f1501ce031903107ba128402d806b00863e2c0118061204e2104a689029243a1004309819912ce45f481792ef007a1cc44bb843f206e14ecbc99021039240e202dc0632062016c039903d092e1a5a039c063206201ac02d84890046018481382ad1082010c7c5807300ee11fc81694d12f3d016e05890390046018481382ad1082010c7c5807300ee11fc8168063206201ac02d92488163008c0309027055a21040218f8b00e601dc23f902d00c640c4035848f093a125481a903d20660b4498140778912018c818806b0e9a40f403b9039091e125481a90332606100435493bc80ef1d3481e80bb00c640c401188410a6a4daca73407380c640c403580431f16008c0309027001a01cc0ae815f067e150c29d8547206e40e4247849d092a40d481e903305b2016c1ee930308920b2c814938d25de1cc44bb946b006a40bcb6d9611245901ce031903100d6010c7c5802300c2409c420800d02ce05540b2853b0a8e40dc81c848f093a125481a903d20660b6402d9303089201e4a0a82cb24dd018e0068063017601cc058851902be05540b2406380c2409c031903501fe008c15680431f1621040069153086640dc03b833f040201dc0308214828b0cfc0068167028a4f4203bc14d00c640d40218f8b004621040309027055a03fc32182d9207a454c214902f047a1df43dd819d00ee5cf4819849f2876084203bc167001a14640a38076833b01848138063206a03fc0218f8b00460ab411e92ef0e621df43ea814d1082454c2199037001a01c4003840f0a32055c81081c92072128ca7e415782fa057a0a6c061204e018c81a80ff00460ab40218f8b1082003403980b10a3205940af833f02ce5e8207fc61f01fd02c60398067029a124c24c9033016240e20a6c063206a008c0309027055a21040a683ad01ff186416c903c8163018c81a84a300863e2c98180b1085215bcbf984d28163018c81a802300c2409c15680431f162104ac0903d05b20b2c30c902912ce1df497787d50e62102c003897680e7008c030902700860dd2031c4030046018481382ad00863e2c42097f900c610bc246903d00e640a404982cb01a6019c81080ff10ee0174413931726ca1d0c3989323000a01e40a4823680e7018481380431f16008c156848d085e5fe481e840300c600340f88073205a0b4405880ff204250d40488095204640cc0e283d120725b542e687830fc20a0c0c7845a81ff00340e081c9204640e40da8591034102c6030902703e2022c24680431f1610bc01182ad108201740068827262e1d0c39893230a3201e411b8167029201da039c061204e07c4045848d00863e2c2178023055a210402e800d00e6209c98b87430e62) (ReplayFast.packedGroup 6 0x408c00480c7018603040218f8b001a07540098063205e130436086bb0aa21992031c05707aa00cc0f592510472151430993e88027002c003902129ae072481c80431f1610ec2228013205d016e00580072042535c0e4903901aa010c7c5973b00f240bcbf484452062004e9fa9036800b018481580072042002c06a80c700863e2c02e8827262e4b5c50b87312646001428c80790472101430987c8801f001c810800b01aa010c7c5808b011202dc81490231f7e1dea004c00b10a6002c06a80431f1601740039021205a071c004931726464bfc4138731018e018c8178013204e0d341f592570c7a0424039861300de003c08789f7206214649f440138026001c810902d038e010c7c5805d0016035400488270e62018c817805b006a00ec812807583ea002c06280c30182010c7c5800d04b20944309803320ea0f54819825f206221a481d405b800e408481681c700863e2c02e800b01aa4c34004d02d000e408400580c300863e2c006808b011a0024814903300b640940fb9751205e018c398874f02d65172031c00b00863e2c05894d680b740b40218f8b000e40840b580431f1600240039021038e002c06a834725c9004e816800b0026409c0318077205e535c006808b205207f404690330016030cba890250112408c0048001067e001c81081c701aa031c0218f8b25ca05b402d87310e9e27dc28c940720624fbc81c85e9076d016e0218f8b0016035406380752746016a03bc0630012001c81081c70016535c19f80072042010c7c580770e9e05ac0a5407780863e2c39880b080e7535c0054063800e40840e380431f160cfc03087532055016e81884470c7d008e0fa94ca8027001c118835c800f002c0788023000e40c429d903700863e2c0058013088a535a009c023000e40c42a390390a7640dc0218f8b2056016c813800b01aa17343f78013206a123c2ed84bf098a15c4c0594db0d76256481d401381e6002a003d02b00b6409c15680230a32001c39887cb25de018c03980ff0472004c20540738046146400387310f96018c815805b204e0ab40218f8b00160354ac0903d25de003481a848d080e004c11b833f02ba07641a293d72059018e003873100b6409c011851900863e2c2178433206a40dc07f853700e640e2003c0431f16002c06a800d000e05740b383d300f1001e0218f8b2056016c81380230a32002c06a833f000e40e429b9037086601dc03c4007855a010c7c5800b0932535cbf4810f0c7a001ca26877c80b740ac01185190016035406080431f160174006805b02ba1c241aa8353205a0abc031903101221cc48cc8983207212641ac94d72fd21d0c000810e8123018c81880431f1640ac006805b02ba0d5481682af0046146400580d500ba1f2c048903b086a02cc2f39037269a40e424c83592ad902ce006815d00461c2428c861300e6600c9a69038812300340ae835300461c2428c80910c2618bc03986ef0a8240e2048c6550f62010c7c5800d02ba0d5481683c3055e0cfc00580d5018a0174a809025012240dc9a6903909320d6496d94f3075640a481987170cee40f2048c0431f1600ec00582db207a042ca6b4063801a016c0ae835300461c2400580c70a860f7c2c1405ba056008c00580d5018a030c06080431f1600340ac805b206214ec2a1854b0a8e40dc961903904b2534c20a8639207a00cc81d849d006a1ae413094d680b7008c0ac81670016035406280431f16016c3989357204a07d4128825f301201e202dc7cb004605640b3902b0a32010c7c5805b2072126403182b1055640f4c06902880c7010c7c5902b2652002c06a80c500c640b4039861315f6540490982590c6e4092039c4990f96002c0218f8b07a61032031c4990f96002c06a80c500863e2c02e81cb104e06e415a405b8046146400580c50a82152496194d72fd2096424686130819008e00580d50182010c7c5800d02ca057c19f816700c240ac011902706aa0d6c1a9824f2059008e0119031001a05940af81670016035406380431f16016c07f9035085e076c03c87310baa073202dc06120560ab40218f8b004640c4006816502be055400580d507a6454a011c00d02ae002ca6b800b10a6016c81e80431f1640dc222800d02ca057c0aa81670016035406381db00f21cec3f88023301615c481d902f0c625d54933405ba06e018402d902a80c303c4005405b80863e2c222800d02be059c00580c703b640fc011c5db0baa40e2005c0431f1600340118063206201cc81a800b00b612b42579039207a072481080610122055c81b84450bb640fa048c00b00c640c402d84ad2072072481084170289018600580632062016c2569039039240840218f8b001a059c0ba815f0a7640da02dc06320620184813800b00b640840e3902d00d6534481480b50e624bbcba5405b812201cc81a805b00c640c40118061204e0ab40218f8b001a059419f80b50e624bbc11b823d000a184cbaa93e9206602cc81740b5812201cc81a80632062010c7c580b10ccd0246039903500c640c403580431f16008c0309027108202d481694d12052051c309896725de1cc4048853b206e05d49f8409180c640c403580b5205a53448148147001640840e090230122608c0694147816a40b40058073206a018c81880431f16008c0a29021039240e429a90372456)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10362b4972c88174a0c2c444078d0a386a1ffd295296d00fe01f93090e590fe67578e5e87eb03aca0743f3887e10947d243a9902a204c3d7887507510fae047829e87b71a1c3428f2087b32af45708bdf0232369a1eac02f003e04fa1e9c6b521861acc86443d182b6044a1e7ce630d1639e21dbd6f70ca10eb602b93ce8757085c10f8032816302c45a4811f15e10ea68ab970a874f1a146cb43a399261a1464b439f873e1a141abc35718e10e7e63a8ad906de30da1c5c4cb0da50e06958958686fb38441b48d9686f72d041bac68516890d9633c86ee86b7141ca8b827e86b3545c19a435798660dbc56a43539732335a1a7cd65073635c2195c4e70b8e149a186c3a1266d0c1e1d0929e86073c443458f5c85d703cc9e142e18aba56ba117c66f045d0b7e37a95fc81eb10b4bee405d81ea017216ec0652fdd0b6e2468a5085b30bdc15042d383660642163c08720a50b1624c96f485831bfcacc42bd9dbe3bc42e08eea857319ec34084af2af90ade02992a8856b1b94ab04043808639fc219842b084a3fda021c043056a10fc21b9002856b474c2228ff28087010c8ea42b18dc61bac0b94257859a095a157c5c10bc10aae380967e855317dc2fd83f485370634a8742998b761782149d01302e2438211ac15f2e8605920e4c7071fbd06ae2fb86590c45010e02191ee82a30984909838c81af047c0d5405d894a21aa008c0d7006e01c4398874f0f96021c02e81c909323ef429292d70022054411a840e852318ac546428d8d0219ec16586ae851317cc99241ed83da0a4482042838512081a13fc313066900d619083af006a578a13ec36106c60b34286427184de0986166825884b74af44dd8bca84a35ac419b424f974e510a124d2b5288604b49d7424799da304caf68d2e848b0e6c99b423fa696089a11ed3c10d0108eeb418edb07de3c1a11ccad90d0a2b5211bc53702c508ce32c840523f508be17986cc842b17dc37c86e084271be43ff88350da9084643782018f5220342c3838083eb3fdc2388ff483e3250c88d41c38386073464941ef80aa57441fe41ed812e0a448768295220907ae00e802d0271076e6c181d59af20fcc6bd41cdaa0a070c1f68c82839704c4093954c838f0154a0641c3aab654120e0c66d2a8906e655c81b90236047c57b41b9969a04646d1410f87320e84746409b821e123404d419d80ba0ab496b4199820e572a0cac31929925a520c9c04d2bbd064608181a0831f0c7c0b0417387be10720b6cdd71bcd055e2dd88e482ab16ec38c92ae829b5adcb158f1482970e6490a87a70789051e0a386570cb6320a0a3cc850cba331a0a2c02d003608a2086c287054902de09880b682171a8c474410985ee1b4a07fc6a728390386b70833a817f5c34a2140bd86320cdca53822302b600ca05cc319257d02de11194aa816b00bc00f8136816702cc08d811d175902ce5ee81191b4902c60488bd502323672048c11b023a2e9203dc07b214605c47da407b82d205ac7d340779e2a1a2c7b640758b723d8a039cf4b0b823d9a037cf692cd63dd2031d2610ba9018637286ed06c1016e2028628808739fc21d9004806b1c0caa292b32bf60d841e4920d2dba5d62011ce390d1a33c2009c2870d01003e1118135067500367d4816f02ea05ca005c2d101a500261498b19073a0e8458a40078d5e12ac3404005800200149099469000e0004002975d04c6484c14d921b00123f1c1c740098002039c04784a72705001e000800524265d7413185fd0536486c1c5867b000e0f74253841916a24912003c5fd2b69001614d807a80071174a3440018002002c078902b055e40b41559029056240f41569027017a02e4003902100863e2c0019031000a1cc4c0a85190b9e14942de40058016535c0218f8b01e240ac0019031085e001c81080d501c1000e00082af205a0aac81482b1207a0ab481380bd0172001c810800b01aa031c06080431f1600343229219069e0d5cb2c816b0a324664c0a87308003001c810800b01aa010c7c580010176535cbef80032062010c7c5848f092240e481e86450219000e0c9800a8003001c81080431f1605ac001805b0e621f2c99480072042072481c81c120460024000902700c240ac002834f06ae003c8188013204a531481481fd0385004e00594d7000e408406280c30182010c7c5800d03ea008c817843b0a720f34b6f8613080e40dc12985192fda02fa007c00b29ae001c81081c92072070481180431f1604340ea84c2800b002ca6b800300b61ce442187910e624ca400390210382408c0048001204e018481580d5018a010c7c5800d001e40a4002902525a24bd412f861320761b0422386610d1a0b72007d4eb03a651f2002c1ef2681000e0048001204e0014030902b000e408400580d500863e2c02e92d7006a000c01e803b25f240bc812833f00e90016006808b011a0224814903320460e242cb92c88003001c8108001204a07b4002873125de0d2411b4005800240940218f8b0076001c810800b01aa05ac038400180863e2c003902102d6002c06a80612056003c1e0837d001603540218f8b00e2016c0008004801f01848158009000e408400580c500863e2c00780050382408ca6b805b0e621cec97787f1002640c4bfc903d27ae0cfc1dd938d0b91004e00580072042535c0e490390382) (ReplayFast.packedGroup 6 0x192600b96968397005c0e54195802e065207fc01701fd191e00b93028017005c0054645802e5baa172c01705c9190e00b8bc08c7f005cb89463d802e5aba31dc0171e5d18de00b96e08c57005cb6d4621802e534230ec017270d186600b93668603005c1804617802e2192069c01701a500ce00b803289d7005c27545fba19a4354292909e8bf31a2c6bc45f386da30fa2f5c11f02362ba22f3d75906c1176e067948e8b9b1a1477345cb89be45d22dec6851d0d166e3458e808b2319bcaf845878d1a334a2b8c68d19cd153e2fe97288927060c24944e989d2148e342868d1a1913a66848efa87134accb2b92b4862f0e5ca4043098d0a3a2a0fac1f51daa1a1476941f58d0e1a2c77d40e7ae12039c18441698dde033e00b93c0819b0494061c0172d1d027e04f849480d706cc0f040678712068a032c1f72ef9010600b81312dc50096080815e804307d47ca4017804a033400b95251216166c2a740178b7a008401280cd019e019c00b80410b6e552c03285db12a60ce2032c04100d601942bf8043271e291a033c1690a46030c033806509d217e444f890b03c619bc0998a5b097601ea0b4c0c32c8e1c3c37383170671033e02085b70a460094035806713d61c042ab84ef13de16ec50240cd819a16f406795491125033e2de8025019a15c4a9284e9002e008409e954b019e030c2e684d90b96179c0b488aa8ae3227c7ce895e819b009495995270e06164406695250b5a17ec4f540cdaa4e01042b888d4804b033401280c30b7a019c2c380650bd60034099926c8bd700942bc85bd0b62030c0f145878a3216f445b85a90049033601285190b522352012c0cd0b0e146401245878b0e17bc38845c986360efa2c3c0cd0b7a1b9c2c38338819b14642de80cd00d6019c0328021002e235409e85c90b5a21e42fd86ff0bd60034a9f90d88bd717cc2f545fbaa961c4400b85bd004204f443c85fb0bcd172628c88d512061724a99406988524602012c0410a461704a938a47146229e49c78a4300d601a4012801707fa2a642e583f12e8d16f62de80410a464a8452386170b822a6434585a51445185e95085bd0082291c529868b0b4a282a066c559019a148c02085b729b243fc30b85472da21704a958a268c2f156490540cd819a185c2ac85bd0042075c00b87110dce0ce42d481388c2f03342ac81d7102216f403380650042005c09b85a9001a226444f855d112511fe23f90eb21e118561e3835c8bf7030c2f981e28bf316bcb8a45cb80d6019c0328aa51f62172c89245718b6e15c22f5d54b0bcf01ac03287e721ae43442148fa68bb701ac0338a348b9f1bdc1d096708b9b01042db88a311aa5794950857111e5166e066806900ca0bbc2cd45cb88763eca2e4c0cd018601a4bbd82fd0cde15f4b5545bd83ba0332262c4c52225166e10e826e8ae301ac0348067056a52a22a7c93d0d1a294a066c0cd00ce01a415a890e819b153c0668571077a166c2de86690cde17241ce89208b931724481836d123221fc20292a1121516f6a9985710b7a19b4489868512391726035806900ce17122dec0cd077a166c2a785cb073a16f41b680cf00d601a435785c9153e22cc52f8349132610cc20291770aee296a2e4c54f073a54c403485c88b972a9c3428a988b931a4c46c8a5e8b3726842b8866f11ed16462bc84e911a9161e01080170b5a04e22b8c0cd077a153c035806900ce166c2c885870ae216f421a85c5932644322dec06900ce01947e883491f5d161e035806900ce01942c38347068a3eb421a90fa8b23153c06683bd0b22265a2cdc9f90b2316444c08a05073a1c54387870113d60db4449857b0afa166c4f445918e2a1c3c37f87010b22295c551899d073a0db4457857b0afa28ec2cdca1d0a451646067806b00ce019432c85910b0e269c4c68405225640240b594fd111608cc2be85c10a4516460358571239610144c6454f93aa153c34289de8b0f01a40338583868e0d14880457180d2019c23cc47922f5154626f95208a9f0334035806900ce270c2a895251396153c37f8703077a276c4be84050adf264c886834521f515467cc854f8e1e19bc47f42a98bf20aa22a5c4c5222115266a0868f1e3d027604e901514e647ca2a3d2910dce24b22a2c67b0d020b2cbbb40f581a20efa04ec09d01ea40222a1c5431cb212e472e4543896a12ec731454182ba264229fcec1186114e63428da48a631a146c341db83b636841f68d92891f58d42478db48a431c5c8e6425d84ba0fd2213c4272fb1147e8f291f70846481227bc9d1023e0d62276c087011a416226ac3472395133eb259722858b022416244c5898a149428e91c6898b472428f91d089870c641b044c189ce3a6a25fc4f709ea00ca0f8c94303e2412423a912c894f0b8443a964289471c0c4964051890a0142250c0130956523a24ecf791eb617047c3449b9b92598c762449982d605a47d04497a13a05c47d74495850e0a8a249c21d06790b6e16d873d28a512466fd8e3b080a3892247cdc50b8e36aa246d6151ef5122e2dd85b91dd111fe1a488e2876f0edc923447986924452238d685187111be0598abb023e2be222dd0ad00010ca61dc83291dc91156045808720dd10c628d851d221910862ae927513c6112a20bc81f0bb9104e14286052e39103e2b084e70b724f52103c605040d)) (q (ReplayFast.packedGroup 6 0x11ec33d448b89161882435c4670b69122e24581dd03b2222c0c187110dc622e407f867d0cf65f0c435488ba56a0ce494c97af0dd603fc33d867d10d711eca7286ce8c431884435887f8fda094243cd5d52f2e4cf41e448778d0a2ce2435c48b0c43188443b886b0c4256f494c487786364a64029813902065e741c94007800e19f2435c6210ce217f437f92990e22014c0c181048fdf3fec89d9006807b00f41a490468c4318843f7486985960a2a433c09d09d1218e33e867f012a033a3f7c7150e1e1b9c19c81830fd9188691b88630ce21fb42fe83c903b2060c95a833901ea1fbc31082230e823e8c432c68108be18da431d4e50ce21bfc38887ed01e2218c0c1923690c74ad419c92cf0dd6218ca1c86832f3219c2431c223285619f433880950d560b92430d1e523ba111c7fc485f9f9a45ac217916690a701541fe48518be24e42420c2f70fda21043884109aa2a042223dc47b2e311cfe6608ca30e7e3332427c84f1fb1210e95a8842909f460c21d918e86e34f7c1b887a30e6e50cc836843b20e5212e07a841e909321247eb842b1fa921262198445230d206640c8fd8908b21141a483452221211654091768fa33f648c4842f231d16562ca86ee8d53539c1f341418f9e1f440a0406980d21aa2421d73303112106373875a907f5a4c1fe482783064a6240ed2cf25a20f2240dc02f003e04e240cd1830852462240bc0c503c5202e96a90608fe3497419e47cf8bfe0fd43e746a98fe23f5a245c33d0306094215ec6a9057a122c77b48098d162dca3ddcef50f762f423f8cfd308463f523f7d2d128aa0c5400f80f500160b023f6c5ef0afd01a6034843b085e45fa034c069230d00de01c803700011fae64496ed18f91c9695983190e061c923f3d5c1083e010a3f2d6470fc317bc38a47b784ee09841e44757aaea59b40ee87750f6e1344ae087110196127c37286e3018612041f3409d8eae027206fc16b0fba3ec2038c3790f461cdc038943301be423421490868fbb10ec214912484e309c41e447d580aa015c19e47d38e2a1c3c373818306711f4613587cf84a2061419e47b783b21f3c1e4818325324ad43db47cf84d21f360c1833c8f971adc1e447c9930a25923e3d30f00fa04d419e45ffa60a538419e450ba59e4cf419b8a2f067901d67e2831b253217fc285406f80ea01ba300c4b70976382a2ffc6eb0bfe18023e1c115253101be7aa8f810b8e01ba3ddce5d1e0238041088eee80eb59ac03a806e8f730cdc19c805324791ede07a84d88f6b4984ae0450b8a161bba3c0c7810679108625b84208f67097c31796f888430fb420284208f1f1a34675463f8c7e1e3c01947b1a7a6511c1534783851e1e0a3d3c6851d451306b5184c081c3086c070419183220e4a3d0c637066d1e4625a8d968f1f065c194446f961a1a2c58140b388de02cc5a7478d89763c5a32fc2f30f1917ae2f5865f17411e3615082a7242651ca066c31b019902de7e280b686571bd419544ed811213b23c5c1830376144409d419d81ba06723c4c2d12fa11e1e18c8e64813710bc04d41cd88d607323c2c2632f811e0e06e92e6872358cc1c8478180aa509a3bed3fd2e62058238cc6851c890286050979a8c03180438c477989b2121a260c4c11d31030e31b80c28807100c52640c38c8600b4061477789ce215a066c0cd25311dd611094ee891b574c2464773873a308230bc31b0c2e4a623b8cb971bb51db657d827680e701cc2dd8f5284f30bf413c827725ea0b341e447618eba088410c80408ebb0cdc19e81310c6d010631b804106711d6e19b83390eb3051472b4651863a1942175c6cd07920bac36947418e820a823abcf93111e3fcc21c90028eab040c77247538c6e1c6638c83388ea344a46dd474d87da3c7a325c64d0c951d2e18083c8820b041409c47498dd609f23a1c4f30e851d1e34486871a2d135e06280d109ad1d1684c9017226e445c8a747438e125c9a3a0d5e105451cfeb248cae8e7b0fd40c44109ae92042417594ec8e77541c1e4473985e649e239ac68d1a151cce14395ea8e6300c400f82288a1b5d641ae406180c21432246c48d1ec90816102867e8e5b5864617472b818e174a322c4eb0c891c9ea58886e8e4b05f41b14719826a1c622f3c3210bce0e3a34ec2a10d3a0a8a38cc12900650d7e2e384e706be0d8c1cb81430dbd1b863448d3e8dab0e6c361c5c12ce11b061cb967086b3137c08f83590a011af618c92b50c2f185c19b464989e219222edc467002502de18d80b72942065c2ed421187425cac2dd818d04211ae63468c0c8d6f4b4c0f146b58d1637ca356c4670cf51aa615e85bb0b8e3b82351c6851bf90fe635586ad01a5043e1fc8de107f2043c72643f987f20e647578e028d43144419c469d809e08aa34dc3210b620e341c785a32a1257141b3469786de2b220d6c1ad0b1519d617d82e901a519ae09792b485c70b8c17880d28ccf03140f34665818e0782236cc830d0a321a0f8c36b187d00860f8816b0042232423684751f2d19863308c268cc7198c1b4836f1601198e6a5836d15d119861068c0c8cbf17ac557465183d60cea25fc36919cd005e00b84be899f005c26742b7802e0ada1d5c01707550ca600b83288573005c15c42eb802e0baa11ec0170479038600b80e0817b005c05e4199802e0662326c0172a99) (q (ReplayFast.packedGroup 6 0x4b14950878107820cb41e3846d09a2070c1b891bd22be21cc8c0402180221c0438792c5254209f4174802100d20f2440b81e3077e4a640298105027251840a288e90ce101c63428c4a80d3004438092c510224a8403482f5044616d427780710bca155a038c4ef2e06542c29b87b90b3e119c31b406980221c043878671103a1c0438792c525421d6c37580710ca5008617480110e021c3c96292a104fa134428c83c1065a24cc134821d0432088412f83f7079202bc93084430d6e0c6c94c8199020a04e42ab80f70206174c1c985810cf213a403482c506920dcc3cf879d0fbe1d3c0a780fd02a6037c0108fc101761162174c0110e021c3c13e82e90ce20cdc37586ed25424b1432892550e0221e43e5833d258a4a84a1380190a26498417245138e0201c438742e9a58a4a8419e94270032194406c82e905f64a8493080d28a17315461f8b83190232241088c7e89d73f1430b427d80224a8438092c5250e579427583190f0e1ee4279827c89d7004495084eb05ee0b4c284d261060113ae00892a10792205c1e580110e025794950881724c2186442892c509d60f2419b875b00a6521c151810528f21e22275c5c90791122e382864d0ca51126420884e88874cecb98815c887b2dcc1f88b4e86f318b45a8405780ae20fa145c3790516112421e84431fed1226b788985140e1f2201ec489007a10a421d91c4891346f47f4842f237511ce2fe885d0c9200ca22bcbd9051910e623990dd219d0de61458379087e10dc80a43799ffa11148f0437186e212d425d8c9686e3330c25b8c9085834e843f840118022075c00881cf2c5a1c4437383390376004215ed12f29aa3eda03ac07519010a761f8964885172184145843908764062145d0110882481209ac5b10b660fda078c5af07f501ee59c8b2d09722cca01ecfeb08463fb2008c0110a8e00f407587c6807b00442a3803d00f616bc17e85a924c24c94ad1407b81e201ec008813500f600f4008854704d20dc41e4828b0e221b9c28a8338851715e428988170795077e0ef8b6d096e2cfa03dc01100f6004401e95750a8e0874110821904d20dc416984eb07921d4c301828b0b5249843f384e8851715e438586ef02830c6c35b4135867a144c128403d807a004403dc33d0a22094201ec011007a145428796b1067100f6008807b0022151c01e85af0b5221442d1837105161cc414e8141026a5544447926108d10a762d185af0e161424288929906721bacb8085452eee1f6c234428b85ee53b440b8859038b039424a83be807b00f4078c01100f71c3c145871480eb1704644403d802200f4338850f246900f61bc803d002219c440e85470bfa1bfc91a80750af21cc493082c10d6e0f24038c0f1287100f6008854706f21df41e0821b044616a433885af0c2617f449d86ff246a01d42d1881d0a121d4c28897bf0c620f9c33b803d054603943a0403d853a1744268832d007a0af43dd80710d6e0af42e881c513e612e46fd403d8ba20b14034803d06921fbcb34806f0c0201ea1bcc01106e34ad428892b2862b142c54583c8858b3ec43ee82c48187030c8c842d39f8a0c52165d2cd0e750b165498fb2807b01a406f803c85733f1449b428b8dce1a820efc4b509762d120a0d6ff0a2d030e7ed843b230901c68c890e120264ea48984011802201c419b833d0dce1bac0238141020901c600893a102820042032c09508be030a008c1df002201943f6977a80cb0ae400881df00ca510c32880d880cb077c008822104320874038806509d101c61fb83fd07ae516401786030d020b2c145406583be004415c82d30442087403282c500e2010a032d24f083a539c158802f0d0604e403283c880e300443f6403d86f21e8c39b837100e250cc01e43cba5320efa162c5f105890eb67ea84251fa50a2e145813925310b4eaba81de858b00443da42b983be004417e82ef05d20ae4328833724aa1bacb839575000d017602e864728d107166f98ed71cb20714b5e42b983be55d4110801104d21c3c3738339027200bc20e96470b560fdc17782fd10ce077c13480110c81071676b8ed10b8e3b3a06cd57504e1004600882510f9a00460ef821900220bf433795452aea1eda03cd24f29ce19ea008c7d303be09a40ee825f043a1dd40b383c1065a1d5caba872503b224cc05480c3005e0f2c301816509161c4442182b9075a0fdc57f846b0b4a0a3492682d30912036400882bd140201e4807845706f21e943f1401190920de43cf87df08ae0044222842b200100468ff900d212a44b400891ec81b3036415e9137232e0d243a240d98fa21fac0e28fc3200a3e6c7f38fb7202e036415682c4838b10bc8a4912723ea46cc0e288948fd746d4808912f23de452c90182ad20f60b1215cc6030fd6493c15c4079a0f601e2420c8411fae10fc8c04841888a10dc7e947eb808613a2245c1df0eea09a412f87251266030c301821d079255d40ee821903060ce494c86ed1096136c2458aff0d01122e30183e708ce117c2da41df83be122c2ff4759a312460c211918e8c83591c310c5ed0e29077e245887f091618840ef92b525320ce4375864107922144b8083be8c83122c420862083bf122c310811500a604e4013802f0eb20f241cb88510d9e190407f81df0afe1fac1fe80428eb30bdc3ac488f8d021814114488b8d96) (ReplayFast.packedGroup 6 0xf6268804303e9008626883d700ca16c423383e3002200bc1dc870b0042105401e81f48043019413596cd004215fc395962085eb19b4ada40cd80ca03341ee82f50ec2024c06484af284a5e1420d42f580ca03341ee803107c2109cbc282f5043a5f1432f4427819a01941f083dd095e55d414643dd812a0f743b040cd80ca16cc03280cd03435decaf286e710520ce40998314819b033403280f52e6a08740d0948307ed0f9e06280c70d5d068637686eb07ce52d43b0416d8c060bd2066c0cd00ca5f1441486e708fd033603285b109560044066857f02d905460a88e6c819b19cc03280950ec203340d043db808609ac13b41a187ae11b2066c0cd095600440b6d77b248a5c5c35740cd819a019404a876108ce4caa066c0650b6203342bf415182da0e846eb8e50819b1b9c03280950ec20f8c017962080cb05440328fc507ea0334008802f063603662d281a080e701cc06c42ff99fa3a1a0a8c3f502a208841ed4277884e585c23991e1085647620a8c0651f8a0fd4066803125324a4c18d83db2bca5dec33786e50dc61c0437f818507ee054413b82ff0b6a222c23386a8884f109c28f421984321a2c3468d0e891738143458e1a884f109c8ee842d23a911ce21b842523e511b63808a4a8887119c1f343db88860196032821d04a2019424983f487971a147a8431d84da0a9a0e3c3db1f0d01961fa8065038e08862be977a843334843478f02838f0f2c03240bb9cd2393c1cd839d1ba9019623683f5038e0c7410c822101760194af286e305e90c7619e8337025a1bb437386eb08e5071e1fa81c7063a08641108643117211feaf280f4838f11b40e380f4863b0cf419b8125025a1bac18e94b50065071e301803110d60bd205dc2210432019423f86eb0dc6180c19c81c70176190a23fc68110d219ea239c0650a8911b62a383f488bf2dd422cc68516f504e63aa813888870c6cb9a80f487eb0fd4221821d04a1110e1fa83c72ef60f2a1bdc37b0d0e202220ac3530d0a1a2c7088f270742398a1fac5ef078d0f2e2d580f482eb1a2c3428e1082df05bc888816b1fdd05be0b781751f5d07b67c6816b03d90f1e00881e481db00849e280ed054d0c562bf87012bc90bee20d94450802034410242f5adca19ea0d0c1a11dc90b4e7f78429238d0b06319867c85731a243428ae519f234846998d39081a2e72114c6eb10c907169a28f6e820b117c34040f581ea1a2434386851a2903d62a4868b0d1a3462039c0731ee616e47b040d980e63dfa061cae7017f1a243468b7280434c3c03e80470679004600881cf05820082008c021017e0fd401080bf002209aca9e40bf8042004419e8337008e1b9c37592a1258a041202ec6712a89008602e802103764ad202ec02100ba02fc17b94ed037606f415182c9079502fe05f8fc5126624ec49b40bf804200442d8805d0b660fdca9e8701008202fc018802f003e13c4338864d082a21e4b8884ab03a6002c17283c880831d7410d8223008102fe0108761043a0bbc01880d880d306ec94c405d804201a418d86eb0dce1bb402e82d300420f240e9976d01ea002c33e405d80420174034c1bb06710176008953d00ba0c6c37682ed0dce5ddc37586c50cf90176169805d259e008400880690672049c09880c3045207ec408953d16a219c405f848a81fb2c443428b0c81870044134953c80d31b9c387805d259e1b9c375831b00d2030c39894e52a7619f207bc74d1e79030e010870f0ce2575405fc1d3287101a6373933280bb00840dd833c80430044a92801125421c04962870f0042510c95a80bf063207ac08287b92e3e1ecc1b1402180224a84010805d00d20bdca76885b102e0712034c0110e02579496292a10186004438092c5254257943ad831f0dda4a1c2d280f710b602bc034854081ef004438092a12bca4a1c15c850880bb00842d2805c81871f5441f878080bb0044380870f00ba19c449980110e024b1495080c306364a6492a87b903d608840cc81050c0649848ce40c380224a8435b83c905f6078a02ec011258a4a8407b805d06720cdc0f5822301bd0176010801101ee1694380957510224a8437686eb06360c5407e82230faa029415282a7057e0bd402e84870cee575429d85350d6e030a1c9cca718c6331456d8cbd081a2e521bccb6506e71a145b042e99c6a0b2e3428e3082a71a1479941419e721a1479b40c3802220442ac92c525420f0419680c302a6050446982c50596316c62e42cb859616ec65d8685196d0b2e56983b12e5a32d2162cc9f0b76327213ec6851c71030e285814102a6030c23f4153994e318c56d8cbd2e5a2e52061c0c30742318425d8c5c8283311c5c08c4918862b0c2068c3a818721cc0618717232903f600892a10e021bac07b92c5020a03f4081c02b07fa02ea07ec31b254218dc19e957508be50ac3e540f7aaea4b14950875b06364bf43e540df927611ca05dc08f012a03040658778815f1334072848680d34cac91286ce804300440109443256a02fc18c870925424b14aa281050f720d8c12f862f0595008613e80110e021c3c0108069015e19c400888110e021c3c95083790c620c6c35b83c929ca5e7a057c27d004201a400887010e1e4a84aba82690792498420d814107bd01a600887010e1e4b149509255067a509c00f9261083655d431c87cb0022)))) (q (q (ReplayFast.packedGroup 6 0x3bfc7738ef51b0e3c042fb86f90ab6182c30784fb041f2084acf420b841607042518ea304963ce2105c4a3014a1a1428483f10a4502969508685014a0704010820b1dea3d547be8dc309be1be493a85f70cb20562105c021094602940e082470416206c2ac828d0bee19647808d871dce104418783130662397439988e68417008425180a504160704107828c8823137c7cf420f8bee0edc37984111b0e3b9c26f855b041d10462fb84cf1b6211cc30888310ff61044b0244cf8ace1bcc20285c12f0d11ce2b386f30bee0cbca9084118b4a5aa21dbc5f71e0237447b184df0df2056493a428d9dfe3d7c40e85670f7a2084acf8f88848f4a843428021067e1a340d087a50a4611b412385670bee196426f86f9041f49cc0acc7f90ff620bc10740a58416128c0e0851f0d0a3a8c79c824b02b21e342bb8f910e860a341db86ed09e20ad42678263075602921dbc159051a57bc2a9840108e50a3630183b684973d1476d8f2d049615842e092ae84973d047a286f3106a485c76d86ad1e5a06ac12293370d221e04733420f8c220cbc42a420b89461e1c00a8544829f12d4b24401589a2077c342868b1daa128c78385671442287c01083a707ee059c19f87530496233c2fb86590de61f8c400864f1e1e05642bb8743223e00548b0821f07560f6c067841108020a3200ac20f04160cbca9084e309ca00540a7464f8ace137c2e092b684971c0c12596250cda17f4787864f0dea17048b2481d9dfe3d7c93a8f40903719547c84809a1524bc485347ab86261eaa209c21708251fc62bd92448fdb083456047eb8d1a2b7a3f3c68d157d092601082488fc720b43de84ff0a0e1b6c483478d86461e321e8c4f307a11f7623184112e211ee664383f119491e1e342823a8c5f1c140c441078e0e0c643c387b9020e57cc1b086330c7218bcbcb444f8fba5f3a172c0d305ca113a05ec70906320cdc10d92b510361ee405e87dfa59a0d8a2f3c3af0bcd1f76014801904551f6e4a384508207006408144fb8f7a1e5441686112b860cc427d885687d7024c1f547d5805a0c8c12196fc8fa717dc34288ce8fa30fe4001447388e619ea3e6c49f2b811f2e01895ce8f932d1408e8f068f8f1a3467247bb8d0a392a3dbc5f72bf11ece14382fa8f5717dc20740a5814a0a9a3d2c6850d1a338a3d1c69128d118ee143948d0942531c31d479fa532193418d819085070c9c141478d84864afa3c4c6851d2d1e061cb96128efb1a3466c4779859212620efc68503bd1dd60108d888ebb0e9c3ae47618d1a1a2c66a475d9b9218163438d92850718141414743805e1d0a082c60302090abe37a82ae8eb72ab434688868eaf1a2c6cb43cf8d0a0f3a1d3c68b074d1d4e34586851e4d1d4600984a108d11d26143948f07f2001a341c6912c25194e66f868f1b2502c634186528123141c894809101622aca374c6e90e911d361d790fd2bc65424ae2835c8b2b0c842ca95e28e8b1a3c3438d468e831d446d2473b8e76338c3478d968e771a1c3448cd48e57054408784050ee11c960b281888e0b03ac5d746ad9e823cb42028eda8d535c1436746a18d161a3467446838d161a34607465f8ac6567a329cc190d1e324a26bd3b51a61093e41e80d2832b00841274017802e06521b3c53d06c5044e26b95b880cf0d9c03381128ca317f4bdf4099971e306404c8c928c9b0084be14649824a04b401940e181c200ca320c1df0d0e3c5a31bc41518950b9e06282e705921d0415184830d9d18b634486851831189627096a68c2f386c2e4c6851c3d0e8e1d185c88c031a1465245c9999214de3438c928a2705d472186871c190e8e34583a2882b1a2c62040218a2616cc01043f583421052010c02125420fd229ac5792565147e34285098d1a3492010c50900420c6495d92b52886049c2e445098042180428f95450a1214d228fc0210c02185c28f85368c2f1c0c18c8129025e5bf4a21825f2a89147e01092b30af25d0c28f45378e0615fc29b85091f21180695a80208bcb0a1c0c84273a51622720fac1f504e51726381870f04be5bf22a4c4b70f191516af680f48a831bd43798f588a6f008418c87b906c5147e28f94428a6b1c0c18c836302f24aca28fc70306321ee499a83628a270084af68021292e03d2286c7ab2429110e22180328a1719f433f860308d1077e7bc868b1e3501ee0ef807a8a13097ca2144cd8a1a0e3a24cc0ff0cf9110e00b8442892f05f41ae449390c6024c06786ad0065097612e818888ff17dc312447389620a32236c6850d1a3512233cbfb15063d6a213c4270d0a1a3467d442799f21a2473c44159ef21a2469c44098d0a030e3468cf4817f02fc06143e387c61a243468ec487c734143428d0287c31a2c3468d1287bb1a2c3468cfe87af5c0c77242fb877a0e3212cc0d104b10b4ea73966d0d9505b620082fb006205b210ec57b2ef507d602593ad2bee01f20d0c68d0d0a34ea066c1a1019a0b4a0d0d1bb1fd210cc8df40bf817e1a1457240ed82c20032066c43f084a3faa04ec6850d1a2e7a032c499092d008601085ad00c900860328069004100f606883bc8043019401087610126006401380cd10c5008603281a1019a516403280cd00420f742044021819a180c33d84d1004201941eb803d01ea0874be280ec807b02740fa402187ae008401e826b04a1) (q (ReplayFast.packedGroup 6 0x24b4008822702220b042d382190b660f8210cc5d10d1a1a2c10c84d70b660fdc68383f122c50b6e2d980f48583002c08880110e0624b495080150a7e05b494384710d1a183c10c824d0cc108662d98218849b306c2678c1282230054005811102e108166318ccd197a32cc61c87ab19110186943874b01a20182088c703256605f494386e903b204442ca874c822303fc33d849908f6486c367811106b905c600a816d8d0a1a3460e400b8022002a0adc68b159505563428ad880c31c0c030835c813716ec659400b802a089caa2803502b64a1c00585b30b620fdc05782ed0d8a466c3c2830100b3081423192b3037a1e2c0888059013502be1e481d30766148a04dc62b2bf5002e97e92b324c2026c00a800b0b4a02c204dc28901e6216a005c015049a4b140ad80350726498495995452b12205c28c928702da156432a86cf0d2205541e483970ba6002c30c85b502e20fa40578677013505c60b886dd0db218444158831242e1fec3908091058905c609d8227058205c416280910ff220bc308868d0bee306a160cacd155613dc56041558a7e512c3968155031a1a34604409b8276089c1c9809b0eb60b6a04dc13b044e14fc160872d0b76026a126d2b30afe08ee00a81978b5e02c20adc01525665514381819702b617f411d824d05e204440e9835d28724d3a178c5fd0792074c1d983f92d1a034a126d54502b618e401a86330e06153a11dd2b32c5a065a101c7ed157d065e97e815b0bfa4acc381823b032e0c8c1268366832f08ec962813b2566056c2fe8197006a0054aa283c90766136c101979f0d5618c417882b52952174c2d283f70886562418442db800242ac85890b3215e116c16d430987ee089c30c805885e314cc1a8420384065512160caad2f523e3211dd2b30afe16bc07a42038bfa0b020cbc02d003600bcb2986450afd056eaa280150ce1028e12f826307d5005600a95ed019655d4064809501261abc33f409f86425234a5083b501461d24178809e8147180c0cb80cf0756028c086409d89ce4f5204bc09d04fe082415382a1012e09ec0d8949106fd02763c98799263e1da41bf81b104f6025c1514015802a01de2f792b2802b57b4184809d00ee005401092b3006a16cc2ac8545037a5734104815b0d0a1a2c3e483a682b71a1434583a7079e08ec1ad8f06813b19d404e84ef06121c2400a95752a8a080c0ad94810766498430c93ed2b9a087c12f8493079b0c94b92415b813a02862d2854480cf1c240f194c70142087c12f83ab0c5613cc0ad8066813b01dc2da83092aea005440b92610d5e4acc2ac867500ee516420d851f075e174c30c95ab013a0eacae6409d8d0a1a3405f809d084e1424b968d348137438486d8fab21aa0f3401b809a8a3f0c2400a851e8ceb01dc00a830f8afe4aca03bc5af00ed05c685b81711f9d01de96295450caa57b4aba85a30fa60084af686150ba21a1434588cf03be1d4c1d380771daa0c3c78746158d0a01ba298d1b722da1dfc8d4452381a603fcad082048a3f0f24930867488270c8c2094503ad7e58ea1dbd01f22e244f48a891b901ba1a7a103c61504dd080e191824324a2080c10343758d160fc46c5435f8626103a184d5ed06125494010835f03824b141db868506e9138e25d87da86eb148c1ba8d8706de3a2a1bac3750bee1ab4379865907e215ac34584e31b2e16946dd83ff0e81138e1b7832f1d2e169475b435fabda0c24a9280150042070496284e30d0a5e8c2fb8b3916f62be45b68659087a1bcc2b3837b065e16945b2432f89c20cba184c7032bda0054010835f06121c4438781c10ab21954298851f0d0a17dc35686f30a06154e34585ab1b2d140e1b7811d1d163ab41f884df02b2140a28fc51f0a631a1434585ab16890cbea909129065e1fe441786108a47370c1b78ebe88db0fc426743759d920dbc6e6435f8e0657b400a802106121c442bc846c86130704af6802106ea0d7c291853106de0c22291c35f004257b429185530d0a3afa291c021002a57b4291865906be17dc2e887270d0a01bc3a18eb71d5a0c3c6ba47438ada0dbc6dd8db10e672f2ca9696ce8e4f1a14356cdd106de3b321afc021002a57b429185d12cd221dcbc886590bee57b400a802108b2182c3428af916b60c3e38184050ac2103c187832f02e60d7c8b4825f23f5182e3428b648aa70dbcac7452389c6147e28f86851d91147e1b784f18d0a3732271c68516ed11b6bd183b78a720dbc3d34375802a57b401085a50d161e241ba836f074d0056ba192a1002a41f400a95ed038200843428975150a2a8452e8a03137e17dc189840f14e2168c52081a187e2068200ad743002906862ae8410814b0c841d797aa802b57b4950868508da02940d0957529020ebc9598559004200547be8f551b863bd473a85f709be1be41f88d36802b11b405281a12aea073ca40839725661564aa286550042005427184e507e20edc37996710b4a01ba272cee71b0e3c04aae8bd089c72ffc7af8dcd2aba3e22236c4a3014a0684aba9481072e4acc2ac868508d911ce25d82ae88db3d047968f391e8a1be436140158946068411d80148343128c01095750a3e551432a81a10d0a11b429183f1076e133cbde428d8e4e0b7a052d5ed0149092e93982478f7a083a105c32129190296950868503820294010820b07e2) (ReplayFast.packedGroup 6 0xf2416d800b0276221c0f183e701ca03cc075826f24360d541e9812c80c700d4aa2806304c64bac2814063861e1c0c1e092b30ab200d41e483b305b61f5426d800b067e018c93081e327da570430c80d501d609bc1aa812d0b46068c06b83b70d6614c206fcbfd01be372a0cccccb18662e3c65f8cad2aba3282096cd4103da2dca06fc11f1e7d01ce246848f00e63dbc1af8f5c81af1234247966917fa04645fe8e7b1ef63dbc12d8f5c8163180c2ed85e4813b0e6c2dd829b031a0ea2048c3130dea0634273933915061a444078815108e1ebc2fa8f8e802b0c842f390fd075e1c1ca8484cc80170054381800b00520064064809101620c6404e92870e22094c1b181792e8a0cea058c01500161a3422788f08123002c06480270e06024418c8fc5002202c4a92823507760d82058c0112c6102760059545002a24ec33840918016005400c80cb0056009c47a888306de240495980912a4a08d40eb8579121a04ec43e890508320ff448483f10bd217ea048c00b002a23d4441836f120200d447e92b30ab25f1c48880911212047448283f10fc60d6c3eb88211182138c4789515123d02460609540804b0c6405892b5004a086ca21400b80ee002a00bc7030e2215e43879743020d002e0058703002a024404e92b52886072c0cc8711256a510c0e586bd006204b4092866b0e0615dc0bc84c301be0e5c00b80d70d0a3e0206bc0d70d0a3d5477a806f2b361bd439787f283971c0c943871102f2037a0ccc7030e22002c04e809128861af401892b5025a049408a866b0e0600542ac857702f2130c06f8397002e06643428f452d5214043de882100de177a0ccc5770ab219ac342966b2992137451e89dd1e5905a606f81790ce21c4a0aac55b194d037e18c87df098502760488703002a027406f92870e1e4a8432a8155193e33046558c31190217dc37c84df2b3605661f8815882ab1c0c06f870f0caa1c442ac809125424a1c04e800b002a05540b48199184e322463e8c851112083c2fb84fb0c1e1f8a0ccc00b0122027406f928725421c0c38885590e1e19540aa816902ce005419f83f1033230b461c84cf186906661f887e30fae200441b81991966333426f84050df229342fb920f089a14ac0d586270b8612f415d877a83330fc43f182f1041e32bc2fb832f19520fc43f1820f0d1616946464169802a31a464d8ca30df2005465385c12ce20e5c1058c5682ab1c0c3889287002a0bdca7683b303b205f406986e91079037e04892a1013a005406f8202824f091cacd40df802a037c0aa81110d0a1ee41258cb08223156c2b38c7c81bf005430040d78d0a3ce204ec4a301230054005809d0122035ca21821b04464ad418c87030222066406f812682231c0c2bf80250e1a080a06bc0150122002c95a94430436088c18c809d0e061a14088819901ae55143348127817a049c0b440d78016024400a809d0d0a044438180d682234ad4a21821b06321c0c2bf80250e261c340838c87194a1ee46678cb10b660dc4b2440d78e1e4ad4a218223043606643388107039626e2048c09d002a035c10281eb0e061c442ac8015058a309c0888c2b0d1630a41f88c2b0b66169404883ff185d0b16381870f0cd219543888559002a0c8c162830902210c8e34b8c6486130fc4345830906de31cc63385f70de616941978c6c86132b5c56585f70de616941978ad0858b31a41b78acc840b002c04e870301ae005401a87110e1e19a432a8559040a32046188c9f198233141f885f70de61a2c1978c910b4a32d2102d4ed072e1c4438786690ab2081461c8c350de659c42dd8c2f0b4a0b063458c28840b53b41cb870f0cd21c442ac820519123214379868b2ce231e42dd85a518fd0816a76839705ee1c4438786690caa156410283f10fc6208443785e32da612cca438691058204741628c63193216cc04b8b94858b1564a5b94e91972169464a42c195ae53a456d42058ab2329c65186f30d1659c464585a50589035e00a839f013a00549598559006a035c3428c3682ab1a1466740d782aa1a1465287b918c2047428383a30ffa16cc2d2876b172632ec0c680d6813b027455a83c6813b002c1608015013a04440f587030e1e19a43888559258a0bc4102869b0b460e5c1844205802a4b14381870f0cd2027408882f103d61c442ac8205184a30b436a8c22840b005496287030e1e19a417887110ab20c8c2d1820486472b3c1b78c6a840b08141b78c7318ca314c3d58c6c840b2b5c5628ad1041e17dc1898776813b1c0c38786690e22156496280150b46179c04e82051989027696285a329da0e5c1788309190230c46558cc118ba32d42fb83130b8e0272184d6c52ce10bc637986f5195d04460888c76858300540b8424d8b5e0dea0b8c5af07450446b658ada801704440058171250e4a8400a82190d720b041f8868d049a307a160c68d1821051663483f118c90446251800a81630c6405881110676051411dd6fd259a057c1b040b18632510c95a8131024e4ebcb7e400b801602c40b842198d1a305a058c7030e221564aa286690caa005411d868d016230346088abf18360fc42fb86110b6620c45be87fb176d080e3428cc283d72b4c618836f18dd002e104944300160054b04820306de5eda088c1eb004b0094b7c95ad2df90096012836080171c0c00a800b2542))) (q (ReplayFast.packedGroup 6 0x16695a8014804b0054012805900424ad40e5944280b30054012870300424ad40b49442804b0c640108703004a4ad4094823b288500ce008801580ee057c019800b029a057c00a803300b2002c65f92a12a8a4acc9628ccb194215640e09287199216cc29b41c18ce253b42d38397196e52dc27085bb104208143de8dc72c0e2dc20afc15f002a00cc94381a38b660e8a0afc0330016057c65f8357195a320c66584a31942065c663415f80660164aa2867129da0e5c0af40d7897654ba04cd61f0fde10bc21d91d6802b00cc005801501ae0d5c381928709464a843888c83195a15646508cbf1996026410340d7802a00cc02c81a301ae4b14a7683b305ee002c95085a50276221c930885107ee1864a4382a30cee10e464940d7801600cc0d192c501ae32fa0d1c01500b253b41cb803302bf002c9598559197e32b44ff8cca829b4a841ab40af8b764a5c9474015806600542d283a2802b002c0198015197e02bc06bc00b25424acc4438ca10ab232dc0338cca815f4b1400a409980c62e3a00ac00b0066005465f8cc9190612ec65685610e060d5c25182531942170437a82af09be17741cb8823100614a40a18361064231c40af8c5e802b00cc02c95450ce2005404c81d907f20b94232946881331c0c00a892d0066551433880590b6a07643e882e4802b00cc959857f0b46002c9598559002a15fc2d78cbf0ba2035c12692b30016144426885592b12177c1498821048e05342a1880d08cd00ceaf6803280cf019ca5b40338132549401981a301324a8405741a38066026495085b303c9019e94a928e8067019c02c8099256615cc1fb81a303a60b949598413037a06d43c595cd046a087c01980cf0fb9068e9598573254255d4aa281e301ca0f9cae68217043e097c07b84930b6903de38483cc80cf016404c85b3256615ccaba9545254204ec0f183e728b216940334099abda026204fc5612ce1026604f97430131027e0d1800b038e03dc10781c70346027c5a3800b0c8207040058efd0ac2152434385a71e3a3c0c78985b92a5d027e0d18b470016068c3208099041e073c0e381a3013e19b492285590391027e2e0800b03460264123820f039e071c04f8ef91db2156c0cc420f838e068c005820f01ef3de47ad8efb1e3e03dc79e814f1f0d083e0e381a30016083c129800b042619b49228559168e002c32081c98dea002c2e08247055e17741cb88232af6072440184031bb9091e2a484b91da5084e3208247168d083e0d1800b038e0164aa292b32aea520432a8559072e083c12586410b822d1a101c5610e65068e04c97430b66068a050c5a51edd027e00580590142027c25d85c103320abc101839b1ced068e00581c70382084c7bc8f5b1e7a3bec7c180a1034616947b642138016084c129cefd1ef62ff47ae8dcb1e7e12ec890421384263d447948ee31eb2159c25d82530331084e1238dbf1de62fc479b8f77023e157426f865b0d26101428087f30426094e2d2848c848f091c76c897114b1091e2e084bb0142066479d8bf92242371a0e3c4a3013102be005849b0d0e02ba04cc077013216c418740d58b82034e25d81988133071c005809901aa091c00580d501a602642e0849b0bbe207c90b964303823952123c5610ac62cd20e3c30f048e0164aba800b256600d4a408559072e168c06b81c704971504b388640848f16bc1874235864a0f4202cc07700b108b63fa95be841f3bf47ae8f871e7e3c842108f848417107c8fa42058de659c20afc2e110ea0912030c68919bd01660af800b197e01640af80610409065e2b38196840b002c9508cad18321a3c10242079b9636840cb8dc6840b332c6198c931942296408f85b3171d080e7638ec31d3e065e2e0819683d717040cc41a38b7259344c441998bba267cadf415f80b24a84af6806107ea57b427495ed001602840e0815f1f063d6c7c3849d1e7a065e4c488031046567a0afc00b0d12350c6908d3f094e34aa096c2e110e902862b3958c80c3128c02cc00b00b2028403040d59b5a3aa41b78b5681a7599c6e540af9682364c1b78e948143002caf68356813336fc75d836f16d101861f180bf06de0182031c11f14b101660058059250e55d402e406199be1a246e4405d8c5a332202cc05900ba57b4113405d80b20174113954504be4acc38180a502fa229c1ae82b507665db4003405d80b2089c02c82db006a002c02e80a1017e0ae41fa84271eda2fec2068f3c80bb551413483c9076600d4a71825f25661c0c2b987d5045a006c0af88a7000d016603081cf00ba00d403080590ede02ba02cc05d00c216c401a83c9060216cc1fb95450d8a0bb495995ed2b121e1402c40618e06018c49692a100ba57b4959800b02fa01841cb819880c357b4030406380ba57b400580d30766018c09d888701aa002c93086190132000206ac05d0016018caf68cbf2bda00d40058b8f18be2b5465085a5081a32da031c05d2bda065a02ec06300b9034e97e83c880e712d478f406380c65514039826325661c0c05292eb092e4aca039c3c1067e018c0b383770f3a1d3c00592b30e06029449681d92542073c1e483970766060c0be818701a6081c90d80a102ce156419f97d703460fd42a28007084e13a422e85f50cfe1a4403985df1012207c38f80de80c7018c16d92fc80c74acc0318573006a) (q (ReplayFast.packedGroup 6 0x2c6034235823604646a7422b8fe6485c3fc883b0cb61a4c38d83450c51089644e84050fe61ffc19585a1188d07a60058c3e8367002c63285f31591064611a8b10825b04b4b0e413f8a1600f4b0940cf95f216ac56080b1aef616bc18a40adae0a1872054c00b1c3500a6054802901824d8499d816f037600a405480c1015a4d847f740ad80520ad405480c122ee02c405691ac816302a4060811500520ad416a933b28ae21148889147187a2e0497883c524b21efc39b8765286606c2056c0dd055a4ceca2b9111276e451a054c0292f86522203bc0b109d500a61dc8029063601dc41492990fd2064417d85a10ccd01deb5983b900524a6418d80ce809307a403b4045986a31cc1b48c4c805300a4b59803d05ba0ef4161807f008a01240d94029877a0b2416180292d820a7c054801b027d02a601483bd05860b2411583b9077a0b24161802901920b44b598225057a418405480ad28b218fa14fc29f0456089440582bc845708ac150429f80a601340d9c29f05b104fe408872480530074016813f02ce05740068029026d04fe0d9962f005a007409f83bc836700b400e83bd158204fe40887250052199c2d4813e805300c4014801d03660ca215ac2b5059a0ef215ac2b504a20ad415b975d0572456c15082bc8573030416282b885b3418415e42c5aeba58fa15ecc05180e0da460542b9a46a095215bd2352ae50ad691a956e8283050464f82b51d3a28cc0e542b5801638641b48d9f0042327a055d3f70b5a02aa151c48104ea134a149c369185509be2f58b2f179204646bd4269970e30ac08c8acc840316ec0c68200800f523414386eb000d096e458972a816f1ecca4682d1016d094e0088ad50016312c1b68c70849b32fc65685c11992094c12685de84a732fc656855b02e23282126c81f242e0b7cb218691198e23a462f830d0016312a125c00b18720dac628424196ae1a145ad409580421f3a03bc31b00ed024e0498019012a3e8c9f540ff84821c5407f82498b56320c3458c78848f31941b48c3e8197032c2a540ff848e16ac2d483f7008603ac03f801901fd091e40881308483507cad1423d8aca4ada11dc5c126be0b7a11acaf906d22ca2109cc2d06d62b3a103c02b2d5a1074b36802f02c20af20ffc24103fe0bea101c58308f107b62c085d0838f07b4101800b014a071c0e292a10d460dacbd641f1801607c456441c7814a081caba81c6841f590c43a88252b3d081e05282070d0a3be2103c207041e07b405280110d0a3bf4b21886f0f7a1a1c76985af1db229b40e78970840f029410397ac841f029410397ad03da02940ee86851de5081e005836b0d45080e0088203014907b605281ed040616f400583690d45080e3428d8283f715f4b4d82030e2907b60528021038f1a1464140a583f63c040f68ef5014a3bec0e38bd12542071499b886f0f7a081c76a95d90b623b6a103c1c70b662f420e3c207038e361a103c1a703da3bd4052832d040e3b6c95084e4840f3bec34585af1da907b60f68e8b03ba07ee0f68e8b0022361c0fd8b3884071bfc33840a589d23c040058e01073a3a2c1cb9481190d00d63818035014a4aca0fdc00b06d638020fcc56900cd07b60058e01038e0da46c341c78042321a0e2c1c7038a35f20e3cee3038e002c6fb8c7d06d60da45988e850b9a078ebbd866f030e09e20e9c66f0211072e17e866f05d5013e14382f705b2125434e95710f96013c0fd832703f208f4250863b2a390726bcf975d0ca1071eaba8c7c838b008463e41c190be3f2c222842b1f9106fe61683691889039607295e08103020400d815c81ef03dc2468f5c832b47a48e0871723d505a614594490911057e2ad81458b824ac416f413d8bee189a098c63129cd04a61c394cc82073c84706839d1d2903de24681c4819f01ac77240cb88621312060d19f26b502f66098c6b05ae32c205cc0212eba0bec1669488814703449b9408f8cca107a03ed3cb01060be4153407785f60b0ca44405d87ca11a202cc14518e10106062943080672d3c2ae8b5a8057107c20e80c712b9009e59d8b79080a2d72012c26b054d005e25893aa802b02cc1ec86930371002e00b92a1002e5d0c00a800b004a57b448b4025802e00540058917002a009c0058024804f1fc400a85a30016295453e8a6b152227ec1018a9c804b2a5c081899a802f005400588ad004a005c4ec402586de25ac0108916802f00440058015115a032c0608095011e00ac013801912d6245caf680172a4a4b1426c8a39027a0ff4243811d0872286a00bc0150032030400588ad122e01f4aa280cb019227b400b88a72969005e04780930146097c13181ed1291005600b801506320094b45803301721af41244033802e005418c80252d1600cca9280590082079202cc00b002a008401292ad00b9009600b8015032a005c38480150632008402c92c50e22009407b83630a7a01dc05e8131019d041e9a182a280ef005c384801506320d8c29980f7004204a439882b6804b005400b802100b24b14a848025017a510c0df95070545009600a80212cde04a200bc017004a016438395ba802f01dc2d6801680ef005400b92b50042045455a800b00ed005e00a8021004a1c1c02c815f002e041cb3b415f806614d40f2414dacda107ca7386a88253510c00a4077995a32fc6658a591941) (ReplayFast.packedGroup 6 0x2c56d8ac715aa05c4566823915561a2c565868d157e02dc2d585a5158a2b4c04e8ad082e3002c56a818d15860044563807515aa4b149438acf15ae2b6c1ce817115a617042b0820483470044067418d8d0a05b20b8c5ab02b505b603b8c370016313c1b58ad902e205b20c5c3450c4d05b69508cb1194a062c6618077186e05b45c9811f14da1ef441080a50ace567c667416d994a05b465880a50316330c667814f0b66325a0b6d2a1025f2b640058247189d01de0058c4f002231d40c681a3025e318418d9299199201dc0b6412f842a04540978ca5014a062c661856703462e4c66483f10a0e0e8c3fe876b0b4a4af465d42158316330c0088c75014a002c627891f067a0ce4373892d194a159c1d18cc907e205b411185a5045232ec13d850d225106361b68ad88317333c0058c4f042a31d41ce85a1031a32ec6309525196259ec0c582ed186e0c6c77243098016589a180c00b2d8107e608d81f8810305fc040414f87da053a064c0c90ef10bf6005866285f3002c87142f180162c8a16cc00b2c5d000e355800284930084635418d8b4232ec1248b93031a002c6278ccf2a4a0b6465842ed80160854ad9424983a22b6410a8c7506da092210ac21503ba2b6210ac2150493002c627421586d60852123c36d06d631d410ac011186d01d603a82e70d1616cc63c41c589c2547c28241b38d62071a03ac1e9048e06cc1248c811912091c632821500ea0e041b4855904a2309a0d9c1c5254206ca124c24718ca09245649743187e0bb41b48c2685db0924564857d042a0942124c24702ce06ca123c011184e091c124857d03e109260088c27048e09240e2857703e109266408b830022309c1248c7b023e091c2ac8075254909261238011184e15ec0f842478492091c91a8c8505ce4a840e292b3187e00446138311170632041768c7b0d1616bc63c42ed8bee0444208860f06b1091e00881f1184d08560e3824700160852123c00b18f64b140e282470cd23214176957105ce309c1048c3f06220dac56482f1066a04540b282d285e317dc3c995f909ce168c63f424785da089c613870f02121c0c1234215987e0bb46138b83041207c408f8311066a1e6c94392a1190a071426f821505cd0bb664482e70d160bb463c85af18f50bb60088c6517060b9c3458c790b5616946408c7f0f3e027462a42e785da0b9c6c142ed8042320a173c00b1bfa071c1b58369166a3a1c64182e5a50e078a16dc0e90c8d02de18d80b729161ecc118c6a705cd041608282eb1b860b940e98c3080fb538403e41f5831a5f34a5641059b7e563c08292871b8104160828dbf0cb23602082d59100160bb408282dd05ca0bcc3698dbf0d1636442418494820b0bb416d81411ade37146aa839d1b020b9437982c9077230c411782f30d22572443788710f521ef441c8dbf0d164854acd847f07e2364413d8dab0462470408295f12b5207d216dc2db05db19bc16e42db85b62bcc10e8c3085d71a146df42e599ba1a346df42dd80163124b2a8c3083bf077c32042d9874259ea16ac11f02810b261758d6305920b7417282d90e2a0b5491b42e580160b9216ec2eb1ac6002c16e42eb8042317216ac66f05a90b9662e80211ac619bc172871505b20b22172c0211ac60b766ec83691ca50b6e0b3819a85b34a8416c870b18ba579416a42d99cd615ec0a080111ac6396caa292851bb239cc16d87f305b10b6e735814109be57e42fb8e7085b3566c73842c985922c5a16ace750d0a39c2169c92d0af618bc37285168593002c1b58dd8819f033c57a429b853616eca4e40cf8d0a033c575426f84de06e42028ab0858b5464a9a82ab87da071207fc5f101fe1b3a14fc73f190909e66108c07041a312a129c6f509be5a020cdc1750fc2002c0cd8b2306d64a143878b6f15a62dac3738b3304a60e5c1d08b17071a0e3cafa92132e062db432d820284a705d40cd836b0fc2002c591870f0e022d549428b6b0e2a2ccc202855915a62dbc0588b6d2b2a21c4401832b0d0e2d7c2d28b3e81631c3c37192850fc2002c17e82790da620f407780b109a5066e0cd87e102ea2bcc1b68d6f250a002c618825304f21c3c3808dab029237046c081630056101489586591b7d094e3f0819b1b8a05d457992851b82370c349870f0e0236ac0a4800b038e101432d81632256539c89f4233af1e1db20cdc7e100422b4c01081750fc20db40088c6e82eb1f84005817503362c8c6aa80211891066e3f0800b02ea066c08497b883371f84005802302eb08cc0ba819b04a50a5e3468c0684a70aac01082528363313c0108d5a833708cc0ba87e10d160b142d7964682eb004411982d303361c3c380800b0d0a06c408481751c5506c634687e100160a7c20480b10d4105d6342800b021205d46ad85af0592387a0cdc7150ab21c3c38092850016390471380111aae0b246258e1b1bfa10142e085b11772046432f82051042208c1cb87650f2a200ca4081b1033633cc14b833485a7002c72287e12c8e0b4634585af1c250b363468cf6859315a42e092ab2af10b160058de306de35340108c40858735440108c448557002c6ab836f1bd508ce0058b0d04661a14588423380162c343f28b0116261f8458582ab160e1704b6b870f0dfe2c3c1698232857b449c0b5925d20090ae63428e26856f391c3428e40853f))))) (q (q (q (ReplayFast.packedGroup 6 0x1d1c343845709423c641238e6080bf005438886e7022a0ce491a88111b5e017c79585b10b5e2f9c786811916b20b4c3438f5e80bf1c4437381150672204491a80151b5e047c08e8be7039e2d6200ac7151022005402f82690cde326c38a82690cde017c04887110dce045419c881105a6084a134c81100be005404887110dce045419c87150dca48d495982350b6216bc28b86712ece07ac134826b01c6573407a4269822a1c941b58240846b3cb403dc6851e51017e00a811500be5dec03d81c70e221b9c19c86e5246a204420280df0b52168c28b81050ba2123cb56856123e9037e6d286851b4101ee02f977b002a024418880df00f616bc0a081c70287050c79f85f7081e169479a414381aa3cf42d285f7081e3cca03dc0df00be5dec00a8143022a017cbbd92b3102248d438886e50122005438a80df00f6073c28b96ad2ece1c94921826504d608d420281c6846b0ccc8aa834921e501ee26881430b46145c2e896ad038e10141b5807b2cd247c20a1c141038e048406a8f3f0d163c22090cf070d163cf206fc5ab01220dac02f977b03ba0dea02fc01501221c4437381150672017c0d380df04d230ac18881dd00ea03b60a08ca10bee1a2c2078c8b0b4a327206fc7110dce045419c85af01da092c06f8c9881db1c4437285170b5e16a440892b302420b4cbb390e901da02da090c16d0626035403a405f80be005404887110dce045419c8b870b5e2dfc5c2836b01bf1a1c05b82d302d9017e00a80910e221b9c08a83390b62073c615836b1599005602f811d023e005438a80df0cde2b6c0e78b9481bf017c08e811f002a1c4437381150672037c0e7845e81bf13e4601868501bd017e00a87110dce045419c8c392ef637443428dca802b017c00a812103ae1c44373811506722dfc08d82348243005402f81d70e221b9c08a83392ef604845d68685175100560a184df00be075c27c80910e221b9c08a83390e2a1954378923510220c4408f811d046a5dec0ee8ab7002a09bc2fb8b9a846b077405b414380be075c4088235023e2e24408977b028508d602f81d70e221b9c08a833910222e8c090c11b03ba033a02fc7110dce045419c881100be048461688112ef607ae6d8815f8d0a36b2090c05f1022047c08e81212ef609040e7814397ca1a145f44121823a047c02f88111712073c05b405f80be048408f811d0286057c03a805f0242047c08e81430782065c0e783b082bf5dec0e780a517ea11b45fd414389f207c405b977b16da10f4267412189be024438886e7022a0ce4082855b0b820484067964d24ed04862e0855b09be024438881150de248d438a92b30192045eb2685288193050c0c49671072e0d3454082652ae60f2202fc7110dce045419c805f02be041202fc0910e221bc408f81170242047402f81cf03661a1406a8b6880bf0c441e08bf70d26137c2ad85c12c86035414681eb2d3e21bc25c805f10ae232c154409181924acc11a83250122047c5de87110dce045419c86850645024604880c92566185a11ac29b0122032416888112566075c11a8e151c3e0c9c0a0423583ae03240e7829b064a0b4440892b3023a2c1c11a8b0a8537024419292352566387408f811d1776073c5874091819248d495985af0122383c3438e4681231c4437281152566168c2d785a90a2e16c419280c905a21b8c91a881105360bb47158bbd134a384471a8457012203440638ddf0e921a3c67a42ed8d0e0bb47034325a5661c443738115067203246ad92b30e221b9c19c97b281931c44373811506721c54959866f18421c5433781150e221b9440892b3019216bc28b976705a643a40b0800d08dd0b4e38a87110dca16bc28b97670cde204495982d3260e1c92064d2b3064a0ca42d980c917690ca6959848b064b1c54337881125660c941948e070d16389a194c7150cde0b4495983290d6a0b9a194c11f082a2ee470681d7029e38e2192c11f0b662e02168c7110dce045419c92b31aba39141688e21023e1a2c5df85b31c2508d608e92b302be073c588415f8d26057a064c7110dce045419c923510224acc11a80c9019e353c6a88d5d1ab2077408285c10ab6177c41188030c9e352a064d2b30e221b9c08a8339046a1b8c08f8b0503b2386c06486852ef6387a064ce1b0d1a33ac4c58685064a387c02780c9077d0c9e06a8df4864b1a143468e1f29da33aa191cd57023e2ee218cc6570cb20292189c68719210c3e72384051c550c363428dea8603002c62442d7981e0b5c63342fd88ea00fa17ac66f2bb50a6e705868b1c71072634380038d0a0bf414d86ff048e000c2fe851905ce12ec2b0823b0d22516420c82f50016072214dc2ed0b820c04410886f0cbe0c1c18686851ed60b9c79d84bb0ac20a6a186c6851c82128c5b8430185da20343428a831ed50bf62d2824685db1a1406a82e684f70da40058e30848f1ac40e384bb0ac20abc1d086850016383206ac56101a908f62d793b084730da40ba422d87da07c2114c171019d08562ec819b0cde02da07fc5ef01fd081633782f3071507c60d980a5040a2c6c00880cf03e202c633780b0840b0bf40b8c0210139056e27385c7045a08f205bc0b7013a0c0456d8ad50fce169456885b31556027456a88830b562b4c0058ac304222b14027818c813b02dc2d9809c816f056c56a409d8022) (ReplayFast.packedGroup 6 0x17dc1f4832d0caa089c13c86111056485c06e83c9188a314403a839703824cdc2f88c4881bb4acc408871500b619bc38292352d5a0cb411382790d9207042b8405b865a1c5440892b306d6016c3378705016e073c115405b8622017c2fb83e9002a1c5432a805b0f2e184202dc02702da02941b5831100be17dc4088209041a01446978d4715ce077469d85c10ac2016c9ea405180a21214ae6405185de48d495983f727e609c407585b100a20a9a02dc0f51a5e16942738d348057304c0278c58804f1a14408802b004e016c07b85ab04e9016e2d197d4804f009c08080dd10220dac5ab402780be009cadf88711072200c08086930d621c5432a87110de2071c02d840503722a32080c685102248d401596ad01ba017c00a92b305ce2c347138565080a43640b182bc81bb0374013805f10224acc0ee868505ce389c06a8e3881bb017c01580150e2a48d440896ad046a511c34282e70d0e077492e80dd07ee12042d285d101ee431c35f90e081bb16bc08084051e1502861b580b6804f028401380dd2cfa204491a86b1014200acb56802701ba071c02f84bb02ee0dac5ae4177880a15848f7848109a1040628a870502f609940bb40dd820220440d980dd0ac25eea06ec02701b90406080823580560cb40e78811256608ae09b8725031b1454bed4137847a5d9a080c0a10056005438a870524ba05ec13290bd06924292013c10103ae204491a802b2d5a02841968015256607740c6805527fa04dc0168027224e07661a38349238e09848c4418da1b2009e1b580268203077440885a91db90286959871880574acc01587190d62071c05092b30056017c06a86851c721a1c2d58e0c814300ac40892b3057100ae358805f002a1c4437288110056028434981c7020212ec06a80c9046a159c057868502333d242d28b46814300ac188805f246a204495997bb0d62071c25d8561080a02848f7841d01fe00bc8c78165069244ba050c4050ac21764b3684d123aa58f42d791f5028616e41f880a0820348d440892b3031a0462066c24d199500ae358832d00be005438886f10dca20440e3836b019a040401580c902820f2c202822b0aba4a32015c32d25661c5491a805f06d6033400a881103ae16a40ee802a83730d2436d852e80570dac35881c7065a04ec05b8163005609940bb8405048105de85d83492141040606680150e221b9491a8811019203740eb81dd027600ac76e802721b103763428f7a819b1ac40e3805f002a1c4437192350e2a2044959818d02321a5434980cd080219ea066c1c70232033406e81b90c3e059408090cd07e6436206ec3c1242619c406e826902ee3e9206ec26304be076484b8433085203748d1877f22c1076612f8263212e03740ec843f23421dfc8ae41d9a34a1dfc8b340cd838e0f040ec81b9242609a412c824f234a449c1a380cd04ae097c131824722cd09a6202802703ba3d5a12cd213038e3ecc7f08fa5068e033412b826104be098c00e802d1f923f94881828f03ba0a8469e424fa42610fc21991a122320d1c066825704be098c8ae82478f06425a0ecc3490c3e449c7d9843f223106e640c83ad087e10cc8bf418d838e48d438a881102620f9c02184a524d5046608c818d23f2479c214901a831b06348ed84331ffd0636212843f2015046620e966d01fe00bc22481650692448c89c8437226903fe20e841f00620962064d25d0a2d017e91a81192ef6017c7c286851f11017e40892350e221bc402f81192ef603fc064818d0d0a34fc7ac82e729020e5c0a2418d9ebe351405285c10ac21b04a4041458ac211ca064c0c91eed03fe34680fe823348d408c868d198d046602f87110de248d44088cc1199a306c6578cc7031a027e2e094ed00ea0e5c04f404f809e1284a4793ed291903fe3448f8281931a147be405f80be48d42d580c901fe345c3468f1c81ff1a2c3478d3e8193032434580911f050326791809185ee03fa02fd2350d0e1a142d58f1c802b005438886e7022a0ce491a809100be37343428dc680bf005438886e7022a0ce491a8119012225bc3718dc700be06e43468ce129da0bdc11881d9049d017e91a80910e221b9c08a8339002a361408c8da31b9e017c0eb85b3020a053c6ca40918232005491a82470122073c0a240918122046400a923501923c1413486871e8109a608c80c9246a005438a866f194503261348091048e046402f8015246a047c0e78bcf0192053c5e9426983ba091a048c119002a48d42d980910b560322048d235002a04642d981450bb202420a2cc01023e3d0a064c2d517e5024608a824700be024438886f10dc648d438a881125661704134855b028a1a442d2867d0192174490996f32f1509a638a9235002a04642d982691e821a1479d42698cde328c08f8b90848f046400a87110dce045419c9235037216cc08c8015246a091c782811d1685091e08c80150e221b9c08a8339246a06e40eb805f01220dac5a68b7916d6053c59b4119802a1c4408a86e5246a1c5440892b30b5e145c08c866f05a61c14bb38161001a2b5a08cc5af0b62005491a811917a61a1c5ff4119802a48d42d781191f121a1c7924119822a1c443728517002a48d42d485a30b5e024437181191e463df47b882111cfa115c250868f1a89046638886e5022a145c2d185af0b52017c00a86e3246a)) (q (ReplayFast.packedGroup 6 0x101429688031046197a04fc00106d601bcaba80991b9a00cc0288dc90bee1bec00a8559258a071c6d2868b07e2365c2d28da51b761d0412d84e10fe60d04394409980020dac00a855900de55d402886851b8e372c0e380d30b7636dc2d2860480df01bc000836b18661a2c2d98c2880df00041b58b7f186600041b582c100020dac02885af0b4a30ac61781f918710146000836b02ce01bc0288c35250e04bc3428c3280a300041b581052a4a01bc6168051002a15e461584df00ea156437e8149080a14ac40087bd113a075c5bf406f82ce066c000836b06da19bc03780919aea1a146b8406f80de00041b580798b560412037c00106d6041400a857902ce066c037866f038e1954a9280791b9236b46d084211b2501e6000836b02ce066c33783a680df059c0cd800106d619b46e3866f09e10006000816702ea002c037866f0cda0ada037c1670002002c626928700e204ba02dc5f704a500060b3806f06de016c04f95250122002c04c807900021564050824b188a089462140a182ce0dbc04f952502ea002c33780a11c863914713815b0b4238c2050c16702ea195400585f70d0a392c7158e1f0de6227426f815880f305d40058078813f05d40058579002a01e202dc06f06de059c0ba800b00b601e616c866f00f1016e0b381750016026405092c5013e31241258c450de60354097805b1895027e2d7809e8143059c0ba806f00021564048800b014219bc04f80b50f76391205ad7b90de602d4349868502ae169471840b59c3e07e42d28e34814302440058c490496310c0fc8c470b4a18da04cc16702ea07a433781c68123024403a806f013202440058051170216cc620816700023124b1684b500a2002c125806f02ce00042ac92c51886047405785a7188d02460b38175001619bc04f85b30121027e0b381750cde002c289409982ce05d404c866f001616b40484099801616b45c04097859a3912048cbb90d0a2ef203cc30d1bdd01be0058c2102ce05d4337805faf6606c2028c00b02ce5b02027d47f117d00ae37c86fd1899009e42696ad051500564088715004e00ac3378011185a1c5401580110cde009c02f80150e221b8c373923510224acc6108075186601bc06781cf2f6e0044904804e8057004401392b3005601e46ab402b90220144013815f0055014604881c70056017c0138051019e03540ee82ea8123009c6e580798d0a00aa028c02b0d0a059c013805f002a48d440892b31b5a0144173406f82ce01460a484050aca081c89393fd21b100ae013802b00223722015c0110056009c00a8dd100a204143ab85af14b23692028c0270aa500ce0088dd08057009c40880111b61009e408802b004e1c4400a805f0066014403780a51e5a3d6c1f885f706221bc40e280739e9a1a2c2d28f0e80df009c01580a500a20c44019800100be01bc0ee814102860482037c05f004e00ac05280510622000403781dd1f0e065c7bc406f8bee0682028c0330056014401387110dc648d440892b31c56387c0528e43061e15741f8807923a900ce0158051004e1c443729235102202942d485a30ba201bc2d780c909a202642008033202e480c8f18281240100ce019843f086e404a019d1df088a3fea000c02b00a2009c19687110dca48d440880a5000216a428b85af0b4616c406484d100de174405a841d01310006013802b014a2044959800100e60dac0194001804e00ac0528051065a0054959800103ae04ec86980c3087a0dac7214001804e00ac38a8091014a01441968015246a204495980970002028424e809f0187434c21e83f12ce50006052964f297248e41ed804304da09949e2886d218a1d6400090d321be42d415682fc81430054872809f8b4e04ea04bc0a5065a01bc2e891e321ca10f4ae8836b083a0c3c8fa40918056009c0b640739c562c442af8e1e805701cc01587150cde1c443788811256602dc1b5805b00561c5433780b71022005403a809706d60cb495981d70b52024409d822704f242d204bc56b0aca15b464d85a9195501ce01587150cde4acc0508c4a80571c5401582e70e22077433781cf065a017c37186e7246a204495988b9009e312c6658cad183232fc188868f192616bc0cb80ec80571c440ee8715039e017c00a86f10dc61b9c91a8811256622e4196866f009e016c0158218809f53b40278231077d00ae3378075062201cc196868d013e304c5c4802b05ee0e8404b409f8cde01d403985f7013e1a2c2078c0f0b4a3052039c5f719663314345840f1932169465e405b8cde03dc14b405180b6014440892b30e2a19bc38281370e4a073c196818c80a31c5402d805105ce204491a96ad256619bc196805f0e221b8c3738073012253b49048135009e1ada039c32d00e6084c7134073865a1014039836b15a901ce1138279161a15948b3405b80a2009c9598e4300a2009c02f8711246a2044b5682e71eb610141b58b7300b607747bc849d23ea593c92692390b4a01cc8f7405b90223d6c2b081dd1ef1014601392b300b603740618811004e016c95980dd00be17dc1f480150e2a195438886f10dc648d40808051014a08241878611105620cc41a879b035609fc348948f1bbd0406013816d01bb016c38886f10e2a204495980dd012203de3378c4518a2027c62440dd902248d438a96ad256619bc382805b00be) (q (ReplayFast.packedGroup 6 0xd42d3809100ba027c05085770b66029c05c89410d1e284205cc089011a02e4061868f1272582c49840c386d2261a053c089011a29940a089f52c16284a050c8850b661a3c44b409f800200d6005803506360ce401a831b2e1d024602e8085925e1a344eb4035801600d4044808d010e0ee4042809f138225ec1ce8090813f00d404283b901120234043809f13520e64048409f806a02141dc8089011a021c1cd8091a28a06dc8404085811202344d589e513a625fc99887ad102616242d389ce806b022404285b7013e002c01a89ab12fe4cc499f8306806b002c04f80850b6e0224046808b006a008447d94ad07061eb436b86f7102616342d3898e806b002c04f80850b6e02240458091129e00d44a6409180ba02142db809f00160244044808b06d225ec47c83830de2579434489a28123022404580911255027e04294dd001627044f28089010e0ee44d48399037a4152042c1b5013e19dc04f805d0112021c33c80a720ba45440508085229a035407391430d76030a053c09f00ba486c06d80a6810b127c04240db8112021c3e69287037a11dc200905120be187c82b40a78112021c05381bd20b5035636797010d9619bc9a440a180ba0282053c09f0cf2017405080a701861b3cb8086cb0cde49f2061c5a701a9029e25c8689126a252c06d85bb128102864a2868d14f5027e0de82c6810b11f407484d280bb029c080808500ba169c053809f0142021c04592c720d616cc0458087058e069482090770aaa030c22a852501d90286053805d020e021c053808b20f2021483b82c700ba169c83580a10b66030a04fc08500ba169c05380870cee048438087030dfe0ee423b97552426047404f81a50219048602e85a70cee526c08e94cd0b3a0d9208ec08500ba029c044808720ba417c82a871713ca27041cc811b801626a2086c10d01da021c05090930a4a413a086c087210641fc8228525149e29842dd8a4881431c5c0768a890b7229d2042c5a700ba029c04284a90ba5021692684ed299a166437785d3010e02340459071096212b42fe80a108ed01762d9811b050e169c05382c700160214094803d00ba125438196a4810b021408684952c26522c33984ab0ea20b8c3e5411b814e04060da84ec81ef0da444640ed939a29841cd89b28143422c0509066816b1a2c50840a7836e029c044808d0b62169c07680f7016a284c4e38a110b1216ec40988752b0e261c19094a0816b1a2c53d89d729420c8405a40ed814e03b407bca250d162a6a076c5a70b62029c06e80c90fe603b4508868b14d103b6044808d0b1216ec40a88130f5e21d407689ab139255fc18384e112a20e244bf40ed811202342c488150f5e022ca5689af136259144d640dd8112023404589d314ca0b240a095c729590356044808d0116278455489bd14de102ca5640c98112022c98f80c9139e29d4a5689b481934c7c93f8089011a022c2c4858b070a2702061c1a50aaa1c042ce8556816b02244cc8a372d1229a2050c00b2425027e834909b0c3e424204cc001019d024649380358dee0e0a002c00503ae001400a80110afa156401a8091019e22fc08d85a12546258a048c0150aea15f42ac85ab0122168404c887b2bae229204cc089010e047495182c511b61ff43b594948123022404388cd112e28341399494806b001400a857d0af20044000889a800b024404c8011002a15640448005006a027c000889b0ae622840f884e70b724d1c4078803256e11dcaba8880813f00542ac92a3013e033c08d88bf014216cc4ab40a1802a1564046808925020fb44aa409f811a0224a3d880f0fee00542ac928125461c8c08f887b0b66028201ac00500022292002c09f12c600542bd8a2d13e24a845248087011629d42e8814f0b820b8450887ad10ea55fc16f9337136a1a441cb80350b660f240c1898f11b605f44f9811f000a430204fc0150af64a840b385590112023404380b5102a1dac05c80c314524a04a4a809f0b66235a061d2a1002a15ec05a880d1042156406194b71489030e2dc84e7254200542bd80b5102a1dac40788030fee15640448087292a030c23b92b7039e232a061d287038e58143e288e10b66286205cc0b5101e1fdc4b0895512b6139cb028968816b0224046947b242228a204cc09114ca02d452784e701120234008858b020a20543d7957f01320b2205ac0150ab200442b992a1016a041204cca89002a156401a8011132a041404c8a4f0ae64a8405ac141115204749514099802a1564044808d0b8e52ccb11880f11521fdc2bd89f50282566c53d40918112021c00a80110122026408288a9254215ec52789f50282169c2d288dd1426525494587c48133024400880990b4e169405a887b11d6233495088d7029e232a05ac5a70b46234204cc5a30b4a026405a8a090d1628da05ac0150ab20224043811f292a1d9c3fb850714da027e04f92a1014308b444b409f8556283204cc97912b6255c06792a112c2053c4aa409180220002037c00b118501464e785a113a500ce18d80b8800300cc037800102ce02c2000c06f00020dac019866f04ce579438086f1250e01441b68d731ada35dc0a485c11ace10142968805100e20ec43a8d710e3a19642fb818a806700041b5836d0122071c028800106d601bcaba80991b9a00cc04f8db10b82052437d80150ab2) (ReplayFast.packedGroup 6 0xfc402d803481a705dc000801501a615cc05b831506f1034e0c680d3009d06360bb8b531b51034e0c685c100ea00542ac819b016e55d45b180d316ca074c5b0868d15c5066e0bb8000831b05dc0008b5e82ef05dc0108c9d013a00440058075009e00840c58c6d188e4a84654868b025a323c2d58cb48317008465b41778a8e0276008800b004231b4623836d013900fe156803e82b710dc03a4159886601d20a4c43f00e9050e2228074827f0c8c70d413b887601d2097c42f00e9043e223807481d310d403a40ab87e201d2052c3472ca1024e1ea885280eb002c05280931bfe02ac744809306d201d40108d8481570b9c04981c700ea074c39a4093812604ec746800b1c0601d41b487748127071c03a813f05ce04bc01081d305ea0bcc11795ed043e1a4435286a701d2024c08794e910de02ac2d9820502862e840828d4b1abe08442d28d7e82870da46fd8dd3176608042d28df881571a2cb2e4093850e125417d8093015503a6097822f0d4e1a9409f821f2bda0bcc17a81d3041227140a18287092a0bec055c48301d202ac16d82a30c79050e09781d32bda37840108d67045e1a441738e4d021e53a4345886f1d021e542d9836b04fe2f0c0f8811f028504fe173812f027e01d40e981590b3504fe03a814905ce04bcaf6868b027e056617982f509060a9a0a4c07502920b9c09780212bda1ce40828d4b1abe1a2c6bc85b30b4a2e841088d7e82930b9c0978075004208142fc412f80ea0b9c0ac8149025e13a4af684be82b300842c3414985fe01d400881c7000207c430995ed03c5050e10e8e82814b06cc94380a4827f0da46f9413b836602940058075002255d400081e303e104e60768104825f1a34173412980022bb2093cb4b06d6386a090cbb1023e352206bc6b10b72035c0e3411d800202da08dc561055d0436657811b1d5600840868dae8237046c696868d1eb1046e65781d31ebe1a147ac410d80160da4714410b9d3e1e9c74f810b02824a1c75085f70016379463480212ef657946b585590e020c447528e990b823a0c9ea868b09821694747410b8216000463482211639042e0108c68800b00140ce4107800a4e72080c4b10ba903deba6979481db071cb1c879081cf1a1475d40dda542068a06dc0db0f42086c32140db844653ba06ad1cd068a463a064c37503a9030eb8792552532014c18d800b002204e205cc561024d02d62bd8014814f002c00a92871c66013c7188df90022000458492a10afa15ec7118e2f08da385a050c00b05d1027e3428eb281233acc2368ea6811b56c420f408b8d16323a044c00b2cc902160058cee80df15e400a405d80165982028c36b1679013e7788035997a3dbc01a86851ee900d602780211b7a00d410e95ed0cde57c49438f351c6e3d3c7b983f10622172a027c02100022d9a01accbd004236f42ac80151d72002cb204005800a0144042803500a2013c492802111dd013e028803500160da449340358d120224037805d004200d4045810512e6013c337977b0eca4a842ac89792bd22582045c00b0d1a0da44cc408980ba00843448089019e22d4af680f680df017403780890d120da404589a304422232045d5ed2e8622d2044c05d010f0084000406f80ba008404c80210afa5dec344897280bb1a3448a405180a200d4044808d010e017453a88eb00de291427081ac80df017401a88eb00a229d4044808d010e4b1453084e7035901760378051000a0224046805d0116274c53280910282027c3b1927f2966293c380800b132a0db449688a8813f51fc02e409194ca0014044808d010e13e4a3d80dd102a1daca4a81af0f860412045c051011629a402885ab0169022e02e8089011a021c0458091013e1a2c2d48a3728f6138440a81f50ed626dca4a81af0f8625a204fc005013d024600280910b56271a048c089010e022c05088150ed61ebc0d794ad022a022404385ab012226bca4a929912ad0286044808d28f602462d585a914110176048881300160172048c051006a236c044808d28f652cc46892c511ad017601a88c300de237400288c700a21eb443a805d2b920a1c34885ab027d01be0288035000a024446388eb11b602840374091800a024405389e5018625e2053c0510122022404680a728fe1d8c93f858912c60da4005898e814f01440028089011a021c4a889cf0b1220543b59495139216bc0534091800a014401a947f0ec61e7c0644051812201444bc8021124501460028089010e035405c805106d6036c44885a31392525408f87670fee29b495089cc81b70da405c405181721604002836900a10356048803511d5030e1b4811a8173046c048c091000a1694053c9c7013f1a2c4eb40918112022c048947f0ec6485c98f94ad013e1694053868b152a26dc08584770de602e43758321291e1a44ae4868b133102e614380b8814f26bc5108287021611dc37980a70dd602e6a50948d0b2e0e5ca8d867e814f523c00986910b265724b068986813f1a1c34285a51431024601a85a511c21a2c466405d806a0014044808b118a52b44634035800a16b400580350b4e0244053809f1022002c01a809100ba02e406189270d1e16cc4c340c381420da44bc40a1873a028205cc089011a2a244ca9679149d027e2d8809e814f263c1b4896281430224046858924c65caa04fc5590016)))) (q (q (ReplayFast.packedGroup 6 0x7c02a8053009a010c15384d10d921c340a942018dea06ac36141ff85de0a1410b82a083fb069412d41a188a616140d041f9814a4cda0fac5bb00a107c693989e3010907a60d68526810b06b404281cc83c719b405a40a19866312c1b48c7081230244050866f0fc102860488021014200520d4d0450352439a048c09103bb15f400a40b5816a02420ebc3691b9d0756042816c83a717040d585de80eb113403a41cd889601d20e3c45100e907162118074838310b403a41b9897a01d20dbc42b00e906d621480748367110403a41af884a01d20d6c40500e906ae2b08074834b159c03a41a38b02175a001c59f000506862308002832b13d400141918b4e000a0a8c5a10005046e27780028053008401440ad83fa02b2077c5ef0029013e000804e81b7002c15a408b8016022a044c369011101de0108076815b090c0ff408b80020642041c00b1c7d01f625d8074807f5d8c0c38015007e16a42d892b8807f4b2c005807d250e163c04186c927925d8c913801d030e09549e980ad00ea1ac406d8405007e15842ae8c110282132c0e1808a807f459c8ea91892366423c0e6803e81b7331c60d8ca307e2157484440ad80fa5d8c9508c130d1a32b2041c07d001603bc25980db01061c3c38a86e70ab25d8c0c2857d00ea503c19d82f905ba046c1cb80c1021208ec34880ac82130174659839d188902b636680ad0719020eaf8808281b700540c3976280fb0544084815101b657c403e40db81b60684bb181850bda4a6416e92cb001605440d0976301024a1c2c78bd701de503c06d93d3054e1b1c25985ed030a4a640d185a5290a134c01e81a50af601d417c81c30b82065414f8659195906968c589f31899068e2bd80032fae0be416e96c50346462c08641a380ea16e48c582f9198e0a7465141a182a21c5206dc151001603bc25980752ec601fcaf88019003e1c542be80db0341054636493c927a60a9a05dc07502a21cac05d8fb906a5046e08d82dc83430be416e80c10237046c0df805c833b09dc03a4027804e01d20cdc57b0239065eaf2811c8117022c8d7418d8b76173a0c5c39d055d05de32c807482d316943cf415382d201d20a7c105048a36320a2c5a3000504b66e58021199503d66d08021194103861f6807481a7157403a400f801e0382061c4b500e902e69078074814315f42bc81d70141029e008831b01864a62050c0b30d0a221a04fc66f01e9027658683691649022e8ae82952109010e0218074810f16ac1fb405d80ba3ab43428ea880bb017458f8c6b043a042c7549287021a17dcbbd85592bca1bc40058de7004235b4188807507e25484260868b0b4a3a4202ec249000101462d28002809f08e4067400380a201740018075009e02740e88eb1096a16cc749404f80a20174759808b1d6e01740288c6d009e014403a805d0cde021c11095f1043a3ac4753829d0215021e02e8051010e2c8204ec09d00ba0144050408b80a2017404f405180a202e404586871ed9022e05c808b014e002c0968cb68173022c0538051001601d405c812d196a12d4069412da50e00540f18314817302e403a805108d6029c26883ef002200041fb860b002a4a84beb861523bd034e027801100ea047464e92a1053a32a205cc0a700a201d425a84b71ed1014602880a783ae000a028c0510b66000a048c0110239014604892a100a10246001808b11da0052045c5b100050146008800b1c1201446c7405d8116062c045805d1b6d022e00185b30116000c2d9805d00421a2c6c7408986da08a202ec36904f601740058c470122088404440918016024470b827b009e017471792a100ea02e471140918016311c13d805d043a0226342808880bb0cb4000805c810b196c03a405b8cba01d201ac4b700e9000e02d868d010a1a2c3428003006a029c0488e931d6e081463640a782ee00d46dd8d8f040a30ba048c00b06d2022462382051c110216001817719b60214680405b8016000c0bb8db72b4e3aca01ac177000201d401a817700b6033c0488d9d043a30ba048c17700b6033c0058d53009e0414048812d254236a202dc00b00b605dc05380011611029e1b4809080b7024413d800b009e024401a800300b60da49508c4700ea388c10e80b90611024600180350122066c590821d18d90246001810b014e000c01a92871d6a013c75892a1012201d2053c00302ee02860008b2080b70da40058e2e806b05dc02d80351b75016e050800300b60da4759405b80b60da4050405b80061a1475b40038016016c00a80030afa066c10a8b6480b70054001857d00b60b2c1b5837280b705dc01ac6851b6d000e03a817701a602d4950805b000636746d480351b7612ec6db829d009d00d66ce92871b6e36e41f884cf0069000e001807501a6016c053815325423d247b692871ed6065c027400380ea034c02d80a702a64a8400a85590976013c7a48bed029e051411d80030d120e5c3488e6f2c2634ca0a9c0b51e61029e06980b5014e054c3468d1f03a63272053c04f01a6016c03a868507e24a84053818d17c22e2c0cb957517dd063602786f7062200542ac818d09ee18943049520814f029c71a418d8d1a00542ac89d10fe6047c02783110dee13dc304872904a65aa40e98d2880b7034c05a92a100ea05dc0828beb1c5e05047a38311023e32d4aba8f671eca) (q (ReplayFast.packedGroup 6 0x5c06d809503060cf4ba6956f259e031406882cf0cce4a1c26c816d006600a409a91ab23861aec8de40339fe23f8c35d8fec805306cc0da813b239e18e48e240178042014c05b8005002201042ac804d018a079c095825d2d990016020802100a602dc2a38027002e001402b8054800b005c01080270022014c05b8547008200dc87b80292532427400280331936316401c9111031a064402895b1191a0a24061910e8073009c84e80210ab213f40c48705221500ce01080270022014c05b8547006e43dc00b8029253242741008005816e31dc6288c631966329c1a5855b09be44440c38faf0072045c2e185bf000a0f140a587c10566209453f81068053005c01b80270042014c05b85470022010409581832b6200a42ea91130066055465940338a8e00842e081111935005e01b802721ee008402980b70a8e00440208cab189205041a180170306034c01440178042010465580b70a8e050426f8cc52d0e009c87b92990672427419e86e70dd60c7c01985b70202175446f88bb002e186c66040338042444c019819100a22e340cf80e5035100de0208021004e01a401f8069006e008402980b70a8e00440138041108a0d240c38fd1030656c4009833d067253f4376831f13e6067c01980032c06493c8b981b50b8901a601b80210082014c05b854700ae0044ad885d513e6147464d81a51955015e6228c490ab6310a01bc02100a602dc09596cd006e156439e4037808200840138037007f015462440378082009c0108053016e04ac01f80f9034e0cb44228349030e3f440de80370246418a01fc547007e42e202acc4513fe3142029c167004217fc01380410022059c0b7806503ca04cc2bf404d804203da023c011008d006600c96c716dd00662e380188083009c02040498092012c7f58149238d012e0d781b51fdd01268df8fe902b246ea020d525012a0044020969b0dfe15f400580130772151c01085ab07ee070c8df8fe902b2050c8dd966d237901060058041008f004c1dc404180160104a92802102e2011c19c818f0095011e0b8952500424ff40238579012a16ac043804880975384032404983863fa40b5910a808f00849b0816e808317bc1284033804200cc04d8caa806700842dc85c71989009e00980110016008406040138022002c010831b00d200cc94c8013260a049406c4013a53201a4009831b0022002c0138ee501e6079c547806a804f010494c803300260c6c008800b0e2a012c2d580268083004ca9e4033802600ccaf8801300665cdc02640338082004c0059299009201340238027030a1c52013c04d0a8e4a6408a802700260044005803300a6015402b803f225604bc8994057a32604bc8c64055a53204540098011001600cc7ee803f1f75014e026854725320454008800b0066014c02a81c11fae00fc7da4055a53204540138011001600cc7ea803f1f65014e0268547253204540138011001600cc074810f230e449401fc349007d013603483c68093004c3f040418026188418d80110016010432682fa804f004ca9e831b066e4a6402981150026004400580331f8a008402686ff083e1074a73966d018e00f4017940f00923b94a0c80270da201dc0a385112f12080c01f404d87be05ccb1487550c95012e0bc83d6803f19a4408841e80270084025801f0026151c94e81690385012e0058047a6764a62009d29906360044005801f024a004cbc48ee48027004c94c801f0a8e002c008804700520c6c19b8053022a00cc010804b244e48cc06396b30e22004400580210e021bfc01f85d5083e27cc2b7851b036e04248de404ba5323f1400f831b066e002c0088047253a199c17d81f70c92004c0928ee52b62079cbb880f3032a010c1ef86350e02107a009c01f0a8e0c6c19b802129be015cb0186e30025011e413801f8022002c0539637003d00fe0058021065a31441618c4914b2310a007c00f0e2900662dd8b54801f011c2d792c50946151c01f804b0cde1c44372800f00320fec28a97670f961ec4392404ba46e00fc38886e50032145425185b10b5e4b14bb3872501c6511c012403f828a16a49628015009601340f6803f18de0054962805d028a16a42d785b903560154386814d1d8606b48fa4055802a134402a9202807f4b140a285a903da151c00a84a30b5e027c01f84d1060a02340618113240646dc0d580bc822716ec3a2403f813e4b140a285a903da151c00a84a30b5e1c340a68227022600fc13c8369186500fe8b4916f02b206dc7e7803f22d9044e2dd8204813f16a42a3801505b902361be8015060a0b5c03e8689236a06ac6884055818601f474b404d894605142d485af258a005434683e11a360f7434586a11a2216ec0d58380809716bc04f4047802a16c400fc5a903c9006696285a90b6216bc00f80470e2a491400c80e304d60c72023d77b09a1007e2d485af0a2e16c4007801f0326005438a804b054e011c11f404b8d92044a00fc5a90a2e16c400f40478a8e079200fc7110dfe4b149b08019802a0234021400f8b5216bc00f92c5002a003c28b804700a6013402a82a7054a487420c841d057e054c063870d0cda0c2a007c04b0a2a006400d85af003e003c38842058b720c0a0b0d1f124060564809400fa58a00543738703001e1c940b0800d019e0b64bbd837a82a71c4c37f802680ab) (ReplayFast.packedGroup 6 0x170402d85e10bba0e5c40f9613242e0184345834e80c300446b4814f1ac1016e0618c2880af1d8432940078b52001a01acd95006a3732003c055258a02642bd977b0016004409c84d1020a015c2e081ab055e480c1cb929b297247bc39580070e75015e6c686871b610156943875c805300a40058021028200dc02a80110b82042c0d58381000a353a02ac0110282042c1b481d3103e485c16f86911886185c11780478f1e386a01dc2931885008601b803b00420014615403b8042002c01d40218052002c0108047044215f454792450caa014e008810b0c2e0da46d28da31b4206b451f85f70521011e0088021001604a40854029808e00a40544047802200a4085836901e9010679e8f29194216445a5403b8022042c1b48c42806f0044002800b2d4100a600280290067002c2e4801102160da429c40298022042c00580052cb6005600287012542065a008c011006e03bc0198015000a014c18a80470052000455d4029808e00dc077801100a6005418a8005005200045b94029800a004401b801501de014c18a8047007600440198037002a03bc0298315008e002c02080290ab202ac346801316222b9c18882ef03fe13dcbc7820904e1011e342805500a603bc002807d008d01560198053006e03bc0088005110e015c02a8015062a011c00a8559015e004c028837a80af014c00580290d0a59d202ac6850022014c00581270051014e00892a100aa014c03d801101de01540a0805325420184008803701de01540a080150ab2014c03e9481072e0abc3428f3e80a7004401b80ef00a601540a092a1002a15647968f451e7a27fc34683972902349202ac07500a64a840778033002a156402a80571eaa016c7ad806700e5015e02a807500a600cc01480150ab2137c02b85c10bbe20843de92732b3a02ac5fd4057801603bc0208029002a156402b8f791c7a3df428087b70fe50156032868500a9019695080ef079601d49508041021a1a4c01f80150ab21a140ab811880ab01d401b80ef008200542ac80551eee019418b89fe80ab137c03a92a1008200fc01b80150ab2083c349805700aa1404a91948080eb005495080ef0ab201d403c97bb00ee03840558f7b1e42035c0284077a4e601dc3fc407980821a147c240778fb21a14042807d1ef501d600a80532542002c02080290ab2392c7c48f871ec601be18886fb015617dc2a84065808200542ac820f0dc101860308d270d1a3cfa030c01100c21a2468e40618022010400a8559041e1a24691405581de0fd4029c00b05ca00de002811d254200dc014801119360184020810d0df60c4400a8559195a02ac2fb868b2a4232342708050806f004402080150ab2019402a8ca3194e083c0b6803700a50156032803300aa1fcc3ff87f91076137c03280610dfa010400a855900d233340d6852b0692332c0bb813c80d31ffc90b85c103f10196030801103ba010401480150ab2330402b814109be14043f987b7197d01860ee830100c201040198029002a1564008800b188631446268b81005617040d6927b2b39015601480150ab20152030d2a100163112026c5c103d10106aba928702da1a14aba8005009a010465f404daaea4a1c2ec804d25420334316405b800a004405992a100522fa408f8f2c80af0244019802900220f040a0811f17ed0156939959d01562e3a029cc110d1a3282026d5750071011e0008b68807f1bcc37a810c807700045a74033839e00cc00280010b660dea019c005039e02c408e40298052001401d804d007e07ac002803b03ba0414019804d007e03b4aba8011002a156402380531b2e362c0f88d9480a7001401d81dd020a011c0269575002200542ac86871b4a373437c81ad2f0e17046e8404d80660014614868b1865011e0198005002203240ed4039800a0472019c033039e00ea019c033000a011c9438dc9006600e4002806080731ac40198029002a15640028dad1b9616ac082807d00720abc11d83970d05011e0198005008e25ac0e58c32808f00cc01480150ab2001407781051b5a37246e3820f1b9501060ee811c807336b46e48ba903923592019c033007600e401fd5ed05c900e6002803b03ba041401c80ab00a200a40028c2d0b7200542ac91290fe61ffc27080050016308461c80a503f900ee0028098807300cc0028079002200146d380291b365a6401bc0150ab253b41cb89fe80671a140028013019e07740828011005200542ac8db11b4a137c05584ff0fe6485c01980511ba255dc0d087a28067001406781dd020a00446d280ab002a15640148db109be13fc3fc883b0fb220bc0198dcd0df206b42fb9787039a01d431186270c2216fc2e181b900760aec0834033800a195418c805b250a3732014c0050002037200bc07d0331004600a850f002a15ec00885b100de5e3a008c029002a16c42bd806f016a19bc3da8029028a078c00a80110af601bc9628017249e04c4158867a802f07b400b40298b6200542bd806f25fa00542bd85b100de205c05a95752a8a08ca00bc017004f009c7fd9013038a401a013c027027604bc8eb4027a3be06d48f8401780020062009c001000b002c010800500264a8405b4013802201040b381e5037602540b3801100260ee4013833900ca0c7c0ae4005808e00140b294192e61001600880270082008402980b7000a))) (q (ReplayFast.packedGroup 6 0xda413e40539c7a0da4034403781a600c60298036803b0074342805d1c4e0da46d6401d80ba03bc715400d9022003200cc03108360072006d245083e02d400780a90baa029c00280cd0086039c00581ef02c6003400c8190815316b4922841f001e02d405480eb010e010a05ad77b016357042d593b8811f20449598005011e107401783d50e490076be9801c80ff02c403f8143036e3faa058cfed238a05648e6407f9fde04bc8e3401d81ca0074021819d00fe48cc1328283016202d407640ef86d236c2076c0ed238e47340e291be81db03b48e281af237903b60ad81b72375039601880c701ca204420c40e982da01f406c40e581e603ac02180e52fa5039e0b080e7200e06dc80b40e7828604bc8fa40e581e603ac0218031003a03c2071c5b90b8e015a02fc05f00b9037e1b48e24816b1c4438080ba814302f405580e10169004600880a0808b004402240bb802202ea06ec0110241036e00892a681b3004416e408b8022022a051c0110145035e008814c8183004406040d58022040a047c011011d00f6008803c81a30044ad8406b802201aa004c0110011033600897568193004417840c580223af202ec01100b902f6008810a8173004463340b780223a5a05ac0111d2902ce0088bc6816300441dc40af80223b12056c0111d7502a600881e0814f00440f240a580222c9204fc011165102760088b2a813700446b94099802235d204bc0111ae102560088d7681230044593408d80223b0a042c0111d9101de0088dea80eb00446054071802237a2034c0111d7d01660088df0808f0044763402180223b2a00bc0110ee63092003c00500b2005c0238369000e00dc1ce807100d20084082407180b2001c00b804706d2001400a80de80d3366ca7882ae800f01640238369000a001a023c00b002e01a403884071c3e0bd40234071800a016400b803b00d3008c03a405f801606fa011c57b001d005e03a92a10022016400b800506d2008c61c839d00ea002c61680d3055e0b742be969b0dfe30d404a80688047016400b8369000a008caba80711b9237340bb805f1b62034c048405f8022002c03a8023000a016400b836900e23724055805f0dee0e74aba87012a4a15dc08281a50bc20a648e691dd0b6e046c01e922b0a9901c602c801706d2008c002805f0dee0e740389525020a06942f081f50eb901c602c801706d2001403880d302bd01c603a800500b2005c1b4805f073a55d43428dad055e04142be808480bf016400b8369025a00140118059002e0da4bda402380ea016400b8369000a0054337871505ea08842ac810500461f1c0964023873a0abc3be8dac802f002c00280171842008c17a8cd11aad008e002800b00be005e00b8071004501a60d691ee802f55d400b80750046016400280690afa034c005808d1c9239140558076811b034c005868500f6083c71c4069802e034c011800b010a39240348e44810b034c28c80590016001404a91ef035a021200bc023001601c415c802300b201d400580052a4a589438c86b100161a1471c807b034a005c0fa851280e3002c03840238016008c046816d002a3112046c00b0046023400a82f51c4e1a34676408d801601d401192a11c55008e06984df00ea002c0468a8f0132008c7258e3d0dea29642e083310bba20843de885724e6181c721402380ea2a3c00582f50046034c00586cb0d2208ec04b4099802201d4547800502da0be416e95e7047502360698655013205b49438c4b011a313204cc65501a619bc3368e47011a390a048cdc91b9a36c4046c0ab035a49cc4f181cc8077002c01d40858d0a01ee0058e4106d2371a034c0ab03e10166008806900ea01642bb807b00b901a6008807500b215ec08585770afa156400286ff00d24b0416e40698022017400580850dfe137c002806925820be2042c0110dfe4b0461e4059a46a003c008810b10220044048808d010a0164005800500ba02548f781ad1ae637b418880990136481c35793ed059e035204dc011001637b404c8ec900ba137c34c809b239a02748c783492f161b7c75e85c702a1027600883b9015a098204dc03f00161c5c1d28347068a0e840529203225e463c40094bd2832484c42b914b0346437c8d381f301f61d7a04cc0110016034401e91cd0ee20d1c1a2912f231e52f430692130729025600894e72972107c9039203007a1482048c01100b23b343428ec6811b00440428059001600146398c3d05f205b406d8693231e481c1a293d7239902160088059010a4b14a92810b034a039c75f408580220174069800f0215020e008800503f60b7202cc01100ea0014943801500ba01ecbbd80590356034c16e85a902150166008805d18e606b48f796ad001e01648ee407b8022002c2ac857b0afa042c26f807b1bd63b1c75d806980d2170420b407b89be02ac93987f90fe61f6403c8177017101e6008800b1d963af40348dec80eb00440098005023a033c033866f05ea019402787ea80e7033c342806480cf00440098005019e0194342808a80cb0044005809c80c301f4b61405b8022001417c4057800a00440418104800f001c6e58057000e5ed202bc011000e02642bd977b05f101560d6867123ed001e2d792c500aa001c2d480571b1a1a2c6d64057820a015c34882df10ea20940e9405780ae00fc00881050356) (q (ReplayFast.packedGroup 6 0xc2ac801b0046003404680ab0031008e2e0820f035a00b4057401b818a02b40118070801f00a400f8001000600842bb803f0012006c0078559005601740178031018a02b40378070806319bc01880ab014257a43de959d0b6602ca018c66f2d2100be0018559000a041404d80970b8206b4016c0ab2f0d00ae00780290002000c01085770012001401580ab005a041401782c3073a07f434580511b1900be33780030ab25a42016c003004200a401580ab001e15dc004801f0ab200b406f92730ff21a343ec836919e238ec24882f502ee12cc0e6402d80060084014802b01560004007866f0aee1564b48868b005a0da4703402d800200ac00180210aee007c2ac8029001e19bc05596910d1a579437181a10d02484c01695b719d900b60148001073a07f4028402b8052007c0008003004215dc01f80090ab200140158e271c8238e46ab81ad0b82018cbc38bb901c216cc706402b8052007c0008003004215dc01f80090ab200141b481051b8e36b40d685c12c3a1fd45264029803600a2010c013001e008438095e50056001400980cf001e008438095e506d203f2010c0030012006c2bf40178d0a005a00dc005000615ec00980cf258a000400f800f0012032403280210cde006c027817502ee01742e081ad005a03fc20f803d040500b68fd912b01b61352010c0030af6019a000c00500020082003c05709a201840034021804200c40078003005a00cc01795e50e020da471640339eba15dc5ba402f88b215dc3428f62805b0084001802d0af60224589402d805a06b437c8009000615640198e451c4202ac3459787005e384a019c02106d200c60168009000615640028dcb1aba1bec00980cf0af615dc6d38db301561a2c0d68d992f0e00be0718050805b008400f800503ae3922010c00f0042017438095e5000615dc009802a8043007c0018559000a004c02c8021012a011c04e83110bee15ec05e80ab082100ae016809e8047137c0018559000a17dc055868524e60264afc87f2803f1bfc960800e8033527c93940178002013c0524011800600142bb808a801f000c002819b0012000c2ac8005023a036401980110aee02ac02f927309be1fcc3ff868502da4a1c02d804500560132004c7e1001219bc001857d00cd0026001857d0071000e00192351022002c0178009000a17c402f8045035a59b406c81ab0b8258f48fa4003a46a001c0018811005e0024002800b00be00c402281ad001e03a406c81ab0b82089c008801901ae459c8e3820d002d003e0028009001600442d5868b006d000e0058811005e0024002923500be000c02280230e2a007c00881ad006a003c01980d30156021c8ea4035808a017c0d680d9035617042ea91f4804700140049235008a000c408805f0046107c0ea805480470024002881100be001408e81ab0105000e001803d0e221b9ca464003807a031c00288110012017c91a80c10006028c38a80110d92008c00796ad0066034c05591be804701fc5d780ec800700240608005007a204402f802f0046129425784b10956001c06594bd2ed6000c2e391d1036e4722011c009018200bc4089235007e00d436784c9004500d600480c1007a031c002811d03f600d201bc0b918520da46204035800a2044004805f005e036407481ab0b82001c91c91d0804700bc00288110012017c06c85c1023a008c019855b2ce100ce01d80bc8063002c03a8c0506d2301a017c00900b500b634280a4803b001400e401b8002013c0484019807a036c105400d810a01f406240098016003400480d1000a5dec00c8053018601f42d981391c220da405b4019801a0024068977b000e16cc2684009801e021c00c81d100120014bbd92450e2a19540079525003a00dc018800d007a006c05580e1005a09b4132817b108a04fc03b90c50786432a016c00d007a003c922808f0086012426380d4803700640e88009000a5dec92287150caa003ca92801d006e00c4006803d237e00cc0bd8165011e00b400d802f072202ea019d0d3000a062488f826d068e46c41e180dc80330014bbd800100e6022a004c0052ef6491438a8655001e549400e803700021c44373800d007a4974019803500325744004841d238e012c8df4035800a003c019925d248a074404785f1008500ce9d881ef03a25f6a00cc0c700d60e3a006c00f001a4a84bbd80b1006a0014bbd9245001a002c0198069083e0064054912703b20014bbd92450e2a002c01a8007015200340198069083e01040e8807b00520604136809300f102a60d6801c81271afc8d940799c5606c45de81ad023e4362020c5d5008238ac7258e3d035a17048fa404180fa09f201ac03300161c5432a92452ef600140868041006202ac26f80352b82001c93987f300f201b41b486851c8d01b6082807d1b9900d6922810d000a5dec38a8655001600c402080ab001a00cc034841f03a201b4003807b030209ac2d583f7006a434c199916080f700140c48093008501b600681d1000a5dec92287150caa002c01884df008202ac01984b3247652bc3eb81c700da06241ea8853223e478c29281cc80d3107c0bd8165026e02c4021404180f60232019c00b001a1c5432a92452ef6001405a80070066034c00780308067059c00e92c52a4a014c03e81a500660102029c10500a601a434280ac80d3) (ReplayFast.packedGroup 3 0x16000c002817d000100160028001002a058a002c00100060014004800702fe003c0068017002100360018001001a001a007c17f010209b49e28024800f000400180070afa54940b140078002000c0be8001000e4b140b14007800615fc000853b046e029c2d98191026a001c0ef84d10b76009a006c17f02c500260008013000605f405f4001800600842bb800f003a0024000800f0052007c00180210aee00fc002800d003204141b497b88033003400185590b82006410781ad2f0e293405588071c8621d4b0e40198006156400c8f831c8201f40c540198006156400280ab003201f4acb806c801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39411 : (runProg 6 (evenMask 217) (s39411,get4 s39411 0) p39411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h46 h54 h64 h79 h80 h94 h100 h114 h117 h124 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s39411 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3718,Z6863,(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R Z4502 u100 100),Z7837,(R u65 Z853 65)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5050 u127 127),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u121 Z2548 121),(R Z5451 u100 100),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z191 u100 100),(R Z3979 u20 20),Z7003,(R Z191 u100 100)⟩,⟨(R Z1047 u53 53),Z4655,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u110 Z1961 110),(R (R Z5131 u20 20) u100 100),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z5587 u100 100),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4140 u20 20),Z7225,(R u65 Z415 65)⟩,⟨Z1228,(R Z4801 u100 100),Z1228,Z1228⟩,⟨(R (R Z2159 u46 46) u58 58),Z5239,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u124 (R u121 Z3047 121) 124),(R (R Z5706 u100 100) u127 127),(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨(R u80 Z583 80),(R Z4322 u100 100),Z7607,(R u80 Z583 80)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z4906 u20 20),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2295,(R Z5356 u100 100),Z2295,Z2295⟩,⟨Z3519,(R Z5851 u127 127),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3759,Z6884,(R u65 Z25 65)⟩,⟨Z904,Z4543,Z904,Z904⟩,⟨Z1817,(R Z5073 u20 20),Z1817,Z1817⟩,⟨Z2633,(R Z5472 u127 127),Z2633,Z2633⟩⟩,⟨⟨Z289,Z4015,Z7046,Z289⟩,⟨(R (R Z1124 u94 94) u118 118),Z4700,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2010 71),(R (R Z5151 u20 20) u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2851 u53 53),Z5612,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z460,(R (R Z4186 u20 20) u127 127),Z7269,Z460⟩,⟨(R u121 Z1274 121),Z4830,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2200,(R Z5271 u114 114),Z2200,Z2200⟩,⟨(R Z3237 u61 61),(R (R Z5742 u114 114) u127 127),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z647 u79 79),Z4358,Z7660,(R Z647 u79 79)⟩,⟨Z1566,(R Z4940 u100 100),Z1566,Z1566⟩,⟨(R u126 (R u110 Z2377 110) 126),(R Z5376 u114 114),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3583,Z6739,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3795,Z6905,(R u1 Z42 1)⟩,⟨Z944,Z4580,Z944,Z944⟩,⟨Z1834,(R Z5091 u20 20),Z1834,Z1834⟩,⟨Z2656,(R Z5494 u114 114),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z318 71),Z4060,Z7115,(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),(R Z4752 u20 20),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2053,(R Z5173 u20 20),Z2053,Z2053⟩,⟨Z2897,(R Z5637 u127 127),Z2897,Z2897⟩⟩,⟨⟨Z492,Z4223,Z7329,Z492⟩,⟨(R u28 Z1342 28),(R Z4853 u114 114),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2228,(R Z5300 u114 114),Z2228,Z2228⟩,⟨Z3384,Z5780,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z716 7),(R Z4419 u127 127),Z7774,(R u7 Z716 7)⟩,⟨Z1606,Z4972,Z1606,Z1606⟩,⟨Z2407,Z5398,Z2407,Z2407⟩,⟨Z3618,Z6773,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,Z6955,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1002,(R Z4619 u127 127),Z1002,Z1002⟩,⟨(R u117 Z1905 117),(R Z5112 u20 20),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2689 u20 20),Z5537,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4099 u114 114),Z7164,(R u7 Z344 7)⟩,⟨(R Z1207 u20 20),Z4774,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2089 57),Z5203,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5673 u100 100),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z543,Z4279,Z7542,Z543⟩,⟨(R Z1390 u92 92),(R Z4877 u114 114),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2247,Z5329,Z2247,Z2247⟩,⟨Z3449,(R Z5810 u127 127),Z3449,Z3449⟩⟩,⟨⟨(R u80 (R Z805 u79 79) 80),Z4459,Z7810,(R u80 (R Z805 u79 79) 80)⟩,⟨(R u65 Z1701 65),Z5021,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z5431 u100 100),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3665,Z6822,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,Z6867,(R u1 Z12 1)⟩,⟨Z864,Z4515,Z7847,Z864⟩,⟨Z1788,(R Z5059 u20 20),Z1788,Z1788⟩,⟨(R u54 Z2567 54),Z5456,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3988,Z7012,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1067 117),(R Z4671 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1977,(R (R (R Z5137 u20 20) u100 100) u127 127),Z1977,Z1977⟩,⟨(R u62 (R u54 Z2787 54) 62),(R Z5593 u100 100),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4152 u20 20),Z7245,(R u65 Z424 65)⟩,⟨Z1232,Z4805,Z1232,Z1232⟩,⟨(R u110 Z2163 110),(R (R Z5252 u100 100) u114 114),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u121 Z3060 121),(R Z5716 u127 127),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z596 u92 92),Z4330,Z7614,(R Z596 u92 92)⟩,⟨Z1487,(R Z4912 u20 20),Z1487,Z1487⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5362 u100 100) u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3525,(R Z5867 u127 127),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3764,Z6889,(R u65 Z29 65)⟩,⟨(R Z913 u114 114),Z4555,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1822,(R Z5077 u20 20),Z1822,Z1822⟩,⟨Z2638,Z5476,Z2638,Z2638⟩⟩,⟨⟨Z294,Z4023,Z7065,Z294⟩,⟨Z1129,(R Z4727 u127 127),Z1129,Z1129⟩,⟨(R u71 Z2018 71),(R Z5157 u20 20),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2858,(R Z5619 u114 114),Z2858,Z2858⟩⟩,⟨⟨Z476,Z4196,Z7275,Z476⟩,⟨(R u121 Z1280 121),Z4835,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,Z5277,Z2212,Z2212⟩,⟨Z3323,(R Z5755 u114 114),Z3323,Z3323⟩⟩,⟨⟨Z657,(R Z4367 u127 127),Z7679,Z657⟩,⟨Z1577,(R Z4946 u114 114),Z1577,Z1577⟩,⟨(R u126 (R u110 Z2386 110) 126),Z5382,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3591,Z6744,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3821,Z6911,(R u65 Z64 65)⟩,⟨Z950,Z4591,Z950,Z950⟩,⟨Z1838,(R Z5095 u20 20),Z1838,Z1838⟩,⟨Z2660,(R Z5502 u127 127),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z325 71),(R Z4074 u100 100),Z7127,(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R (R Z4756 u20 20) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2064,(R (R Z5180 u20 20) u114 114),Z2064,Z2064⟩,⟨Z2923,Z5644,Z2923,Z2923⟩⟩,⟨⟨Z503,(R Z4232 u114 114),Z7379,Z503⟩,⟨(R u28 Z1349 28),Z4860,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2234,Z5314,Z2234,Z2234⟩,⟨Z3390,(R Z5790 u114 114),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z723 7),Z4431,Z7779,(R u7 Z723 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z4992 u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2425,(R Z5405 u114 114),Z2425,Z2425⟩,⟨Z3635,Z6799,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,Z6968,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1009,(R Z4627 u114 114),Z1009,Z1009⟩,⟨Z1919,(R Z5117 u20 20),Z1919,Z1919⟩,⟨(R u124 Z2697 124),(R Z5550 u127 127),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4118 u127 127),Z7185,(R u71 Z364 71)⟩,⟨Z1213,(R Z4787 u100 100),Z1213,Z1213⟩,⟨(R u121 Z2112 121),Z5211,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2961 121),(R (R Z5679 u100 100) u127 127),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4291 u114 114),Z7549,(R u28 Z549 28)⟩,⟨(R u28 Z1395 28),(R Z4883 u114 114),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2255,Z5341,Z2255,Z2255⟩,⟨Z3456,Z5820,Z3456,Z3456⟩⟩,⟨⟨(R u80 (R Z809 u79 79) 80),(R Z4474 u100 100),Z7815,(R u80 (R Z809 u79 79) 80)⟩,⟨Z1712,Z5026,Z1712,Z1712⟩,⟨(R u80 Z2487 80),Z5436,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3675,Z6848,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3738,Z6874,(R u1 Z16 1)⟩,⟨(R Z885 u20 20),Z4523,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1802,(R Z5063 u20 20),Z1802,Z1802⟩,⟨(R Z2584 u58 58),Z5461,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3999,Z7019,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R Z4676 u114 114),Z1079,Z1079⟩,⟨(R u7 Z1987 7),(R Z5141 u20 20),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2825,Z5599,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z431 65),(R Z4164 u20 20),Z7261,(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),Z4810,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u110 Z2175 110),Z5259,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R Z5724 u127 127),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z620,Z4340,Z7624,Z620⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z4916 u20 20),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u110 Z2325 110),Z5366,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3550,Z6719,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3782,Z6894,(R u65 Z33 65)⟩,⟨Z917,Z4562,Z917,Z917⟩,⟨Z1826,(R Z5081 u20 20),Z1826,Z1826⟩,⟨Z2645,(R Z5482 u114 114),Z2645,Z2645⟩⟩,⟨⟨(R u7 Z304 7),Z4031,Z7088,(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),Z4742,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),(R Z5162 u20 20),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2878,Z5625,Z2878,Z2878⟩⟩,⟨⟨Z483,(R Z4207 u100 100),Z7284,Z483⟩,⟨(R u28 Z1291 28),(R Z4840 u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2217,(R Z5284 u127 127),Z2217,Z2217⟩,⟨Z3351,(R Z5762 u114 114),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4383,Z7708,(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1581,Z4953,Z1581,Z1581⟩,⟨(R u126 (R u110 Z2393 110) 126),Z5387,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3606,Z6756,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,Z6919,(R u65 Z68 65)⟩,⟨Z964,Z4596,Z964,Z964⟩,⟨Z1844,(R (R Z5101 u20 20) u127 127),Z1844,Z1844⟩,⟨Z2664,Z5512,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z332 71),Z4083,Z7147,(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R Z4760 u20 20),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2077 u100 100),Z5193,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R Z2929 u128 128),(R Z5655 u100 100),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z518,Z4263,Z7396,Z518⟩,⟨Z1379,(R Z4867 u127 127),Z1379,Z1379⟩,⟨Z2238,Z5318,Z2238,Z2238⟩,⟨Z3424,(R Z5796 u114 114),Z3424,Z3424⟩⟩,⟨⟨(R u80 Z797 80),Z4442,Z7791,(R u80 Z797 80)⟩,⟨(R u1 Z1672 1),(R Z4999 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5416 u127 127),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3647,Z6809,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3883,Z6976,(R Z162 u20 20)⟩,⟨(R Z1018 u92 92),Z4640,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1928,(R (R Z5121 u20 20) u114 114),Z1928,Z1928⟩,⟨(R (R Z2715 u100 100) u114 114),(R Z5566 u114 114),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4124 u20 20),Z7206,(R u80 (R u71 Z368 71) 80)⟩,⟨Z1220,Z4791,Z1220,Z1220⟩,⟨(R u121 Z2123 121),Z5215,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3018,(R (R Z5686 u100 100) u127 127),Z3018,Z3018⟩⟩,⟨⟨(R u28 Z560 28),Z4302,Z7565,(R u28 Z560 28)⟩,⟨(R u28 (R Z1415 u20 20) 28),(R Z4889 u114 114),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨(R Z2267 u60 60),(R Z5346 u114 114),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3495,Z5829,Z3495,Z3495⟩⟩,⟨⟨(R u1 Z823 1),(R Z4483 u100 100),Z7824,(R u1 Z823 1)⟩,⟨Z1726,(R Z5036 u114 114),Z1726,Z1726⟩,⟨(R u110 (R u80 Z2495 80) 110),(R Z5442 u127 127),(R u110 (R u80 Z2495 80) 110),(R u110 (R u80 Z2495 80) 110)⟩,⟨Z3696,Z6855,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3755,Z6879,(R u65 Z20 65)⟩,⟨Z892,(R Z4531 u114 114),Z892,Z892⟩,⟨(R Z1813 u100 100),(R (R Z5067 u20 20) u114 114),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2623,Z5466,Z2623,Z2623⟩⟩,⟨⟨Z267,Z4010,Z7031,Z267⟩,⟨Z1103,(R (R Z4690 u114 114) u127 127),Z1103,Z1103⟩,⟨(R u7 Z1995 7),(R (R Z5147 u20 20) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2834,Z5608,Z2834,Z2834⟩⟩,⟨⟨Z452,(R Z4170 u20 20),Z7265,Z452⟩,⟨(R u121 Z1265 121),(R Z4825 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2189,Z5265,Z2189,Z2189⟩,⟨(R (R Z3232 u61 61) u64 64),Z5733,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z632,(R Z4347 u114 114),Z7630,Z632⟩,⟨Z1554,Z4927,Z1554,Z1554⟩,⟨Z2334,(R Z5372 u127 127),Z2334,Z2334⟩,⟨Z3569,Z6726,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3787,Z6898,(R u1 Z37 1)⟩,⟨(R Z940 u20 20),(R Z4568 u114 114),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1830,(R (R Z5087 u20 20) u127 127),Z1830,Z1830⟩,⟨Z2649,(R Z5488 u114 114),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z314 7),(R Z4048 u127 127),Z7098,(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),Z4746,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2044,(R Z5167 u20 20),Z2044,Z2044⟩,⟨Z2885,(R Z5631 u127 127),Z2885,Z2885⟩⟩,⟨⟨Z488,Z4215,Z7289,Z488⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z4846 u100 100),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2223,(R Z5292 u114 114),Z2223,Z2223⟩,⟨Z3357,Z5771,Z3357,Z3357⟩⟩,⟨⟨(R u80 Z689 80),(R Z4400 u114 114),Z7731,(R u80 Z689 80)⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z4960 u114 114),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2402,Z5392,Z2402,Z2402⟩,⟨Z3612,Z6761,Z3612,Z3612⟩⟩⟩,⟨⟨⟨Z87,Z3837,Z6926,Z87⟩,⟨Z969,Z4603,Z969,Z969⟩,⟨(R Z1895 u53 53),(R Z5106 u20 20),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2669,(R Z5521 u100 100),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z337 7),Z4088,Z7154,(R u7 Z337 7)⟩,⟨(R Z1203 u20 20),(R Z4765 u20 20),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2081 u100 100),Z5199,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2941 57),(R (R Z5666 u100 100) u114 114),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z529,Z4274,Z7518,Z529⟩,⟨Z1386,Z4871,Z1386,Z1386⟩,⟨Z2242,Z5322,Z2242,Z2242⟩,⟨Z3430,(R Z5802 u114 114),Z3430,Z3430⟩⟩,⟨⟨(R u80 Z801 80),(R Z4448 u114 114),Z7801,(R u80 Z801 80)⟩,⟨(R u65 Z1694 65),(R Z5015 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z5424,Z2454,Z2454⟩,⟨Z3656,Z6814,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3974,Z6981,(R Z166 u20 20)⟩,⟨(R Z1022 u92 92),(R Z4650 u114 114),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1951,(R (R Z5127 u20 20) u100 100),Z1951,Z1951⟩,⟨(R u117 Z2764 117),(R Z5574 u114 114),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4131 u20 20),Z7219,(R u1 Z389 1)⟩,⟨Z1224,Z4796,Z1224,Z1224⟩,⟨Z2136,(R Z5229 u114 114),Z2136,Z2136⟩,⟨(R u57 Z3032 57),(R (R Z5693 u100 100) u114 114),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z576,(R Z4311 u127 127),Z7602,Z576⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u60 60),(R Z4897 u127 127),(R (R u28 (R Z1420 u20 20) 28) u60 60),(R (R u28 (R Z1420 u20 20) 28) u60 60)⟩,⟨(R u124 Z2280 124),(R Z5352 u100 100),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3503,(R Z5840 u114 114),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4490 u100 100) u114 114),Z7829,(R u65 Z845 65)⟩,⟨(R Z1760 u100 100),(R Z5042 u114 114),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2521 57),(R Z5446 u100 100),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3712,Z6859,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,Z6864,(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R Z4504 u100 100),Z7843,(R u65 Z854 65)⟩,⟨Z1765,(R Z5055 u127 127),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5453 u100 100) u127 127),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z192 u100 100),(R Z3980 u20 20),Z7006,(R Z192 u100 100)⟩,⟨(R Z1049 u53 53),Z4662,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u110 Z1965 110),(R (R (R Z5132 u20 20) u100 100) u114 114),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z5588 u100 100),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4142 u20 20) u100 100),Z7226,(R u65 Z418 65)⟩,⟨Z1229,Z4802,Z1229,Z1229⟩,⟨(R Z2160 u58 58),(R Z5241 u114 114),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u124 (R u121 Z3048 121) 124),(R Z5711 u114 114),(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨(R u80 Z585 80),(R Z4323 u100 100),Z7608,(R u80 Z585 80)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z4909 u20 20) u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2310,(R (R Z5357 u100 100) u114 114),Z2310,Z2310⟩,⟨Z3521,(R Z5854 u114 114),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3760,Z6885,(R u65 Z26 65)⟩,⟨Z907,(R Z4550 u127 127),Z907,Z907⟩,⟨Z1819,(R Z5074 u20 20),Z1819,Z1819⟩,⟨Z2634,Z5473,Z2634,Z2634⟩⟩,⟨⟨Z290,Z4018,Z7048,Z290⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z4706 u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2012 71),(R Z5152 u20 20),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u117 Z2852 117),Z5614,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z461,(R (R Z4187 u20 20) u127 127),Z7271,Z461⟩,⟨(R u121 Z1276 121),Z4831,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2202,Z5272,Z2202,Z2202⟩,⟨Z3317,Z5744,Z3317,Z3317⟩⟩,⟨⟨(R Z649 u79 79),Z4359,Z7663,(R Z649 u79 79)⟩,⟨Z1569,Z4943,Z1569,Z1569⟩,⟨(R u126 (R u110 Z2380 110) 126),Z5377,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3585,Z6740,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,Z6906,(R u1 Z45 1)⟩,⟨Z945,(R Z4586 u127 127),Z945,Z945⟩,⟨Z1835,(R Z5092 u20 20),Z1835,Z1835⟩,⟨Z2657,(R Z5496 u114 114),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z319 71),Z4063,Z7123,(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R Z4753 u20 20),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2054,(R Z5175 u20 20),Z2054,Z2054⟩,⟨Z2910,(R Z5638 u114 114),Z2910,Z2910⟩⟩,⟨⟨Z493,Z4224,Z7350,Z493⟩,⟨(R u28 Z1343 28),Z4854,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2230,(R (R Z5302 u114 114) u127 127),Z2230,Z2230⟩,⟨Z3385,(R Z5782 u127 127),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z719 7),(R Z4422 u100 100),Z7775,(R u7 Z719 7)⟩,⟨(R u28 Z1611 28),(R Z4979 u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2408,Z5400,Z2408,Z2408⟩,⟨Z3620,Z6775,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,Z6962,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1003,(R Z4620 u127 127),Z1003,Z1003⟩,⟨(R u117 Z1909 117),(R (R Z5114 u20 20) u127 127),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z2690 u20 20) u60 60),Z5539,(R (R Z2690 u20 20) u60 60),(R (R Z2690 u20 20) u60 60)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4100 u114 114),Z7166,(R u71 Z361 71)⟩,⟨Z1209,Z4776,Z1209,Z1209⟩,⟨(R u57 Z2091 57),Z5205,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2955 121),(R (R Z5674 u100 100) u114 114),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4283,Z7543,(R Z544 u79 79)⟩,⟨(R Z1391 u92 92),Z4878,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2249,Z5333,Z2249,Z2249⟩,⟨Z3451,(R Z5815 u127 127),Z3451,Z3451⟩⟩,⟨⟨(R u80 (R Z806 u79 79) 80),(R Z4466 u127 127),Z7812,(R u80 (R Z806 u79 79) 80)⟩,⟨(R u65 Z1703 65),Z5022,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z5432,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3668,Z6830,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3733,Z6868,(R u1 Z13 1)⟩,⟨Z873,Z4518,Z7850,Z873⟩,⟨Z1789,(R Z5060 u20 20),Z1789,Z1789⟩,⟨(R u54 Z2572 54),Z5457,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3990,Z7016,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1070,(R Z4672 u127 127),Z1070,Z1070⟩,⟨(R u7 Z1981 7),(R Z5138 u20 20),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z5595 u100 100),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4154 u20 20),Z7257,(R u65 Z427 65)⟩,⟨Z1233,Z4806,Z1233,Z1233⟩,⟨Z2166,(R Z5253 u100 100),Z2166,Z2166⟩,⟨(R u124 Z3105 124),(R Z5719 u114 114),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨Z599,Z4332,Z7615,Z599⟩,⟨Z1490,(R Z4913 u20 20),Z1490,Z1490⟩,⟨(R (R Z2320 u46 46) u61 61),Z5363,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3545,Z6713,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3775,Z6890,(R u65 Z30 65)⟩,⟨(R Z914 u114 114),Z4556,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1823,(R Z5078 u20 20),Z1823,Z1823⟩,⟨Z2639,Z5478,Z2639,Z2639⟩⟩,⟨⟨Z295,(R Z4026 u114 114),Z7083,Z295⟩,⟨(R u7 Z1132 7),(R Z4733 u20 20),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),(R Z5158 u20 20),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u117 Z2863 117),Z5620,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z478,Z4199,Z7276,Z478⟩,⟨Z1282,(R Z4837 u127 127),Z1282,Z1282⟩,⟨Z2213,(R Z5279 u114 114),Z2213,Z2213⟩,⟨Z3326,Z5756,Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4371,Z7697,(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1578,Z4947,Z1578,Z1578⟩,⟨(R u126 (R u110 Z2388 110) 126),Z5383,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3593,Z6745,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3822,Z6912,(R u65 Z65 65)⟩,⟨Z952,Z4592,Z952,Z952⟩,⟨Z1839,(R (R Z5096 u20 20) u114 114),Z1839,Z1839⟩,⟨Z2661,(R Z5507 u127 127),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z326 71),(R Z4075 u100 100),Z7141,(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R Z4757 u20 20),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2070,(R (R (R Z5182 u20 20) u114 114) u127 127),Z2070,Z2070⟩,⟨(R (R Z2925 u118 118) u128 128),(R Z5646 u127 127),(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨Z514,(R Z4251 u127 127),Z7388,Z514⟩,⟨(R u28 Z1350 28),(R Z4862 u114 114),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2235,(R Z5315 u100 100),Z2235,Z2235⟩,⟨Z3410,Z5791,Z3410,Z3410⟩⟩,⟨⟨(R u7 Z725 7),Z4434,Z7780,(R u7 Z725 7)⟩,⟨Z1659,(R Z4995 u100 100),Z1659,Z1659⟩,⟨Z2426,(R (R Z5407 u114 114) u127 127),Z2426,Z2426⟩,⟨Z3642,Z6801,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3880,Z6973,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1012,(R Z4628 u114 114),Z1012,Z1012⟩,⟨Z1924,(R Z5118 u20 20),Z1924,Z1924⟩,⟨Z2699,Z5552,Z2699,Z2699⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4119 u127 127),Z7202,(R u80 (R u71 Z365 71) 80)⟩,⟨Z1215,Z4788,Z1215,Z1215⟩,⟨(R u121 Z2117 121),Z5212,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),(R Z5680 u100 100),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4292 u114 114),Z7557,(R u28 Z554 28)⟩,⟨(R u28 Z1397 28),Z4884,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2257,Z5342,Z2257,Z2257⟩,⟨Z3458,(R Z5823 u114 114),Z3458,Z3458⟩⟩,⟨⟨Z811,(R Z4478 u100 100),Z7817,Z811⟩,⟨Z1720,Z5029,Z1720,Z1720⟩,⟨(R u80 Z2489 80),(R Z5437 u114 114),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3689,Z6849,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3739,Z6875,(R u1 Z17 1)⟩,⟨(R Z887 u20 20),Z4527,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1803,(R Z5064 u20 20),Z1803,Z1803⟩,⟨Z2613,(R Z5463 u127 127),Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4002 u100 100),Z7021,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R Z4682 u114 114),Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R (R Z5142 u20 20) u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2830,Z5600,Z2830,Z2830⟩⟩,⟨⟨Z436,(R (R Z4166 u20 20) u114 114),Z7262,Z436⟩,⟨(R u57 Z1242 57),(R Z4812 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2177,Z5261,Z2177,Z2177⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),(R Z5726 u114 114),(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨Z621,Z4342,Z7625,Z621⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z4918 u20 20),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u110 Z2326 110),(R Z5367 u114 114),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3563,Z6720,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3783,Z6895,(R u65 Z34 65)⟩,⟨Z932,Z4564,Z932,Z932⟩,⟨Z1827,(R (R Z5082 u20 20) u114 114),Z1827,Z1827⟩,⟨Z2646,Z5483,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z305 7),Z4038,Z7090,(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),Z4743,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,(R (R Z5164 u20 20) u127 127),Z2030,Z2030⟩,⟨(R u54 Z2881 54),(R Z5626 u114 114),(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨Z485,(R Z4208 u100 100),Z7285,Z485⟩,⟨(R u28 Z1302 28),(R Z4842 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2219,(R Z5286 u114 114),Z2219,Z2219⟩,⟨Z3352,Z5765,Z3352,Z3352⟩⟩,⟨⟨(R u80 Z679 80),Z4387,Z7714,(R u80 Z679 80)⟩,⟨Z1584,(R Z4954 u100 100),Z1584,Z1584⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z5389 u127 127),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3609,Z6757,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,Z6920,(R u65 Z69 65)⟩,⟨Z966,(R Z4598 u114 114),Z966,Z966⟩,⟨Z1871,(R Z5102 u20 20),Z1871,Z1871⟩,⟨Z2665,Z5514,Z2665,Z2665⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4084,Z7148,(R (R u71 Z333 71) u79 79)⟩,⟨Z1177,(R Z4761 u20 20),Z1177,Z1177⟩,⟨(R Z2078 u100 100),(R Z5196 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z2930 u118 118) u128 128),(R (R Z5657 u100 100) u114 114),(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨Z519,(R Z4266 u100 100),Z7492,Z519⟩,⟨Z1381,Z4868,Z1381,Z1381⟩,⟨Z2239,Z5319,Z2239,Z2239⟩,⟨Z3425,Z5797,Z3425,Z3425⟩⟩,⟨⟨(R u80 Z798 80),Z4443,Z7798,(R u80 Z798 80)⟩,⟨(R u1 Z1674 1),Z5007,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z5419 u100 100),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3649,Z6810,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z163,Z3884,Z6977,Z163⟩,⟨Z1019,(R Z4646 u127 127),Z1019,Z1019⟩,⟨Z1931,(R Z5122 u20 20),Z1931,Z1931⟩,⟨(R u117 Z2757 117),Z5567,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4126 u20 20),Z7208,(R u80 (R u71 Z369 71) 80)⟩,⟨Z1221,Z4792,Z1221,Z1221⟩,⟨(R u121 Z2125 121),(R Z5216 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3029 57),(R (R Z5687 u100 100) u114 114),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u28 Z562 28),Z4303,Z7597,(R u28 Z562 28)⟩,⟨(R (R u28 (R Z1416 u20 20) 28) u60 60),(R Z4891 u114 114),(R (R u28 (R Z1416 u20 20) 28) u60 60),(R (R u28 (R Z1416 u20 20) 28) u60 60)⟩,⟨(R u124 Z2271 124),Z5347,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3498,(R Z5831 u127 127),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z830 1),(R Z4486 u100 100),Z7825,(R u1 Z830 1)⟩,⟨Z1729,Z5037,Z1729,Z1729⟩,⟨(R u80 Z2498 80),(R Z5443 u100 100),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3707,Z6856,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,Z6880,(R u65 Z21 65)⟩,⟨Z895,(R Z4532 u114 114),Z895,Z895⟩,⟨(R Z1814 u100 100),(R Z5068 u20 20),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2626,(R Z5467 u114 114),Z2626,Z2626⟩⟩,⟨⟨Z269,Z4011,Z7035,Z269⟩,⟨Z1105,(R (R Z4691 u114 114) u127 127),Z1105,Z1105⟩,⟨(R u7 Z1996 7),(R Z5148 u20 20),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2848 u53 53),Z5609,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z453,(R Z4172 u20 20),Z7266,Z453⟩,⟨(R u121 Z1268 121),(R Z4826 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2194,(R Z5267 u127 127),Z2194,Z2194⟩,⟨(R (R Z3233 u61 61) u64 64),Z5735,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z635,(R Z4348 u114 114),Z7631,Z635⟩,⟨Z1557,Z4930,Z1557,Z1557⟩,⟨Z2336,Z5373,Z2336,Z2336⟩,⟨Z3570,Z6727,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3789,Z6899,(R u1 Z38 1)⟩,⟨(R Z941 u20 20),Z4570,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1831,(R Z5088 u20 20),Z1831,Z1831⟩,⟨Z2651,Z5489,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z315 7),Z4056,Z7100,(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),Z4748,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2047,(R Z5169 u20 20),Z2047,Z2047⟩,⟨Z2888,(R Z5632 u114 114),Z2888,Z2888⟩⟩,⟨⟨Z489,Z4216,Z7290,Z489⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z4848 u100 100) u127 127),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2224,Z5295,Z2224,Z2224⟩,⟨Z3359,(R Z5774 u114 114),Z3359,Z3359⟩⟩,⟨⟨(R u110 (R u80 Z691 80) 110),Z4403,Z7769,(R u110 (R u80 Z691 80) 110)⟩,⟨(R (R Z1603 u79 79) u127 127),Z4961,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨Z2404,Z5394,Z2404,Z2404⟩,⟨Z3613,Z6762,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3839,Z6927,Z88⟩,⟨Z997,Z4610,Z997,Z997⟩,⟨(R Z1897 u53 53),(R Z5107 u20 20),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2672,(R Z5525 u100 100),Z2672,Z2672⟩⟩,⟨⟨(R u7 Z338 7),Z4091,Z7155,(R u7 Z338 7)⟩,⟨(R Z1204 u20 20),(R (R Z4767 u20 20) u127 127),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R Z2082 u100 100),Z5200,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z2945 57),(R Z5669 u100 100),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z535,Z4275,Z7535,Z535⟩,⟨Z1387,Z4873,Z1387,Z1387⟩,⟨Z2243,Z5324,Z2243,Z2243⟩,⟨Z3443,(R Z5804 u114 114),Z3443,Z3443⟩⟩,⟨⟨(R u80 Z802 80),Z4450,Z7802,(R u80 Z802 80)⟩,⟨(R u65 Z1695 65),Z5016,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2459,(R Z5425 u114 114),Z2459,Z2459⟩,⟨Z3658,Z6815,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z188,Z3975,Z6987,Z188⟩,⟨Z1023,(R Z4651 u114 114),Z1023,Z1023⟩,⟨(R u110 Z1952 110),(R (R Z5128 u20 20) u100 100),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z5576 u114 114) u127 127),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4135 u20 20),Z7220,(R u1 Z392 1)⟩,⟨Z1225,(R Z4798 u127 127),Z1225,Z1225⟩,⟨Z2145,Z5232,Z2145,Z2145⟩,⟨(R u57 Z3033 57),(R (R Z5695 u100 100) u114 114),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u80 Z577 80),Z4315,Z7603,(R u80 Z577 80)⟩,⟨Z1447,(R Z4902 u127 127),Z1447,Z1447⟩,⟨(R u124 Z2284 124),(R Z5353 u100 100),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3505,(R (R Z5842 u114 114) u127 127),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4492 u100 100) u114 114),Z7830,(R u65 Z847 65)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5044 u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u57 Z2522 57),(R Z5447 u100 100),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3713,Z6860,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3721,Z6865,(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R (R Z4510 u100 100) u127 127),Z7844,(R u65 Z856 65)⟩,⟨Z1773,(R Z5057 u20 20),Z1773,Z1773⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5454,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z194,Z3983,Z7009,Z194⟩,⟨(R u117 Z1056 117),Z4664,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u110 Z1968 110),(R (R Z5133 u20 20) u100 100),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z5589 u100 100),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4144 u20 20) u100 100),Z7227,(R u65 Z421 65)⟩,⟨Z1230,Z4803,Z1230,Z1230⟩,⟨(R (R Z2161 u46 46) u58 58),Z5244,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3058 121),Z5712,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z587,Z4326,Z7609,Z587⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z4910 u20 20),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5358 u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3522,(R (R Z5856 u114 114) u127 127),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3762,Z6887,(R u65 Z27 65)⟩,⟨Z911,(R Z4551 u127 127),Z911,Z911⟩,⟨Z1820,(R Z5075 u20 20),Z1820,Z1820⟩,⟨Z2635,Z5474,Z2635,Z2635⟩⟩,⟨⟨Z292,Z4019,Z7049,Z292⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z4707 u127 127),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2013 71),(R Z5154 u20 20),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u117 Z2854 117),(R Z5616 u127 127),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z469,Z4191,Z7273,Z469⟩,⟨(R u121 Z1277 121),(R Z4832 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,Z5274,Z2207,Z2207⟩,⟨Z3318,(R Z5746 u127 127),Z3318,Z3318⟩⟩,⟨⟨(R Z651 u79 79),Z4360,Z7669,(R Z651 u79 79)⟩,⟨Z1572,Z4944,Z1572,Z1572⟩,⟨(R u126 (R u110 Z2382 110) 126),Z5379,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3586,Z6741,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,Z6908,(R u65 Z62 65)⟩,⟨Z947,(R Z4587 u127 127),Z947,Z947⟩,⟨Z1836,(R Z5093 u20 20),Z1836,Z1836⟩,⟨Z2658,(R (R Z5498 u114 114) u127 127),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z321 71),Z4067,Z7124,(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R Z4754 u20 20),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2055,(R (R Z5177 u20 20) u127 127),Z2055,Z2055⟩,⟨Z2911,(R Z5640 u114 114),Z2911,Z2911⟩⟩,⟨⟨Z499,Z4227,Z7364,Z499⟩,⟨(R u28 Z1346 28),Z4856,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2232,Z5304,Z2232,Z2232⟩,⟨Z3386,(R Z5787 u127 127),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z720 7),(R Z4424 u100 100),Z7777,(R u7 Z720 7)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z4984,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2411,(R Z5402 u127 127),Z2411,Z2411⟩,⟨Z3632,Z6794,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,Z6963,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1006,Z4623,Z1006,Z1006⟩,⟨(R u117 Z1911 117),(R (R Z5115 u20 20) u100 100),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z2691 u20 20) u60 60),(R Z5545 u114 114),(R (R Z2691 u20 20) u60 60),(R (R Z2691 u20 20) u60 60)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4102,Z7167,(R u80 (R u71 Z362 71) 80)⟩,⟨Z1210,(R Z4778 u114 114),Z1210,Z1210⟩,⟨(R u57 Z2093 57),(R Z5207 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2956 121),(R Z5675 u100 100),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4286,Z7547,(R Z545 u79 79)⟩,⟨(R Z1392 u92 92),Z4880,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2251,(R Z5334 u114 114),Z2251,Z2251⟩,⟨Z3452,(R Z5817 u114 114),Z3452,Z3452⟩⟩,⟨⟨(R u80 (R Z807 u79 79) 80),(R Z4467 u127 127),Z7813,(R u80 (R Z807 u79 79) 80)⟩,⟨(R u65 Z1704 65),(R Z5023 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u110 (R u80 Z2484 80) 110),Z5433,(R u110 (R u80 Z2484 80) 110),(R u110 (R u80 Z2484 80) 110)⟩,⟨Z3670,Z6832,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3735,Z6869,(R u1 Z14 1)⟩,⟨Z882,Z4519,Z7852,Z882⟩,⟨Z1790,(R (R Z5061 u20 20) u100 100),Z1790,Z1790⟩,⟨Z2576,(R Z5458 u114 114),Z2576,Z2576⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3991,Z7017,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R Z4674 u114 114),Z1076,Z1076⟩,⟨(R u7 Z1984 7),(R Z5139 u20 20),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z5597 u100 100) u127 127),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4156 u20 20),Z7258,(R u65 Z428 65)⟩,⟨Z1234,(R Z4807 u114 114),Z1234,Z1234⟩,⟨(R u110 Z2167 110),(R Z5255 u100 100),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R (R u124 (R Z3118 u122 122) 124) u128 128),Z5720,(R (R u124 (R Z3118 u122 122) 124) u128 128),(R (R u124 (R Z3118 u122 122) 124) u128 128)⟩⟩,⟨⟨Z609,Z4334,Z7616,Z609⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z4914 u20 20),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2321 u61 61),Z5364,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3546,Z6717,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,Z6892,(R u65 Z31 65)⟩,⟨(R Z915 u114 114),Z4559,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1824,(R Z5079 u20 20),Z1824,Z1824⟩,⟨Z2642,(R Z5480 u127 127),Z2642,Z2642⟩⟩,⟨⟨Z296,(R Z4028 u114 114),Z7084,Z296⟩,⟨(R u7 Z1135 7),Z4734,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),(R (R Z5159 u20 20) u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u117 Z2864 117),Z5622,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z480,Z4200,Z7278,Z480⟩,⟨Z1288,(R Z4838 u100 100),Z1288,Z1288⟩,⟨Z2214,Z5280,Z2214,Z2214⟩,⟨Z3328,Z5758,Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4375 u100 100),Z7701,(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1579,Z4949,Z1579,Z1579⟩,⟨(R u126 (R u110 Z2390 110) 126),(R Z5384 u114 114),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3595,Z6751,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,Z6914,(R u65 Z66 65)⟩,⟨Z958,Z4594,Z958,Z958⟩,⟨Z1842,(R Z5097 u20 20),Z1842,Z1842⟩,⟨Z2662,(R Z5509 u100 100),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z328 71),Z4079,Z7145,(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R Z4758 u20 20),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2072,(R (R Z5186 u20 20) u127 127),Z2072,Z2072⟩,⟨(R (R Z2926 u118 118) u128 128),(R Z5651 u127 127),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨Z515,Z4255,Z7389,Z515⟩,⟨Z1358,Z4863,Z1358,Z1358⟩,⟨Z2236,Z5316,Z2236,Z2236⟩,⟨Z3413,Z5793,Z3413,Z3413⟩⟩,⟨⟨(R u80 Z795 80),Z4435,Z7787,(R u80 Z795 80)⟩,⟨(R u1 Z1663 1),(R (R Z4996 u100 100) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2427,Z5409,Z2427,Z2427⟩,⟨Z3644,Z6802,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z141,Z3881,Z6974,Z141⟩,⟨Z1015,Z4631,Z1015,Z1015⟩,⟨Z1925,(R Z5119 u20 20),Z1925,Z1925⟩,⟨(R u124 Z2701 124),(R Z5558 u127 127),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4120 u127 127),Z7203,(R u71 Z366 71)⟩,⟨Z1217,Z4789,Z1217,Z1217⟩,⟨(R u121 Z2119 121),Z5213,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),(R Z5682 u100 100),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z555,Z4294,Z7558,Z555⟩,⟨(R u28 Z1400 28),Z4886,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2260,Z5343,Z2260,Z2260⟩,⟨Z3489,(R Z5825 u114 114),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z814 1),(R Z4480 u100 100),Z7818,(R u1 Z814 1)⟩,⟨Z1723,(R Z5030 u114 114),Z1723,Z1723⟩,⟨(R u110 Z2491 110),Z5438,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3690,Z6851,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,Z6876,(R u1 Z18 1)⟩,⟨(R Z888 u20 20),Z4528,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1805,(R Z5065 u20 20),Z1805,Z1805⟩,⟨Z2619,Z5464,Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4006,Z7022,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R Z4683 u114 114),Z1088,Z1088⟩,⟨(R u7 Z1992 7),(R Z5143 u20 20),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2832,(R Z5602 u114 114),Z2832,Z2832⟩⟩,⟨⟨Z440,(R (R Z4167 u20 20) u114 114),Z7263,Z440⟩,⟨(R u57 Z1248 57),Z4813,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u110 Z2180 110),(R Z5262 u114 114),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),Z5729,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z625,Z4343,Z7626,Z625⟩,⟨(R Z1499 u125 125),(R (R Z4920 u20 20) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u110 Z2328 110),Z5368,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3564,Z6723,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z35,Z3784,Z6896,Z35⟩,⟨Z935,(R Z4566 u114 114),Z935,Z935⟩,⟨Z1828,(R Z5083 u20 20),Z1828,Z1828⟩,⟨Z2647,Z5485,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z306 7),Z4039,Z7091,(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),Z4744,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2041,(R Z5165 u20 20),Z2041,Z2041⟩,⟨(R u54 Z2882 54),Z5627,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨Z486,Z4211,Z7286,Z486⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z4843 u100 100) u114 114),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2220,Z5289,Z2220,Z2220⟩,⟨Z3353,(R Z5767 u127 127),Z3353,Z3353⟩⟩,⟨⟨(R u110 (R u80 Z682 80) 110),Z4391,Z7723,(R u110 (R u80 Z682 80) 110)⟩,⟨Z1590,Z4956,Z1590,Z1590⟩,⟨(R u110 Z2396 110),Z5390,(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3610,Z6759,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3833,Z6923,(R u65 Z70 65)⟩,⟨Z967,(R Z4600 u114 114),Z967,Z967⟩,⟨Z1893,(R (R Z5103 u20 20) u100 100),Z1893,Z1893⟩,⟨Z2666,(R Z5515 u114 114),Z2666,Z2666⟩⟩,⟨⟨Z334,Z4086,Z7149,Z334⟩,⟨Z1182,(R (R Z4762 u20 20) u114 114),Z1182,Z1182⟩,⟨(R Z2079 u100 100),Z5197,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z2939 57),(R Z5660 u100 100),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z522,(R Z4267 u100 100),Z7494,Z522⟩,⟨Z1384,Z4869,Z1384,Z1384⟩,⟨Z2240,Z5320,Z2240,Z2240⟩,⟨Z3427,Z5799,Z3427,Z3427⟩⟩,⟨⟨(R u80 Z799 80),(R Z4446 u114 114),Z7799,(R u80 Z799 80)⟩,⟨(R u65 Z1689 65),Z5013,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2452 u79 79) u127 127),Z5421,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3651,Z6811,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3885,Z6978,(R Z164 u20 20)⟩,⟨(R Z1020 u92 92),(R Z4647 u127 127),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1937,(R Z5124 u20 20),Z1937,Z1937⟩,⟨(R u117 Z2758 117),Z5569,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4128 u20 20),Z7212,(R u71 Z370 71)⟩,⟨Z1222,(R Z4793 u114 114),Z1222,Z1222⟩,⟨(R u121 Z2126 121),Z5219,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3030 57),(R Z5690 u100 100),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u28 Z566 28),Z4304,Z7598,(R u28 Z566 28)⟩,⟨(R (R u28 (R Z1418 u20 20) 28) u60 60),(R (R Z4893 u114 114) u127 127),(R (R u28 (R Z1418 u20 20) 28) u60 60),(R (R u28 (R Z1418 u20 20) 28) u60 60)⟩,⟨(R u124 Z2274 124),Z5349,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3500,(R Z5836 u127 127),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z840 65),(R Z4487 u100 100),Z7827,(R u65 Z840 65)⟩,⟨Z1735,Z5039,Z1735,Z1735⟩,⟨Z2507,(R Z5444 u100 100),Z2507,Z2507⟩,⟨Z3708,Z6857,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3757,Z6881,(R u65 Z22 65)⟩,⟨Z901,Z4535,Z901,Z901⟩,⟨(R Z1815 u100 100),(R Z5070 u20 20),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2629,Z5468,Z2629,Z2629⟩⟩,⟨⟨Z270,Z4012,Z7044,Z270⟩,⟨Z1114,(R (R Z4692 u114 114) u127 127),Z1114,Z1114⟩,⟨(R u7 Z1997 7),(R Z5149 u20 20),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2849 u53 53),Z5610,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z456,(R Z4178 u20 20),Z7267,Z456⟩,⟨(R u121 Z1270 121),Z4828,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2196,Z5268,Z2196,Z2196⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z5738 u114 114),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z644,Z4350,Z7639,Z644⟩,⟨Z1560,(R Z4931 u114 114),Z1560,Z1560⟩,⟨Z2339,Z5374,Z2339,Z2339⟩,⟨Z3581,Z6731,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3791,Z6900,(R u1 Z39 1)⟩,⟨(R Z942 u20 20),Z4571,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1832,(R Z5089 u20 20),Z1832,Z1832⟩,⟨Z2652,Z5491,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z316 7),Z4058,Z7103,(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R Z4750 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2048,(R (R Z5171 u20 20) u127 127),Z2048,Z2048⟩,⟨(R u54 Z2890 54),Z5633,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z490,Z4218,Z7291,Z490⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z4851,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2225,(R Z5297 u127 127),Z2225,Z2225⟩,⟨Z3373,(R Z5776 u114 114),Z3373,Z3373⟩⟩,⟨⟨(R u110 (R u80 Z693 80) 110),Z4411,Z7771,(R u110 (R u80 Z693 80) 110)⟩,⟨(R (R Z1604 u79 79) u127 127),Z4963,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2405,(R Z5396 u127 127),Z2405,Z2405⟩,⟨Z3614,Z6763,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3840,Z6929,(R u7 (R u1 Z89 1) 7)⟩,⟨Z999,Z4612,Z999,Z999⟩,⟨(R u117 Z1900 117),(R Z5108 u20 20),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2678,(R Z5529 u100 100),Z2678,Z2678⟩⟩,⟨⟨(R u7 Z340 7),Z4095,Z7158,(R u7 Z340 7)⟩,⟨(R Z1205 u20 20),Z4768,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2083,Z5201,Z2083,Z2083⟩,⟨(R u57 Z2946 57),(R (R Z5671 u100 100) u127 127),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4276,Z7539,(R Z540 u79 79)⟩,⟨(R Z1388 u92 92),(R Z4875 u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2244,(R Z5326 u127 127),Z2244,Z2244⟩,⟨Z3445,(R (R Z5806 u114 114) u127 127),Z3445,Z3445⟩⟩,⟨⟨(R u80 Z803 80),Z4451,Z7808,(R u80 Z803 80)⟩,⟨(R u65 Z1698 65),Z5018,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5426,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3661,Z6816,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3976,Z6988,(R Z189 u100 100)⟩,⟨Z1044,(R Z4652 u114 114),Z1044,Z1044⟩,⟨Z1954,(R (R Z5129 u20 20) u100 100),Z1954,Z1954⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z5578,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4136 u20 20),Z7223,(R u1 Z398 1)⟩,⟨Z1226,Z4799,Z1226,Z1226⟩,⟨Z2151,(R Z5235 u100 100),Z2151,Z2151⟩,⟨(R u57 Z3034 57),(R (R (R Z5697 u100 100) u114 114) u127 127),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u80 Z579 80),Z4318,Z7604,(R u80 Z579 80)⟩,⟨Z1461,(R Z4904 u20 20),Z1461,Z1461⟩,⟨(R u124 Z2287 124),(R Z5354 u100 100),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3506,Z5844,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z849 65),(R Z4494 u100 100),Z7831,(R u65 Z849 65)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5046 u114 114) u127 127),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5448 u100 100) u114 114),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3715,Z6861,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3722,Z6866,(R u1 Z7 1)⟩,⟨Z859,Z4514,Z7845,Z859⟩,⟨Z1787,(R Z5058 u20 20),Z1787,Z1787⟩,⟨(R u54 Z2566 54),Z5455,(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3986,Z7011,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1058 117),(R Z4670 u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1973 u118 118),(R (R Z5135 u20 20) u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 (R u54 Z2786 54) 62),(R (R Z5592 u100 100) u114 114),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4150 u20 20),Z7235,(R u65 Z422 65)⟩,⟨Z1231,Z4804,Z1231,Z1231⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5247 u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3059 121),Z5714,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 Z590 80),Z4327,Z7613,(R u80 Z590 80)⟩,⟨Z1485,(R Z4911 u20 20),Z1485,Z1485⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5360 u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3524,(R (R Z5861 u114 114) u127 127),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,Z6888,(R u65 Z28 65)⟩,⟨(R Z912 u114 114),Z4554,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1821,(R (R Z5076 u20 20) u100 100),Z1821,Z1821⟩,⟨Z2637,(R Z5475 u114 114),Z2637,Z2637⟩⟩,⟨⟨Z293,Z4022,Z7050,Z293⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z4726 u127 127),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2016 71),(R (R Z5156 u20 20) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2855 117),Z5617,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z472,Z4195,Z7274,Z472⟩,⟨(R u121 Z1279 121),Z4833,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,(R Z5276 u127 127),Z2210,Z2210⟩,⟨Z3322,(R Z5751 u127 127),Z3322,Z3322⟩⟩,⟨⟨Z652,(R Z4366 u127 127),Z7678,Z652⟩,⟨Z1574,Z4945,Z1574,Z1574⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z5381 u127 127),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3589,Z6743,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3818,Z6909,(R u65 Z63 65)⟩,⟨Z948,Z4590,Z948,Z948⟩,⟨Z1837,(R Z5094 u20 20),Z1837,Z1837⟩,⟨Z2659,Z5500,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z322 71),Z4071,Z7125,(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R Z4755 u20 20),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2058,(R (R Z5178 u20 20) u114 114),Z2058,Z2058⟩,⟨Z2914,(R (R Z5642 u114 114) u127 127),Z2914,Z2914⟩⟩,⟨⟨Z500,Z4228,Z7366,Z500⟩,⟨(R u28 Z1347 28),Z4859,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2233,(R Z5311 u127 127),Z2233,Z2233⟩,⟨Z3388,Z5789,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z722 7),Z4427,Z7778,(R u7 Z722 7)⟩,⟨(R u80 Z1640 80),(R Z4985 u114 114),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2413,(R Z5403 u114 114),Z2413,Z2413⟩,⟨Z3633,Z6795,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,Z6965,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1008,Z4624,Z1008,Z1008⟩,⟨(R u117 Z1914 117),(R Z5116 u20 20),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2692 u20 20) u60 60),Z5548,(R (R Z2692 u20 20) u60 60),(R (R Z2692 u20 20) u60 60)⟩⟩,⟨⟨(R u71 Z363 71),Z4103,Z7179,(R u71 Z363 71)⟩,⟨Z1212,Z4781,Z1212,Z1212⟩,⟨(R u57 Z2095 57),(R Z5210 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2957 121),(R Z5677 u100 100),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z546,(R Z4290 u114 114),Z7548,Z546⟩,⟨Z1393,(R Z4882 u127 127),Z1393,Z1393⟩,⟨Z2253,(R Z5340 u100 100),Z2253,Z2253⟩,⟨Z3454,Z5818,Z3454,Z3454⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R Z4470 u100 100),Z7814,(R u80 (R Z808 u79 79) 80)⟩,⟨Z1706,Z5024,Z1706,Z1706⟩,⟨Z2485,Z5434,Z2485,Z2485⟩,⟨Z3674,Z6835,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3737,Z6871,(R u1 Z15 1)⟩,⟨Z884,Z4520,Z884,Z884⟩,⟨Z1791,(R Z5062 u20 20),Z1791,Z1791⟩,⟨(R u54 Z2579 54),Z5459,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3994,Z7018,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R Z4675 u114 114),Z1077,Z1077⟩,⟨(R u7 Z1986 7),(R Z5140 u20 20),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z5598,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4162 u20 20),Z7260,(R u65 Z430 65)⟩,⟨Z1235,Z4808,Z1235,Z1235⟩,⟨(R u110 Z2173 110),Z5258,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),Z5722,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z615,Z4339,Z7623,Z615⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z4915 u20 20) u114 114),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u110 Z2323 110),Z5365,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3547,Z6718,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3780,Z6893,(R u65 Z32 65)⟩,⟨(R Z916 u114 114),Z4560,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1825,(R Z5080 u20 20),Z1825,Z1825⟩,⟨Z2643,Z5481,Z2643,Z2643⟩⟩,⟨⟨Z298,Z4030,Z7087,Z298⟩,⟨(R u7 Z1137 7),(R Z4739 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),(R Z5160 u20 20),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2876 u127 127),(R Z5624 u127 127),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z482,Z4203,Z7283,Z482⟩,⟨(R u28 Z1290 28),(R Z4839 u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2215,Z5282,Z2215,Z2215⟩,⟨Z3341,(R Z5760 u127 127),Z3341,Z3341⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4379,Z7705,(R (R Z677 u30 30) u46 46)⟩,⟨Z1580,(R Z4951 u127 127),Z1580,Z1580⟩,⟨(R u126 (R u110 Z2391 110) 126),Z5385,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3596,Z6755,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,Z6916,(R u65 Z67 65)⟩,⟨Z961,Z4595,Z961,Z961⟩,⟨Z1843,(R Z5099 u20 20),Z1843,Z1843⟩,⟨Z2663,Z5511,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z329 71),Z4082,Z7146,(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R Z4759 u20 20),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2076,(R (R Z5191 u20 20) u127 127),Z2076,Z2076⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z5654 u100 100),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z517,Z4259,Z7392,Z517⟩,⟨Z1378,Z4865,Z1378,Z1378⟩,⟨Z2237,Z5317,Z2237,Z2237⟩,⟨Z3422,(R Z5795 u127 127),Z3422,Z3422⟩⟩,⟨⟨(R u80 Z796 80),Z4439,Z7789,(R u80 Z796 80)⟩,⟨(R u1 Z1666 1),(R Z4997 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2449 u79 79),(R Z5411 u127 127),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3645,Z6803,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z156,Z3882,Z6975,Z156⟩,⟨(R Z1017 u92 92),Z4639,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u54 Z1927 54),(R Z5120 u20 20),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u124 Z2710 124),(R Z5560 u114 114),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4123 u20 20),Z7204,(R u71 Z367 71)⟩,⟨Z1219,Z4790,Z1219,Z1219⟩,⟨(R u121 Z2121 121),Z5214,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5684 u100 100),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u28 Z556 28),Z4296,Z7561,(R u28 Z556 28)⟩,⟨(R u28 Z1406 28),(R Z4888 u127 127),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2264,Z5345,Z2264,Z2264⟩,⟨Z3491,(R (R Z5827 u114 114) u127 127),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z817 1),(R Z4482 u100 100),Z7823,(R u1 Z817 1)⟩,⟨Z1724,Z5031,Z1724,Z1724⟩,⟨(R u110 (R u80 Z2493 80) 110),Z5440,(R u110 (R u80 Z2493 80) 110),(R u110 (R u80 Z2493 80) 110)⟩,⟨Z3691,Z6852,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3754,Z6878,(R u65 Z19 65)⟩,⟨Z891,(R Z4530 u114 114),Z891,Z891⟩,⟨Z1808,(R Z5066 u20 20),Z1808,Z1808⟩,⟨Z2620,Z5465,Z2620,Z2620⟩⟩,⟨⟨Z247,Z4007,Z7026,Z247⟩,⟨(R u54 Z1095 54),(R Z4684 u114 114),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u7 Z1993 7),(R Z5145 u20 20),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2833,Z5605,Z2833,Z2833⟩⟩,⟨⟨Z450,(R (R Z4168 u20 20) u114 114),Z7264,Z450⟩,⟨(R u57 Z1251 57),Z4819,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2186 u122 122),Z5263,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3231,(R Z5732 u114 114),Z3231,Z3231⟩⟩,⟨⟨Z631,(R Z4346 u114 114),Z7627,Z631⟩,⟨Z1553,Z4921,Z1553,Z1553⟩,⟨(R u110 Z2330 110),Z5370,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3568,Z6725,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3786,Z6897,(R u1 Z36 1)⟩,⟨(R Z938 u20 20),(R Z4567 u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1829,(R Z5085 u20 20),Z1829,Z1829⟩,⟨Z2648,(R Z5487 u127 127),Z2648,Z2648⟩⟩,⟨⟨(R u7 Z308 7),(R Z4046 u127 127),Z7092,(R u7 Z308 7)⟩,⟨(R u7 Z1145 7),(R Z4745 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2042,(R (R Z5166 u20 20) u114 114),Z2042,Z2042⟩,⟨Z2884,Z5629,Z2884,Z2884⟩⟩,⟨⟨Z487,Z4212,Z7287,Z487⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z4844 u100 100),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2222,(R Z5291 u127 127),Z2222,Z2222⟩,⟨Z3355,(R Z5768 u114 114),Z3355,Z3355⟩⟩,⟨⟨(R u110 Z687 110),(R Z4399 u114 114),Z7724,(R u110 Z687 110)⟩,⟨(R Z1600 u79 79),Z4959,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2401,(R Z5391 u114 114),Z2401,Z2401⟩,⟨Z3611,Z6760,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,Z6925,(R u65 Z71 65)⟩,⟨Z968,Z4602,Z968,Z968⟩,⟨(R Z1894 u53 53),(R Z5105 u20 20),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2667,Z5516,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z335 7),Z4087,Z7153,(R u7 Z335 7)⟩,⟨Z1197,(R Z4763 u20 20),Z1197,Z1197⟩,⟨Z2080,Z5198,Z2080,Z2080⟩,⟨(R u57 Z2940 57),(R (R Z5662 u100 100) u127 127),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z523,Z4271,Z7508,Z523⟩,⟨Z1385,(R Z4870 u114 114),Z1385,Z1385⟩,⟨Z2241,(R Z5321 u114 114),Z2241,Z2241⟩,⟨Z3428,(R Z5801 u127 127),Z3428,Z3428⟩⟩,⟨⟨(R u80 Z800 80),(R Z4447 u114 114),Z7800,(R u80 Z800 80)⟩,⟨(R u65 Z1692 65),Z5014,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2453 u79 79) u127 127),Z5422,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3653,Z6813,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z3927 u100 100),Z6979,(R Z165 u20 20)⟩,⟨(R Z1021 u92 92),(R Z4648 u127 127),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R Z1946 u46 46),(R (R Z5126 u20 20) u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2761 117),(R Z5572 u114 114),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z387,(R Z4130 u20 20),Z7218,Z387⟩,⟨Z1223,Z4794,Z1223,Z1223⟩,⟨(R u121 Z2128 121),(R Z5221 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3031 57),(R (R Z5692 u100 100) u127 127),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u80 Z573 80),(R Z4310 u127 127),Z7601,(R u80 Z573 80)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u60 60),Z4895,(R (R u28 (R Z1419 u20 20) 28) u60 60),(R (R u28 (R Z1419 u20 20) 28) u60 60)⟩,⟨(R u124 Z2278 124),(R Z5351 u127 127),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3501,(R Z5838 u114 114),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z843 65),(R Z4488 u100 100),Z7828,(R u65 Z843 65)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5041 u127 127),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u57 Z2509 57),(R Z5445 u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3710,Z6858,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,Z6882,(R u65 Z23 65)⟩,⟨Z902,Z4541,Z902,Z902⟩,⟨(R Z1816 u100 100),(R (R Z5072 u20 20) u127 127),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2632,Z5470,Z2632,Z2632⟩⟩,⟨⟨Z287,Z4014,Z7045,Z287⟩,⟨(R Z1123 u94 94),Z4698,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2007 71),(R Z5150 u20 20),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2850,(R Z5611 u114 114),Z2850,Z2850⟩⟩,⟨⟨Z459,(R Z4180 u20 20),Z7268,Z459⟩,⟨(R u121 Z1271 121),Z4829,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,Z5269,Z2198,Z2198⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z5740 u114 114),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z646 u79 79),Z4351,Z7656,(R Z646 u79 79)⟩,⟨Z1563,Z4934,Z1563,Z1563⟩,⟨(R Z2347 u125 125),Z5375,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3582,Z6735,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,Z6903,(R u1 Z41 1)⟩,⟨Z943,Z4578,Z943,Z943⟩,⟨Z1833,(R (R Z5090 u20 20) u100 100),Z1833,Z1833⟩,⟨Z2655,(R Z5493 u127 127),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z317 7),Z4059,Z7106,(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R Z4751 u20 20),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2052,(R (R Z5172 u20 20) u114 114),Z2052,Z2052⟩,⟨(R u54 Z2894 54),Z5635,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨Z491,Z4220,Z7292,Z491⟩,⟨Z1341,Z4852,Z1341,Z1341⟩,⟨Z2226,(R Z5298 u114 114),Z2226,Z2226⟩,⟨Z3382,(R (R Z5778 u114 114) u127 127),Z3382,Z3382⟩⟩,⟨⟨(R u110 Z696 110),Z4412,Z7772,(R u110 Z696 110)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z4965 u127 127),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2406,(R Z5397 u114 114),Z2406,Z2406⟩,⟨Z3615,Z6766,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3841,Z6931,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1000,(R Z4618 u127 127),Z1000,Z1000⟩,⟨(R u117 Z1903 117),(R (R Z5109 u20 20) u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2688 u20 20) u60 60),(R (R Z5531 u100 100) u127 127),(R (R Z2688 u20 20) u60 60),(R (R Z2688 u20 20) u60 60)⟩⟩,⟨⟨(R u7 Z341 7),Z4096,Z7163,(R u7 Z341 7)⟩,⟨Z1206,Z4771,Z1206,Z1206⟩,⟨(R u57 Z2086 57),(R Z5202 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2947 57),(R Z5672 u100 100),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4278,Z7541,(R Z541 u79 79)⟩,⟨(R Z1389 u92 92),Z4876,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2246,(R Z5328 u100 100),Z2246,Z2246⟩,⟨Z3446,Z5808,Z3446,Z3446⟩⟩,⟨⟨(R u80 Z804 80),Z4458,Z7809,(R u80 Z804 80)⟩,⟨(R u65 Z1700 65),(R Z5020 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z5428,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3663,Z6818,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z3978 u20 20),Z7002,(R Z190 u100 100)⟩,⟨(R Z1046 u53 53),Z4654,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u110 Z1955 110),(R (R Z5130 u20 20) u100 100),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z5580 u127 127),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z410,(R Z4138 u20 20),Z7224,Z410⟩,⟨Z1227,Z4800,Z1227,Z1227⟩,⟨(R (R Z2157 u46 46) u58 58),Z5236,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u124 (R u121 Z3046 121) 124),(R Z5699 u100 100),(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨Z581,Z4319,Z7605,Z581⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z4905 u20 20),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2290 u100 100),(R Z5355 u100 100),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3517,(R Z5846 u127 127),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z851 65),(R Z4495 u100 100),Z7834,(R u65 Z851 65)⟩,⟨(R Z1763 u114 114),Z5048,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u121 Z2547 121),(R Z5449 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3716,Z6862,Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39411 ok39411)
