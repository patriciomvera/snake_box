import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s26212 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008900883859898412) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 8855355984270085161004) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898132620) (lf 7453232278088559411208) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941739) (lf 8781532975879558823974) (lf 1941739) (lf 1941739))) (node (node (lf 42334217707533) (lf 117657073008712) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304007577765) (lf 136355549446256) (lf 130304007577765) (lf 130304007577765)) (node (lf 972894631594852500) (lf 7453151215494289850380) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1040503) (lf 8560289163674697580624) (lf 1040503) (lf 1040503))) (node (node (lf 1243008891726479364) (lf 131949851967499) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 94905178124557991190806554) (lf 1080992560946430024) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843421) (lf 7305631310497920057364) (lf 1843421) (lf 1843421)) (lf 3391789)) (node (node (lf 121506840682651) (lf 136353670168660) (lf 121506840682651) (lf 121506840682651)) (node (lf 1035941177349128326) (lf 936845487771353136) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61029942616135) (lf 7453340374375221149722) (lf 61029942616135) (lf 61029942616135)) (lf 3441009))) (node (node (node (lf 1204363) (lf 117659824873558) (lf 1204363) (lf 1204363)) (node (lf 126455515504774) (lf 116561118920788) (lf 126455515504774) (lf 126455515504774)) (node (lf 13893198023) (lf 7305703361494888349704) (lf 13893198023) (lf 13893198023)) (node (lf 132507192090855) (lf 8781695105466144456742) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1302673) (lf 1008918476045942860) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 123158187999304) (lf 7449468967) (lf 7449468967)) (node (lf 119311441649815) (lf 7305604284502109274124) (lf 119311441649815) (lf 119311441649815)) (lf 1007675)) (node (node (lf 6641530511650192507012) (lf 954857689203769388) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115691405471) (lf 8634085149367948017748) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025162959) (lf 8560009908611962896406) (lf 123710025162959) (lf 123710025162959)) (lf 3260743)) (node (node (lf 6375596059) (lf 918833290499686428) (lf 6375596059) (lf 6375596059)) (node (lf 44535120437257) (lf 8781280757807751200776) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143526599) (lf 6494001601647080685604) (lf 131407143526599) (lf 131407143526599)) (lf 3506557))) (node (node (node (lf 13221568645) (lf 105565598990347) (lf 13221568645) (lf 13221568645)) (node (lf 7046832137) (lf 12080627784) (lf 7046832137) (lf 7046832137)) (node (lf 132506252353743) (lf 7969876220142187741192) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510992432) (lf 7969930285327948841008) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288473613) (lf 1035945568885194763) (lf 3288473613) (lf 3288473613)) (node (lf 106114751766673) (lf 136353804714070) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106603593) (lf 7674593209172499939340) (lf 48934106603593) (lf 48934106603593)) (lf 3178761)) (node (node (lf 88520954929301) (lf 16644472984) (lf 88520954929301) (lf 88520954929301)) (node (lf 5033746499) (lf 1117021365884239974) (lf 5033746499) (lf 5033746499)) (node (lf 123709890961569) (lf 7969849206241004863510) (lf 123709890961569) (lf 123709890961569)) (lf 3342673)) (node (node (lf 10625756950164884652048) (lf 1053928081825792028) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13758980291) (lf 8559964864919107715080) (lf 13758980291) (lf 13758980291)) (node (lf 7584161865) (lf 8560145024297365651492) (lf 7584161865) (lf 7584161865)) (lf 12886147083))) (node (node (node (lf 9740205138888510980100) (lf 123158187999243) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417261) (lf 1053959972629332054) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 8781587002582412951560) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 8560181070686570725444) (lf 958563) (lf 958563))) (node (node (lf 14027071633) (lf 1053968763756265483) (lf 14027071633) (lf 14027071633)) (node (lf 99517816152213) (lf 1053958868151468104) (lf 99517816152213) (lf 99517816152213)) (node (lf 1117015867454570648) (lf 7674728317161321299980) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3227927)) (node (node (lf 85231410240267290920763402) (lf 123155503644744) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14295802051) (lf 936825696159399948) (lf 14295802051) (lf 14295802051)) (node (lf 15504007331) (lf 7305631313796454940698) (lf 15504007331) (lf 15504007331)) (lf 3490145)) (node (node (lf 7084274890716363292816) (lf 105564659580972) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12249124497688531386380) (lf 6125057697579801018376) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 131407411962027) (lf 7453277330577507614758) (lf 131407411962027) (lf 131407411962027)) (lf 918820095219302428)))) (node (node (node (node (lf 548875) (lf 1080958477897957420) (lf 548875) (lf 548875)) (node (lf 99517413499013) (lf 1117015864433705004) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436465227) (lf 8560036922513145774088) (lf 5436465227) (lf 5436465227)) (node (lf 16175177933) (lf 8191246172719034187814) (lf 16175177933) (lf 16175177933))) (node (node (lf 81000834017446539126980612) (lf 126452897726536) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693907620) (lf 963875885856505914) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232775721031) (lf 8559955859918876213260) (lf 52232775721031) (lf 52232775721031)) (lf 16712130791)) (node (node (lf 99516339626131) (lf 85772108103708) (lf 99516339626131) (lf 99516339626131)) (node (lf 102816351084699) (lf 131949851967560) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305045) (lf 7305658332095684329492) (lf 15101305045) (lf 15101305045)) (lf 3359035)) (node (node (lf 720662262378037388) (lf 1053965468308422752) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 44535120453701) (lf 5460866824533992112136) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118798918) (lf 8191291202118238208026) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359091))) (node (node (node (lf 1597587) (lf 126455917895782) (lf 1597587) (lf 1597587)) (node (lf 401447) (lf 128655746826346) (lf 401447) (lf 401447)) (node (lf 16040714439) (lf 8560081958509419560968) (lf 16040714439) (lf 16040714439)) (node (lf 131407411994831) (lf 8560262121186212380714) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1433739) (lf 136353133158476) (lf 1433739) (lf 1433739)) (node (lf 12819243183) (lf 12885934152) (lf 12819243183) (lf 12819243183)) (node (lf 135804653068487) (lf 8781343810401557757964) (lf 135804653068487) (lf 135804653068487)) (lf 892989)) (node (node (lf 7822230220957885309060) (lf 136350985814060) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 864796144299262110) (lf 1117021364676280404) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1008928926440472734) (lf 6494001593950499291158) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3457353)) (node (node (lf 10805829787) (lf 1035926880811532316) (lf 10805829787) (lf 10805829787)) (node (lf 57730333810761) (lf 7231790284410349322248) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407143297191) (lf 7453232293481722200100) (lf 131407143297191) (lf 131407143297191)) (lf 3408255))) (node (node (node (lf 11074183301) (lf 1035930178205564986) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532267570048622602) (lf 1080976072835465292) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1008921229322190992) (lf 7453376393276635529224) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 132507192074417) (lf 8560289146082511536176) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5435957257) (lf 136353804279894) (lf 5435957257) (lf 5435957257)) (node (lf 1080969475564880044) (lf 136354475802720) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 136903762043093) (lf 8781397853597086302220) (lf 136903762043093) (lf 136903762043093)) (lf 3326217)) (node (node (lf 119307817394327) (lf 136351925338170) (lf 119307817394327) (lf 119307817394327)) (node (lf 15235326147) (lf 1080992561886003306) (lf 15235326147) (lf 15235326147)) (node (lf 1013431976714764448) (lf 7305793441184017317910) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3473749)) (node (node (lf 123705863954589) (lf 837768498280611884) (lf 123705863954589) (lf 123705863954589)) (node (lf 129206509461699) (lf 6125012661583527231496) (lf 129206509461699) (lf 129206509461699)) (node (lf 16712081641) (lf 7969930278730879074340) (lf 16712081641) (lf 16712081641)) (lf 123155503964256))) (node (node (node (lf 83572078723204) (lf 128655746220043) (lf 83572078723204) (lf 83572078723204)) (node (lf 26941055082509) (lf 1035951071677956192) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 8560289124092278980616) (lf 48933972254741) (lf 48933972254741)) (node (lf 111830139851395718072385586) (lf 8560262135479863541828) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812111379) (lf 1080990363735162982) (lf 1812111379) (lf 1812111379)) (node (lf 12148048020) (lf 1008923970718318664) (lf 12148048020) (lf 12148048020)) (node (lf 14832787659) (lf 8781650055176219508748) (lf 14832787659) (lf 14832787659)) (lf 3326235)) (node (node (lf 12550627475) (lf 16644243528) (lf 12550627475) (lf 12550627475)) (node (lf 14295801989) (lf 1071933684980760588) (lf 14295801989) (lf 14295801989)) (node (lf 15638225061) (lf 7010510430214329516058) (lf 15638225061) (lf 15638225061)) (lf 3408231)) (node (node (lf 8265006124671490523280) (lf 136352328155180) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 121510062301387) (lf 7305649318299359805448) (lf 121510062301387) (lf 121510062301387)) (node (lf 1071986469458690218) (lf 8560081975002093977638) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 1035913683047514123)))) (node (node (node (node (lf 1138821) (lf 12886376583) (lf 1138821) (lf 1138821)) (node (lf 810742502000967812) (lf 105565599989818) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5302214727) (lf 7231889363602151653384) (lf 5302214727) (lf 5302214727)) (node (lf 15906480301) (lf 7969930279830390702118) (lf 15906480301) (lf 15906480301))) (node (node (lf 6346382602072256233604) (lf 131950455947336) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 1053944574500208698) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151126) (lf 8781325796003048243212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136905775456473)) (node (node (lf 117108525703317) (lf 1035913686403563548) (lf 117108525703317) (lf 117108525703317)) (node (lf 102816283967642) (lf 8634112166567665778764) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832803997) (lf 8560081965106489327636) (lf 14832803997) (lf 14832803997)) (lf 3522875)) (node (node (lf 990879889489035404) (lf 136355146563690) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 48933703852103) (lf 6124949611188743929864) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108608643271) (lf 7010510433512864399392) (lf 128108608643271) (lf 128108608643271)) (lf 3449251))) (node (node (node (lf 2483101701) (lf 128654941184106) (lf 2483101701) (lf 2483101701)) (node (lf 401445) (lf 112162266251336) (lf 401445) (lf 401445)) (node (lf 53331750395977) (lf 7453340364479616499720) (lf 53331750395977) (lf 53331750395977)) (node (lf 8855513644349823500462) (lf 8191210149419573297200) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1695879) (lf 1008922874092453972) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 963886881375436884) (lf 16040452267) (lf 16040452267)) (node (lf 9076798002144061571270) (lf 7231844329804901122060) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 69826438225983)) (node (node (lf 87421443301523) (lf 12080840776) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115624206496) (lf 1117015867252277334) (lf 106115624206496) (lf 106115624206496)) (node (lf 1585320401457315920) (lf 8191102048734865047574) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375437)) (node (node (lf 10671579287) (lf 864793393505976348) (lf 10671579287) (lf 10671579287)) (node (lf 99135754527527676485877828) (lf 6051207670890045292552) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8781695141208057757862) (lf 8560036937906308562980) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3539327))) (node (node (node (lf 188423) (lf 12886007880) (lf 188423) (lf 188423)) (node (lf 129205167038635) (lf 1008922876843917396) (lf 129205167038635) (lf 129205167038635)) (node (lf 1728595) (lf 8560181037701221892104) (lf 1728595) (lf 1728595)) (node (lf 132507057660081) (lf 7674737351848366751806) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9731940489) (lf 1035951066443415563) (lf 9731940489) (lf 9731940489)) (node (lf 1080969475564863632) (lf 136355146891370) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 136903762043033) (lf 7674611223571009454092) (lf 136903762043033) (lf 136903762043033)) (lf 3260685)) (node (node (lf 119307280490633) (lf 123158188458080) (lf 119307280490633) (lf 119307280490633)) (node (lf 14161633475) (lf 1044909888193232904) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 8560199059796312801302) (lf 1859683) (lf 1859683)) (lf 3424599)) (node (node (lf 106113677893785) (lf 963869287847215148) (lf 106113677893785) (lf 106113677893785)) (node (lf 1679437) (lf 8559982879317617229832) (lf 1679437) (lf 1679437)) (node (lf 109412288176133265261609034) (lf 6494019617145101828134) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 131951596986480))) (node (node (node (lf 106507) (lf 16644571147) (lf 106507) (lf 106507)) (node (lf 90673421238057828838834188) (lf 123157382938720) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12544308436063486509076) (lf 5903624713299868942348) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1859795) (lf 7969930297422576746566) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 126452897923174) (lf 12013707411) (lf 12013707411)) (node (lf 319511) (lf 1035951066443415624) (lf 319511) (lf 319511)) (node (lf 14967005339) (lf 7010456383720266088468) (lf 14967005339) (lf 14967005339)) (lf 3522845)) (node (node (lf 18143888236557) (lf 1008918476918358092) (lf 18143888236557) (lf 18143888236557)) (node (lf 98530627489893313900199942) (lf 792723702222815268) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15637979301) (lf 8191102050933888303130) (lf 15637979301) (lf 15637979301)) (lf 3391851)) (node (node (lf 11476967587) (lf 963864884029227052) (lf 11476967587) (lf 11476967587)) (node (lf 112713566560397) (lf 8191093033839028895752) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 7674701309857208188966) (lf 1941613) (lf 1941613)) (lf 837764098019508268)))) (node (node (node (node (lf 1138823) (lf 12080734280) (lf 1138823) (lf 1138823)) (node (lf 127005338427555) (lf 1080966177230815290) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027448523) (lf 8560054936911655288840) (lf 14027448523) (lf 14027448523)) (node (lf 69826572574823) (lf 8191327237512327004198) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7527046286980775231620) (lf 9060728904) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3154468903) (lf 1053944575842664506) (lf 3154468903) (lf 3154468903)) (node (lf 122610110881991) (lf 6272586616372495335436) (lf 122610110881991) (lf 122610110881991)) (lf 136905708339416)) (node (node (lf 99516339626117) (lf 98967590469676) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094009373) (lf 1117024662674341964) (lf 4094009373) (lf 4094009373)) (node (lf 69825364418639) (lf 7010456384819777716246) (lf 69825364418639) (lf 69825364418639)) (lf 3195205)) (node (node (lf 4228128799) (lf 774704902646890524) (lf 4228128799) (lf 4228128799)) (node (lf 48933166964745) (lf 7305541231908302716936) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407277777063) (lf 8560081971703559094304) (lf 131407277777063) (lf 131407277777063)) (lf 3391869))) (node (node (node (lf 4630618117) (lf 16644472843) (lf 4630618117) (lf 4630618117)) (node (lf 860197) (lf 126455917625416) (lf 860197) (lf 860197)) (node (lf 101553310987325458780586000) (lf 8781505937789120135176) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1974385) (lf 7969876242132420296752) (lf 1974385) (lf 1974385))) (node (node (lf 7600842271574581133446) (lf 136353670062164) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450033) (lf 136353670496340) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061472918) (lf 7969732107153134878732) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14093884496544365527102)) (node (node (lf 7895918115861830975622) (lf 123157383151712) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953452704) (lf 136353804173398) (lf 12953452704) (lf 12953452704)) (node (lf 123710025212121) (lf 7969759134248457289750) (lf 123710025212121) (lf 123710025212121)) (lf 3490125)) (node (node (lf 14966579351) (lf 954868684588482588) (lf 14966579351) (lf 14966579351)) (node (lf 99740291179273090748661770) (lf 7305586267904576503816) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1908841) (lf 8560081973902582349860) (lf 1908841) (lf 1908841)) (lf 12080840843))) (node (node (node (lf 1237127) (lf 116561118584916) (lf 1237127) (lf 1237127)) (node (lf 8633859947400709554314) (lf 136353670398036) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916739) (lf 8560199052099731406856) (lf 14295916739) (lf 14295916739)) (node (lf 1085498367919390896) (lf 8560226103384309628990) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10805715081) (lf 136354475335776) (lf 10805715081) (lf 10805715081)) (node (lf 12148170899) (lf 1035940071326974024) (lf 12148170899) (lf 12148170899)) (node (lf 136904298930329) (lf 8560081960708442816524) (lf 136904298930329) (lf 136904298930329)) (lf 3260687)) (node (node (lf 972861642219094152) (lf 12886147198) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 46734412161093) (lf 765688910319009804) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859779) (lf 6125039693076896153626) (lf 1859779) (lf 1859779)) (lf 3375457)) (node (node (lf 123708011454621) (lf 98967590256684) (lf 123708011454621) (lf 123708011454621)) (node (lf 42336231399437) (lf 7305631303900850290696) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176132714901618730) (lf 8781415882289246978086) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 774704907143184412))) (node (node (node (lf 1155211) (lf 112159246352456) (lf 1155211) (lf 1155211)) (node (lf 130304007577771) (lf 126455917822054) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311307415701) (lf 6493920523659648335884) (lf 119311307415701) (lf 119311307415701)) (node (lf 958549) (lf 8560289158177139441734) (lf 958549) (lf 958549))) (node (node (lf 14161207443) (lf 128652189614186) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 1053968763756265544) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060556353690) (lf 6051252713483388846100) (lf 122060556353690) (lf 122060556353690)) (lf 3277089)) (node (node (lf 33537050976269) (lf 136353133297740) (lf 33537050976269) (lf 33537050976269)) (node (lf 118211393151171) (lf 1044926380867649574) (lf 118211393151171) (lf 118211393151171)) (node (lf 127558517031076) (lf 8191120065332397817882) (lf 127558517031076) (lf 127558517031076)) (lf 3285391)) (node (node (lf 12013854883) (lf 1080958476085690412) (lf 12013854883) (lf 12013854883)) (node (lf 121509793800333) (lf 6494001586253917896712) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194637) (lf 8781505954281794551846) (lf 7584194637) (lf 7584194637)) (lf 94567328710700))))) (node (node (node (node (node (lf 155653) (lf 1035922479140667403) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 1117004869317263404) (lf 99517413499043) (lf 99517413499043)) (node (lf 8707854107422429315212) (lf 7674593206973476683784) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726093) (lf 7453376409769309945894) (lf 15906726093) (lf 15906726093))) (node (node (lf 42334217805837) (lf 123154362794056) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577741) (lf 131953475960944) (lf 130304007577741) (lf 130304007577741)) (node (lf 990909030104334484) (lf 7674512144379207122956) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986798679) (lf 8781650092559614853200) (lf 7986798679) (lf 7986798679))) (node (node (lf 86321931657363) (lf 16644137086) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015911276715) (lf 136355146186824) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810645) (lf 7969714097152671875092) (lf 1810645) (lf 1810645)) (lf 3457325)) (node (node (lf 88521223348365) (lf 1008923974476496982) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035945575395639430) (lf 936856482887630916) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 61029942616103) (lf 7674701303260138422298) (lf 61029942616103) (lf 61029942616103)) (lf 3457393))) (node (node (node (lf 1335435) (lf 117659824472075) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 117660630548566) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972619) (lf 7453277314084833198088) (lf 14966972619) (lf 14966972619)) (node (lf 132507192090831) (lf 7969786166841337839658) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1433745) (lf 1035940071326973963) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 126456722931784) (lf 7449600047) (lf 7449600047)) (node (lf 135804250415255) (lf 7453178237092054122508) (lf 135804250415255) (lf 135804250415255)) (lf 1007725)) (node (node (lf 7822122132367603810436) (lf 963864888458526764) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 864796144299262110) (lf 1117015867118059604) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025162911) (lf 6125057705276382412822) (lf 123710025162911) (lf 123710025162911)) (lf 3293511)) (node (node (lf 4228112407) (lf 954862087518715932) (lf 4228112407) (lf 4228112407)) (node (lf 57730333745221) (lf 5682263782215928414216) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407143526567) (lf 7010510435711887654948) (lf 131407143526567) (lf 131407143526567)) (lf 3539325))) (node (node (node (lf 10000375941) (lf 105565599653946) (lf 10000375941) (lf 10000375941)) (node (lf 860169) (lf 963882482523619404) (lf 860169) (lf 860169)) (node (lf 132506252353741) (lf 8191237149027105013768) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488242360368) (lf 8560226095687728234544) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5435957261) (lf 1053959969877868630) (lf 5435957261) (lf 5435957261)) (node (lf 132504104607917) (lf 117660630106198) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287348809) (lf 7969741114352389636108) (lf 53332287348809) (lf 53332287348809)) (lf 3211529)) (node (node (lf 84122774184073) (lf 12080840830) (lf 84122774184073) (lf 84122774184073)) (node (lf 13356277955) (lf 1117024664419172454) (lf 13356277955) (lf 13356277955)) (node (lf 123709890896033) (lf 8191210135125922136086) (lf 123709890896033) (lf 123709890896033)) (lf 3375445)) (node (node (lf 1297089471455674384) (lf 136349911416860) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 129206375243971) (lf 8781325793804024987656) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175145191) (lf 7674737337554715590692) (lf 16175145191) (lf 16175145191)) (lf 10201653320))) (node (node (node (lf 684626317392527492) (lf 126456723202150) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941055131685) (lf 1080981570393604182) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728707) (lf 8191327221019652587528) (lf 1728707) (lf 1728707)) (node (lf 958515) (lf 7969903274725300846660) (lf 958515) (lf 958515))) (node (node (lf 14027202705) (lf 1053968765970890854) (lf 14027202705) (lf 14027202705)) (node (lf 12148162724) (lf 1080980466318344264) (lf 12148162724) (lf 12148162724)) (node (lf 1117015867454554264) (lf 7969876222341210996748) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3277079)) (node (node (lf 10404098780955983101962) (lf 126454038577224) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 14295867589) (lf 936825696562053132) (lf 14295867589) (lf 14295867589)) (node (lf 15772442819) (lf 7969714100451206758426) (lf 15772442819) (lf 15772442819)) (lf 3514795)) (node (node (lf 8264866511433774596240) (lf 954868685662224428) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12249124496039062568972) (lf 6272631650169745866760) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 131407411765419) (lf 7674638259462424887334) (lf 131407411765419) (lf 131407411765419)) (lf 954848892238331932)))) (node (node (node (node (lf 548883) (lf 136350985707564) (lf 548883) (lf 548883)) (node (lf 12148121765) (lf 8855491092258906521644) (lf 12148121765) (lf 12148121765)) (node (lf 5436465223) (lf 8781397851398063046664) (lf 5436465223) (lf 5436465223)) (node (lf 16175177901) (lf 8560181054193896308774) (lf 16175177901) (lf 16175177901))) (node (node (lf 112709673787525) (lf 126450682888203) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062946280693907596) (lf 1008911882130292794) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48934106488855) (lf 8781316788803793485836) (lf 48934106488855) (lf 48934106488855)) (lf 16712130775)) (node (node (lf 117110136283283) (lf 918820096091717660) (lf 117110136283283) (lf 117110136283283)) (node (lf 104466155454634) (lf 16644030536) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101305037) (lf 7674593213570546450452) (lf 15101305037) (lf 15101305037)) (lf 3391803)) (node (node (lf 990879889489084564) (lf 1080987066072694880) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 48933166964805) (lf 5682227753418909384712) (lf 48933166964805) (lf 48933166964805)) (node (lf 108203214782563847118798886) (lf 8781650062872800903194) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391859))) (node (node (node (lf 1597603) (lf 126455917625355) (lf 1597603) (lf 1597603)) (node (lf 7046832167) (lf 131954281709680) (lf 7046832167) (lf 7046832167)) (node (lf 16040845519) (lf 8781442887394336833544) (lf 16040845519) (lf 16040845519)) (node (lf 131407411994799) (lf 7231979457584931782704) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1695883) (lf 136353133191244) (lf 1695883) (lf 1695883)) (node (lf 16040468655) (lf 954875284074168396) (lf 16040468655) (lf 16040468655)) (node (lf 122609976533143) (lf 6051252709085342334988) (lf 122609976533143) (lf 122609976533143)) (lf 1711434936395595836)) (node (node (lf 1237015) (lf 94568201568300) (lf 1237015) (lf 1237015)) (node (lf 105565935485086) (lf 1053958869493825620) (lf 105565935485086) (lf 105565935485086)) (node (lf 1843297) (lf 7010510428015306260502) (lf 1843297) (lf 1843297)) (lf 3195211)) (node (node (lf 10805829783) (lf 1080962877085319196) (lf 10805829783) (lf 10805829783)) (node (lf 48933703852041) (lf 7305577260705321746440) (lf 48933703852041) (lf 48933703852041)) (node (lf 135805189808295) (lf 7674593222366639472676) (lf 135805189808295) (lf 135805189808295)) (lf 3441023))) (node (node (node (lf 13221666949) (lf 1053944576715079738) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 136353133527116) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1080978823360118928) (lf 7674737322161552801800) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507191877809) (lf 8781695110963702595632) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288604689) (lf 117656804900950) (lf 3288604689) (lf 3288604689)) (node (lf 1080961229026328720) (lf 1080990367291932774) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441764505) (lf 7010528436916257636364) (lf 119311441764505) (lf 119311441764505)) (lf 3178765)) (node (node (lf 119307280507017) (lf 12886147144) (lf 119307280507017) (lf 119307280507017)) (node (lf 13624729795) (lf 136355146350698) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714698912) (lf 7674728322658879438870) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3490133)) (node (node (lf 106113677910169) (lf 105565197271084) (lf 106113677910169) (lf 106113677910169)) (node (lf 15772278987) (lf 7010456377123196321800) (lf 15772278987) (lf 15772278987)) (node (lf 136355549880550) (lf 8781623046772594769956) (lf 136355549880550) (lf 136355549880550)) (lf 126454038847590))) (node (node (node (lf 83572548509830) (lf 131954281341040) (lf 83572548509830) (lf 83572548509830)) (node (lf 90673421238059478307651620) (lf 1053965470187470944) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12544308436063486623812) (lf 8781695088973470040072) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023651) (lf 7674755370644922777670) (lf 2023651) (lf 2023651))) (node (node (lf 1812127763) (lf 136354877988966) (lf 1812127763) (lf 1812127763)) (node (lf 516147) (lf 1053959967663112264) (lf 516147) (lf 516147)) (node (lf 14832787611) (lf 6272568606372032331796) (lf 14832787611) (lf 14832787611)) (lf 3375389)) (node (node (lf 6862900449933387776138) (lf 10201579592) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 954875284410613892) (lf 855765300913094676) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906660517) (lf 7305658335394219212826) (lf 15906660517) (lf 15906660517)) (lf 3424615)) (node (node (lf 1335331) (lf 105564660023340) (lf 1335331) (lf 1335331)) (node (lf 130306155323595) (lf 7453223270889304653832) (lf 130306155323595) (lf 130306155323595)) (node (lf 1071986469458493610) (lf 8781442903887011250214) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 1053928084040663068)))) (node (node (node (node (lf 1204357) (lf 12886376459) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 963872586918969402) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 7305676339897124077576) (lf 6375989323) (lf 6375989323)) (node (lf 1957999) (lf 8191291208715307974694) (lf 1957999) (lf 1957999))) (node (node (lf 7526974222789667537028) (lf 131950724382792) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 1080966172667084858) (lf 3288719403) (lf 3288719403)) (node (lf 122610110882003) (lf 5903651734897633214476) (lf 122610110882003) (lf 122610110882003)) (lf 136905708339416)) (node (node (lf 99516071190661) (lf 1080949682677350428) (lf 99516071190661) (lf 99516071190661)) (node (lf 855786745484361882) (lf 8855491109851092566092) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832738461) (lf 7453340371076686266388) (lf 14832738461) (lf 14832738461)) (lf 3350935)) (node (node (lf 1302559) (lf 136355549216880) (lf 1302559) (lf 1302559)) (node (lf 57729796874311) (lf 6272523563778688778248) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608643239) (lf 7305658338692754096160) (lf 128108608643239) (lf 128108608643239)) (lf 3187075))) (node (node (node (lf 4630585349) (lf 131953475846155) (lf 4630585349) (lf 4630585349)) (node (lf 3288637449) (lf 116560312827976) (lf 3288637449) (lf 3288637449)) (node (lf 62127843418185) (lf 7674701293364533772296) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080995317913600174) (lf 8560145030894435418160) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1433759) (lf 1035944469373550603) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 1008922877649223764) (lf 12819226791) (lf 12819226791)) (node (lf 8191327264458147414166) (lf 7305631306099873546252) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 14093884496544902529118)) (node (node (lf 118207768879251) (lf 112162266873932) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953567408) (lf 8634112172065223917654) (lf 12953567408) (lf 12953567408)) (node (lf 1585320401457315872) (lf 8560036930209727168534) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3391821)) (node (node (lf 12819095707) (lf 8633913981795782049820) (lf 12819095707) (lf 12819095707)) (node (lf 99135754527523827993837576) (lf 6124994647185017716744) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9076843046387410583718) (lf 8781397866791225835556) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 126452897726475))) (node (node (node (lf 319495) (lf 12885491723) (lf 319495) (lf 319495)) (node (lf 129205167055019) (lf 1035944474608189524) (lf 129205167055019) (lf 129205167055019)) (node (lf 5839167571) (lf 8781541966586139164680) (lf 5839167571) (lf 5839167571)) (node (lf 132506789224625) (lf 7969885257028256448574) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805715085) (lf 1035951068926492768) (lf 10805715085) (lf 10805715085)) (node (lf 483379) (lf 136355549544560) (lf 483379) (lf 483379)) (node (lf 136904298930389) (lf 7969759128750899150860) (lf 136904298930389) (lf 136904298930389)) (lf 3162383)) (node (node (lf 119307817394313) (lf 126456723341414) (lf 119307817394313) (lf 119307817394313)) (node (lf 15235375299) (lf 675616918174089228) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 8560226081394077073430) (lf 7181492323) (lf 7181492323)) (lf 3490135)) (node (node (lf 123705863938201) (lf 1008905284121002028) (lf 123705863938201) (lf 123705863938201)) (node (lf 44535388921925) (lf 6051252706886319079432) (lf 44535388921925) (lf 44535388921925)) (node (lf 109412288176133265261609002) (lf 7010528451209908797478) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 16644243591))) (node (node (node (lf 221195) (lf 16644571275) (lf 221195) (lf 221195)) (node (lf 90673421238059478307602444) (lf 1053968768722354278) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119311307530389) (lf 6051198665889813790732) (lf 119311307530389) (lf 119311307530389)) (node (lf 1859763) (lf 8191291226307494019142) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 126452293746699) (lf 14161191059) (lf 14161191059)) (node (lf 4228177943) (lf 1053965465221333064) (lf 4228177943) (lf 4228177943)) (node (lf 14966939803) (lf 7231817312605183361044) (lf 14966939803) (lf 14966939803)) (lf 3178785)) (node (node (lf 15944730714125) (lf 1035940074682630220) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217785703672605851654) (lf 792724801734443046) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906414757) (lf 8560036932408750424090) (lf 15906414757) (lf 15906414757)) (lf 3441003)) (node (node (lf 12013838499) (lf 1008900880974020652) (lf 12013838499) (lf 12013838499)) (node (lf 130305886871693) (lf 8560027915313891016712) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584194667) (lf 7969849215037097885734) (lf 7584194667) (lf 7584194667)) (lf 105564660097068)))) (node (node (node (node (lf 1204359) (lf 112162266251275) (lf 1204359) (lf 1204359)) (node (lf 95668720124038) (lf 136351925567546) (lf 95668720124038) (lf 95668720124038)) (node (lf 14027448519) (lf 8781415865796572561416) (lf 14027448519) (lf 14027448519)) (node (lf 69826572574767) (lf 8560262118987189125158) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 81605370723245044590002182) (lf 9329164360) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 112163071557704) (lf 4228243499) (lf 4228243499)) (node (lf 135804653084887) (lf 6493947545257412608012) (lf 135804653084887) (lf 135804653084887)) (lf 16712007896)) (node (node (lf 117108525670533) (lf 105564660236332) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564735) (lf 8486466160781729382484) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424395685918) (lf 8191048005539336503318) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3162439)) (node (node (lf 6375612447) (lf 8633850931400998748188) (lf 6375612447) (lf 6375612447)) (node (lf 57729259986953) (lf 7453115184498247565320) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805324288199) (lf 8560181050895361425440) (lf 135805324288199) (lf 135805324288199)) (lf 3416479))) (node (node (node (lf 9463472261) (lf 16644472971) (lf 9463472261) (lf 9463472261)) (node (lf 7046733833) (lf 128654940913736) (lf 7046733833) (lf 7046733833)) (node (lf 101553901283135817486237712) (lf 7305793433487435923464) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856913489) (lf 7674737344151785357360) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1187857) (lf 1008923973335646294) (lf 1187857) (lf 1187857)) (node (lf 7583703085) (lf 1008923977160851542) (lf 7583703085) (lf 7583703085)) (node (lf 9076798001593970114710) (lf 8560027917512914272268) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195139)) (node (node (lf 963853893275631750) (lf 126455918035046) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1597507) (lf 8855491120846208843872) (lf 1597507) (lf 1597507)) (node (lf 123710025179345) (lf 8560081966206000955414) (lf 123710025179345) (lf 123710025179345)) (lf 3178833)) (node (node (lf 14966841503) (lf 963875883843239964) (lf 14966841503) (lf 14966841503)) (node (lf 12175328513094792527882) (lf 7453160220494521352200) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129454243913) (lf 8781442902787499622436) (lf 62129454243913) (lf 62129454243913)) (lf 102264783036474))) (node (node (node (lf 1368199) (lf 117660630179926) (lf 1368199) (lf 1368199)) (node (lf 8633913991695816810634) (lf 116560313172052) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14295916691) (lf 7969930263337716285448) (lf 14295916691) (lf 14295916691)) (node (lf 1085498367650955440) (lf 8781695118660283990078) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 11879456905) (lf 136354475368544) (lf 11879456905) (lf 11879456905)) (node (lf 12550824099) (lf 1053954470104891464) (lf 12550824099) (lf 12550824099)) (node (lf 1117015867454570708) (lf 7305766414088694906892) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3326223)) (node (node (lf 972865490711134344) (lf 112160387203144) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11953832472922519257092) (lf 792710508083281932) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1859747) (lf 6272613645666841002010) (lf 1859747) (lf 1859747)) (lf 3408225)) (node (node (lf 106113677861009) (lf 837764093523214380) (lf 106113677861009) (lf 106113677861009)) (node (lf 44535388872717) (lf 7674566185375712411656) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407546245323) (lf 7010555472807673069606) (lf 131407546245323) (lf 131407546245323)) (lf 105563585478667))) (node (node (node (lf 1269899) (lf 116557292929096) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 1080992565509881962) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510330671253) (lf 7010429357724455305228) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 8191291228506517274698) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 136355549077616) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665770) (lf 1080990361923141704) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122060556288154) (lf 6125039689778361270292) (lf 122060556288154) (lf 122060556288154)) (lf 3195179)) (node (node (lf 10478020867438799962124) (lf 112160387612748) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 127007486173379) (lf 1044926381270302758) (lf 127007486173379) (lf 127007486173379)) (node (lf 129757540286628) (lf 8781415875692177211418) (lf 129757540286628) (lf 129757540286628)) (lf 3309935)) (node (node (lf 15235080355) (lf 136350985158700) (lf 15235080355) (lf 15235080355)) (node (lf 8707854109071898132676) (lf 7010510420318724866056) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194605) (lf 7305793449980110340134) (lf 7584194605) (lf 7584194605)) (lf 918828891312324652))))) (node (node (node (node (node (lf 548869) (lf 1035922481624170540) (lf 548869) (lf 548869)) (node (lf 11611185315) (lf 7896161321232462676012) (lf 11611185315) (lf 11611185315)) (node (lf 8707854109071898083468) (lf 7969741112153366380552) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726061) (lf 7674737338654227218470) (lf 15906726061) (lf 15906726061))) (node (node (lf 80999653353768227677749252) (lf 123151745351691) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 16644472958) (lf 130303739076749) (lf 130303739076749)) (node (lf 990910679573102740) (lf 7969660049559096819724) (lf 990910679573102740) (lf 990910679573102740)) (lf 974951)) (node (node (lf 99516071190675) (lf 98966516727836) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015911276699) (lf 128651317035080) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810637) (lf 8560027921910960783380) (lf 1810637) (lf 1810637)) (lf 3522861)) (node (node (lf 121506840682645) (lf 1035945572240769110) (lf 121506840682645) (lf 121506840682645)) (node (lf 1035945575865442438) (lf 936859781422514250) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 57731273252903) (lf 8191210137324945391642) (lf 57731273252903) (lf 57731273252903)) (lf 3482023))) (node (node (node (lf 1597579) (lf 117659824906326) (lf 1597579) (lf 1597579)) (node (lf 319525) (lf 123158188687456) (lf 319525) (lf 319525)) (node (lf 16040714443) (lf 7674638242969750470664) (lf 16040714443) (lf 16040714443)) (node (lf 132507192090799) (lf 8191210146121038413866) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695889) (lf 1035940073810214988) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 131954281152584) (lf 11879702699) (lf 11879702699)) (node (lf 122609976631495) (lf 7969687071156861091852) (lf 122609976631495) (lf 122609976631495)) (lf 958573)) (node (node (lf 7822230218758660702340) (lf 1035922482496585772) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105565935583406) (lf 8634112170965712289876) (lf 105565935583406) (lf 105565935583406)) (node (lf 14967038159) (lf 7010501420816051503126) (lf 14967038159) (lf 14967038159)) (lf 3342663)) (node (node (lf 6375596055) (lf 963869286773473308) (lf 6375596055) (lf 6375596055)) (node (lf 48933166948361) (lf 5903624711100845686792) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805726941383) (lf 7231871364596804927524) (lf 135805726941383) (lf 135805726941383)) (lf 3359103))) (node (node (node (lf 11074117765) (lf 102263641669690) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 1008918478797406284) (lf 1400875) (lf 1400875)) (node (lf 132505178579089) (lf 8560172030501967134728) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312604388730732592) (lf 8560262124484747264048) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2214731785) (lf 1080981567373705302) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607889) (lf 1035951072483262560) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332287332425) (lf 8191102043237306908684) (lf 53332287332425) (lf 53332287332425)) (lf 3227913)) (node (node (lf 119307280507029) (lf 105565599760442) (lf 119307280507029) (lf 119307280507029)) (node (lf 13624713411) (lf 136354877915238) (lf 13624713411) (lf 13624713411)) (node (lf 123709622460577) (lf 8560145016600784257046) (lf 123709622460577) (lf 123709622460577)) (lf 3391829)) (node (node (lf 88521357631641) (lf 85770363273244) (lf 88521357631641) (lf 88521357631641)) (node (lf 15772262603) (lf 5903651732698609958920) (lf 15772262603) (lf 15772262603)) (node (lf 16712016103) (lf 7969885242734605287460) (lf 16712016103) (lf 16712016103)) (lf 117657945825366))) (node (node (node (lf 684626317392527492) (lf 126456722931723) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941055131661) (lf 136353804615766) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728659) (lf 8560262102494514708488) (lf 1728659) (lf 1728659)) (node (lf 974947) (lf 7969930296323065118788) (lf 974947) (lf 974947))) (node (node (lf 7674638256168252833928) (lf 1080990363466727526) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12148162708) (lf 136353669611592) (lf 12148162708) (lf 12148162708)) (node (lf 14967087307) (lf 8191246158425383026700) (lf 14967087307) (lf 14967087307)) (lf 3195163)) (node (node (lf 10537361555) (lf 128653061865544) (lf 10537361555) (lf 10537361555)) (node (lf 117111747289221) (lf 972854493581082636) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772442787) (lf 6125057707475405668378) (lf 15772442787) (lf 15772442787)) (lf 3539297)) (node (node (lf 8265006124671624773784) (lf 963875884916981804) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12249124497688531337228) (lf 6493992579054663139336) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 129207851638955) (lf 7969786164642314584102) (lf 129207851638955) (lf 129207851638955)) (lf 963856091493089308)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567329153068) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185285) (lf 1117021361991925804) (lf 11611185285) (lf 11611185285)) (node (lf 6376005711) (lf 6494019600652427411464) (lf 6376005711) (lf 6376005711)) (node (lf 1941709) (lf 8781541983078813581350) (lf 1941709) (lf 1941709))) (node (node (lf 112710479126669) (lf 126453166161992) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062944631225090188) (lf 1035933479894564922) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232641372183) (lf 6272568601973985820684) (lf 52232641372183) (lf 52232641372183)) (lf 16577781975)) (node (node (lf 86321931657349) (lf 954848893110747164) (lf 86321931657349) (lf 86321931657349)) (node (lf 104466155454618) (lf 8634040108973627719756) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101304989) (lf 8560036929110215540756) (lf 15101304989) (lf 15101304989)) (lf 3440955)) (node (node (lf 990879889489084556) (lf 136354475475040) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 57729259987013) (lf 5903588682303826657288) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214782563847118569510) (lf 6125057710773940551712) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3473779))) (node (node (node (lf 7158066364012550996100) (lf 126455917928550) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 319497) (lf 16644571316) (lf 319497) (lf 319497)) (node (lf 8781650092566125297862) (lf 7231979435594699227144) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080995317913796814) (lf 7674701315354766327856) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1302663) (lf 963886877818667092) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 963882483328925772) (lf 11745452199) (lf 11745452199)) (node (lf 135804653068439) (lf 6125039685380314759180) (lf 135804653068439) (lf 135804653068439)) (lf 1941725)) (node (node (lf 47830836371475) (lf 102266662223930) (lf 47830836371475) (lf 47830836371475)) (node (lf 105015844126878) (lf 136353669955668) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332689952801) (lf 7305658333195195957270) (lf 53332689952801) (lf 53332689952801)) (lf 3244363)) (node (node (lf 12819112095) (lf 136351522717724) (lf 12819112095) (lf 12819112095)) (node (lf 57729796874249) (lf 7674512142180183867400) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266394310) (lf 7969741127546529169444) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473791))) (node (node (node (lf 13221798021) (lf 1080966174479351866) (lf 13221798021) (lf 13221798021)) (node (lf 102816082665643) (lf 112162266660940) (lf 102816082665643) (lf 102816082665643)) (node (lf 1080987069898670224) (lf 7969885227341442498568) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507057856721) (lf 7305793463174249873470) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5436088337) (lf 117657073336406) (lf 5436088337) (lf 5436088337)) (node (lf 8855301943827497320592) (lf 136354878455910) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 136904298930391) (lf 7231889365801174908940) (lf 136904298930391) (lf 136904298930391)) (lf 3195149)) (node (node (lf 88520954912905) (lf 116561118691412) (lf 88520954912905) (lf 88520954912905)) (node (lf 14161600707) (lf 136355549003888) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976446263456) (lf 7674737329858134196246) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3359063)) (node (node (lf 123705863954585) (lf 98967589814316) (lf 123705863954585) (lf 123705863954585)) (node (lf 15772246211) (lf 7305604282303086018568) (lf 15772246211) (lf 15772246211)) (node (lf 1925227) (lf 8560289139485441769508) (lf 1925227) (lf 1925227)) (lf 126454038577163))) (node (node (node (lf 83572548509828) (lf 131954281152523) (lf 83572548509828) (lf 83572548509828)) (node (lf 90673421184014633310388236) (lf 1080987067951743072) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12544308436063486623764) (lf 5534689831825006821388) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023635) (lf 8191264204709729747014) (lf 2023635) (lf 2023635))) (node (node (lf 10134659219) (lf 136354877718539) (lf 10134659219) (lf 10134659219)) (node (lf 516135) (lf 136353803845704) (lf 516135) (lf 516135)) (node (lf 14832722075) (lf 6051225691885624573972) (lf 14832722075) (lf 14832722075)) (lf 3440925)) (node (node (lf 1286173) (lf 954875281389813836) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 765696606900404250) (lf 1630279) (lf 1630279)) (node (lf 15906709701) (lf 7674593216869081333786) (lf 15906709701) (lf 15906709701)) (lf 3457383)) (node (node (lf 2886000675) (lf 918828887084433452) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082829) (lf 7674584199774221926408) (lf 114912724082829) (lf 114912724082829)) (node (lf 1062978719843958954) (lf 7231979452087373643814) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 1080949681804935196)))) (node (node (node (node (lf 1335429) (lf 12080701512) (lf 1335429) (lf 1335429)) (node (lf 385063) (lf 1008908583192756282) (lf 385063) (lf 385063)) (node (lf 6375989319) (lf 7674611221371986198536) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929895) (lf 8560226090190170095654) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7527046280383705464964) (lf 16644104264) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 136351924682810) (lf 3288719399) (lf 3288719399)) (node (lf 119311441748167) (lf 6051225687487578062860) (lf 119311441748167) (lf 119311441748167)) (lf 16712122600)) (node (node (lf 117108257235077) (lf 136349912072220) (lf 117108257235077) (lf 117108257235077)) (node (lf 4094124077) (lf 1117021364139409484) (lf 4094124077) (lf 4094124077)) (node (lf 1826911) (lf 7674755343157132083220) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 2214846491) (lf 16644243582) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453641) (lf 6493884492663606050824) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726957799) (lf 7969741125347505913888) (lf 135805726957799) (lf 135805726957799)) (lf 3219847))) (node (node (node (lf 1409392645) (lf 131953476067440) (lf 1409392645) (lf 1409392645)) (node (lf 7046832165) (lf 117659824472136) (lf 7046832165) (lf 7046832165)) (node (lf 62128917192781) (lf 7969849198544423469064) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080995317645164718) (lf 7305793455477668479024) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695903) (lf 1053958870366240852) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 1035944475413495892) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002144061571222) (lf 7969714092754625363980) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14093884496544902529086)) (node (node (lf 118208171548823) (lf 116560313385044) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953567392) (lf 8855491115348650704982) (lf 12953567392) (lf 12953567392)) (node (lf 1585320401457250336) (lf 8781397859094644441110) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3440973)) (node (node (lf 14966579355) (lf 1116994972638724124) (lf 14966579355) (lf 14966579355)) (node (lf 1663051) (lf 6493929528659879837704) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 7969759141945038684196) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 94568201674796))) (node (node (node (lf 581639) (lf 112163071557643) (lf 581639) (lf 581639)) (node (lf 129205167022243) (lf 1053958873117704276) (lf 129205167022243) (lf 129205167022243)) (node (lf 14430150867) (lf 7674755336560062316552) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367919587536) (lf 8560181067388035842110) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11879456909) (lf 1053965467436007520) (lf 11879456909) (lf 11879456909)) (node (lf 12550840499) (lf 131954281267312) (lf 12550840499) (lf 12550840499)) (node (lf 123709622493337) (lf 7231916387398939181068) (lf 123709622493337) (lf 123709622493337)) (lf 3211535)) (node (node (lf 720660063086346376) (lf 131954281480304) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8338874188302428700867) (lf 738667312554737676) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892579) (lf 8191327228716233981974) (lf 1892579) (lf 1892579)) (lf 3277151)) (node (node (lf 106113677893777) (lf 1080962878159061036) (lf 106113677893777) (lf 106113677893777)) (node (lf 59928820162635) (lf 6125039683181291503624) (lf 59928820162635) (lf 59928820162635)) (node (lf 109412288176133265261412394) (lf 7305676356389798494246) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 10201653374))) (node (node (node (lf 352267) (lf 12886007934) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 1080990366486626406) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510599237829) (lf 6124985642184786214924) (lf 121510599237829) (lf 121510599237829)) (node (lf 1728691) (lf 8560226107782356140102) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 126453166358630) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544167936022) (lf 136354475016264) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 14161633435) (lf 7305604288900155785236) (lf 14161633435) (lf 14161633435)) (lf 3211553)) (node (node (lf 18143888187405) (lf 1053954473192144972) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768226848774) (lf 936839989810561062) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 129757943185604) (lf 7010528444612839030810) (lf 129757943185604) (lf 129757943185604)) (lf 3457387)) (node (node (lf 15235063971) (lf 1035922479140896812) (lf 15235063971) (lf 15235063971)) (node (lf 121510062301381) (lf 8781388844198808289288) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315742797) (lf 8191210143922015158310) (lf 7315742797) (lf 7315742797)) (lf 105564659351563)))) (node (node (node (node (lf 1335431) (lf 112162266767436) (lf 1335431) (lf 1335431)) (node (lf 1035923583015338118) (lf 12886376520) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966989007) (lf 7010555456314998652936) (lf 14966989007) (lf 14966989007)) (node (lf 69826438324327) (lf 8781623047872106397734) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187979) (lf 954875280517398604) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 116561118134344) (lf 7449468971) (lf 7449468971)) (node (lf 122610110881943) (lf 7010456379322219577356) (lf 122610110881943) (lf 122610110881943)) (lf 1040507)) (node (node (lf 117110136348821) (lf 94568201125932) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523341883) (lf 8634040113371674230868) (lf 8523341883) (lf 8523341883)) (node (lf 15101321431) (lf 6272613643467817746454) (lf 15101321431) (lf 15101321431)) (lf 3211591)) (node (node (lf 2080595991) (lf 1116987276057215004) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852101) (lf 7674476113383164837896) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805324288167) (lf 8560199065293870940192) (lf 135805324288167) (lf 135805324288167)) (lf 3441021))) (node (node (node (lf 10000343173) (lf 12080701566) (lf 10000343173) (lf 10000343173)) (node (lf 401417) (lf 131953475846216) (lf 401417) (lf 401417)) (node (lf 101553901350691461298454544) (lf 7453367386077380771848) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856716849) (lf 8560181059691454447664) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1140957193) (lf 1008923973604081750) (lf 1140957193) (lf 1140957193)) (node (lf 106114751783085) (lf 1035945574925123670) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777753) (lf 7010510422517748121612) (lf 1777753) (lf 1777753)) (lf 3350935)) (node (node (lf 963857191877664902) (lf 128654941290602) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4765294659) (lf 1117021365481586784) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179297) (lf 8781442895090918227990) (lf 123710025179297) (lf 123710025179297)) (lf 3211601)) (node (node (lf 1318945) (lf 136352328024092) (lf 1318945) (lf 1318945)) (node (lf 13893214411) (lf 7674521149379438624776) (lf 13893214411) (lf 13893214411)) (node (lf 7584161895) (lf 7674701308757696561188) (lf 7584161895) (lf 7584161895)) (lf 102264783069242))) (node (node (node (lf 1630343) (lf 117660629778443) (lf 1630343) (lf 1630343)) (node (lf 8633913990596238000266) (lf 1008923976355545174) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1761491) (lf 8191291192222633558024) (lf 1761491) (lf 1761491)) (node (lf 1085497268139327664) (lf 7674737355146901635140) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14026940553) (lf 123154363039840) (lf 14026940553) (lf 14026940553)) (node (lf 12550824083) (lf 136353132675144) (lf 12550824083) (lf 12550824083)) (node (lf 1008925627905638552) (lf 7453340366678639755276) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3195157)) (node (node (lf 972865490711117960) (lf 116558433779784) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 117111747289283) (lf 855760902866583564) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772475619) (lf 7010483408616565243930) (lf 15772475619) (lf 15772475619)) (lf 3440993)) (node (node (lf 123708011454617) (lf 8633913990591875072044) (lf 123708011454617) (lf 123708011454617)) (node (lf 12249124497688531386436) (lf 7969714090555602108424) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 130307900137643) (lf 7231916401692590342182) (lf 130307900137643) (lf 130307900137643)) (lf 85770967253020))) (node (node (node (lf 1400971) (lf 116557561364552) (lf 1400971) (lf 1400971)) (node (lf 130303739125901) (lf 136355146793066) (lf 130303739125901) (lf 130303739125901)) (node (lf 990910679573217476) (lf 7231790286609372577804) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8523800679) (lf 8560226109981379395658) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161240211) (lf 136355549110384) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 136354877718600) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 120960373571738) (lf 7010483405318030360596) (lf 120960373571738) (lf 120960373571738)) (lf 3326251)) (node (node (lf 10478020865789331144716) (lf 963886878691082324) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 127008023044291) (lf 1071947978631921702) (lf 127008023044291) (lf 127008023044291)) (node (lf 129757942939812) (lf 8191147086930162090010) (lf 129757942939812) (lf 129757942939812)) (lf 3375473)) (node (node (lf 12013887651) (lf 94566456295468) (lf 12013887651) (lf 12013887651)) (node (lf 8117504253868195217548) (lf 7231871349203642138632) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315497005) (lf 7674728331454972461094) (lf 7315497005) (lf 7315497005)) (lf 954857688331354156))))) (node (node (node (node (node (lf 155659) (lf 1053936880133685292) (lf 155659) (lf 155659)) (node (lf 12148056227) (lf 1117009267363840044) (lf 12148056227) (lf 12148056227)) (node (lf 1695823) (lf 8191102041038283653128) (lf 1695823) (lf 1695823)) (node (lf 1974509) (lf 7969885243834116915238) (lf 1974509) (lf 1974509))) (node (node (lf 81000833945388945089052676) (lf 123154631229512) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 792728653582860428) (lf 105565599105082) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1761367) (lf 8191020978444014092300) (lf 1761367) (lf 1761367)) (lf 974935)) (node (node (lf 117108257235091) (lf 105563586494492) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911211163) (lf 136355548889160) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810589) (lf 7010510426915794632724) (lf 1810589) (lf 1810589)) (lf 3424567)) (node (node (lf 121506840682637) (lf 136353804386390) (lf 121506840682637) (lf 121506840682637)) (node (lf 8486466157489704943750) (lf 972891876976427088) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61029808136231) (lf 8191246166121964421146) (lf 61029808136231) (lf 61029808136231)) (lf 3506545))) (node (node (node (lf 1335443) (lf 123157383012448) (lf 1335443) (lf 1335443)) (node (lf 7046750245) (lf 126456723570790) (lf 7046750245) (lf 7046750245)) (node (lf 14966972615) (lf 7969786148149640167432) (lf 14966972615) (lf 14966972615)) (node (lf 132507192058063) (lf 8781505956480817807402) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1302667) (lf 1053954472319729740) (lf 1302667) (lf 1302667)) (node (lf 11879702695) (lf 16644571208) (lf 11879702695) (lf 11879702695)) (node (lf 118211661586583) (lf 8191048000041778364428) (lf 118211661586583) (lf 118211661586583)) (lf 958525)) (node (node (lf 7822230220957683957892) (lf 1080958478770372652) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105565935583390) (lf 8855491114249139077204) (lf 105565935583390) (lf 105565935583390)) (node (lf 14967038111) (lf 8560027923010472411158) (lf 14967038111) (lf 14967038111)) (lf 3408201)) (node (node (lf 6375858207) (lf 1008905283047260188) (lf 6375858207) (lf 6375858207)) (node (lf 57729259970569) (lf 6124985639985762959368) (lf 57729259970569) (lf 57729259970569)) (node (lf 135805726941351) (lf 7305658340891777351716) (lf 135805726941351) (lf 135805726941351)) (lf 3383707))) (node (node (node (lf 13221601413) (lf 1035930175722176523) (lf 13221601413) (lf 13221601413)) (node (lf 58827831877675) (lf 1035940076561678412) (lf 58827831877675) (lf 58827831877675)) (node (lf 1080987069898670284) (lf 8781532959386884407304) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192107185) (lf 8781623053369664536624) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3288473609) (lf 1080981565829988363) (lf 3288473609) (lf 3288473609)) (node (lf 864788446912544912) (lf 1080987068757049440) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709622509781) (lf 8560036924712169029644) (lf 123709622509781) (lf 123709622509781)) (lf 3260681)) (node (node (lf 88520954929289) (lf 102264782520378) (lf 88520954929289) (lf 88520954929289)) (node (lf 14161584323) (lf 1117024664687607914) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976714764496) (lf 8781505945485701529622) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3424597)) (node (node (lf 106113677910173) (lf 1117021360918183964) (lf 106113677910173) (lf 106113677910173)) (node (lf 13893198019) (lf 6051225685288554807304) (lf 13893198019) (lf 13893198019)) (node (lf 136905372803303) (lf 7969903257133114802212) (lf 136905372803303) (lf 136905372803303)) (lf 117657945858134))) (node (node (node (lf 79174032212100) (lf 126456723234918) (lf 79174032212100) (lf 79174032212100)) (node (lf 24741897609229) (lf 117659824799830) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 8781623031379431981064) (lf 1744981) (lf 1744981)) (node (lf 1007699) (lf 8560226106682844512324) (lf 1007699) (lf 1007699))) (node (node (lf 1543675923) (lf 1080990361923141643) (lf 1543675923) (lf 1543675923)) (node (lf 99517749035156) (lf 116556688949320) (lf 99517749035156) (lf 99517749035156)) (node (lf 14967087259) (lf 8781541968785162420236) (lf 14967087259) (lf 14967087259)) (lf 3277083)) (node (node (lf 12550643867) (lf 131951596798024) (lf 12550643867) (lf 12550643867)) (node (lf 13758931077) (lf 1044912087216488460) (lf 13758931077) (lf 13758931077)) (node (lf 15638225093) (lf 6494001596149522546714) (lf 15638225093) (lf 15638225093)) (lf 3359079)) (node (node (lf 8265006124671624741008) (lf 1008911881190768684) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 114912724082885) (lf 7231862342004387381256) (lf 114912724082885) (lf 114912724082885)) (node (lf 1071986469458690250) (lf 8191147093527231856678) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 1008892087766876188)))) (node (node (node (node (lf 1106053) (lf 102266662117434) (lf 1106053) (lf 1106053)) (node (lf 12148056197) (lf 1117024660526858284) (lf 12148056197) (lf 12148056197)) (node (lf 7449747535) (lf 7010528434717234380808) (lf 7449747535) (lf 7449747535)) (node (lf 1941677) (lf 8560199068592405823526) (lf 1941677) (lf 1941677))) (node (node (lf 112711552966797) (lf 128652189450312) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693858444) (lf 136352328269882) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 103367511432038939215151174) (lf 7231799293808627335180) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 136356019618006)) (node (node (lf 99516339658901) (lf 963856092365504540) (lf 99516339658901) (lf 99516339658901)) (node (lf 104466155389082) (lf 8634085144969901506636) (lf 104466155389082) (lf 104466155389082)) (node (lf 14832804045) (lf 7010555462912068419604) (lf 14832804045) (lf 14832804045)) (lf 3473723)) (node (node (lf 990878240020267148) (lf 1080992563630833770) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 40136939708425) (lf 6051162634893771505672) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407277777123) (lf 8560027928508030550048) (lf 131407277777123) (lf 131407277777123)) (lf 3252619))) (node (node (node (lf 872488965) (lf 128654940913675) (lf 872488965) (lf 872488965)) (node (lf 860199) (lf 12886376574) (lf 860199) (lf 860199)) (node (lf 1712209) (lf 7305766411889671651336) (lf 1712209) (lf 1712209)) (node (lf 1080995317913796782) (lf 7969849220534656024624) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1433735) (lf 1008922873824018516) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 136353133625420) (lf 12819226795) (lf 12819226795)) (node (lf 135804116066455) (lf 7010483400919983849484) (lf 135804116066455) (lf 135804116066455)) (lf 1933532)) (node (node (lf 10256777031044682629126) (lf 12886376600) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115691323553) (lf 8634085150467459645526) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332287299617) (lf 7969741119849947774998) (lf 53332287299617) (lf 53332287299617)) (lf 3342667)) (node (node (lf 14966595743) (lf 98966516514844) (lf 14966595743) (lf 14966595743)) (node (lf 57730333745161) (lf 8559955857719852957704) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266394278) (lf 8191102056431446442020) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506559))) (node (node (node (lf 73735) (lf 136351925231674) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 963886880570130516) (lf 102815948431523) (lf 102815948431523)) (node (lf 1080987069898653840) (lf 8191246156226359771144) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507057856689) (lf 7969876249829001691198) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5436219409) (lf 1035951068658057312) (lf 5436219409) (lf 5436219409)) (node (lf 1080969475564880016) (lf 126456723128422) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 123709622509721) (lf 7453250294686092181516) (lf 123709622509721) (lf 123709622509721)) (lf 3244301)) (node (node (lf 119307817394325) (lf 117660630319190) (lf 119307817394325) (lf 119307817394325)) (node (lf 15235342531) (lf 747672312786239496) (lf 15235342531) (lf 15235342531)) (node (lf 1013430876934635680) (lf 8191246163922941165590) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3408215)) (node (node (lf 88521223381137) (lf 918833291573428268) (lf 88521223381137) (lf 88521223381137)) (node (lf 8634004080183119200394) (lf 7674539163777948139528) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 61030076604459) (lf 8781695104366632828964) (lf 61030076604459) (lf 61030076604459)) (lf 128653062135914))) (node (node (node (lf 1138699) (lf 16644571271) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307651596) (lf 136354475704416) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102762974708232082422267924) (lf 5682263784414951669772) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023603) (lf 8560199086184591867974) (lf 2023603) (lf 2023603))) (node (node (lf 10403094675) (lf 136354878021734) (lf 10403094675) (lf 10403094675)) (node (lf 516119) (lf 117656200593480) (lf 516119) (lf 516119)) (node (lf 14967005387) (lf 6125012668180596998164) (lf 14967005387) (lf 14967005387)) (lf 3473693)) (node (node (lf 18143888236565) (lf 963882480644571212) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630687899719) (lf 855768599447978010) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906709669) (lf 7969741122048971030554) (lf 15906709669) (lf 15906709669)) (lf 3359083)) (node (node (lf 11208532131) (lf 954857684640268332) (lf 11208532131) (lf 11208532131)) (node (lf 121509793849541) (lf 7969732104954111623176) (lf 121509793849541) (lf 121509793849541)) (node (lf 1071985919098699946) (lf 7305766428382346068006) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 136349911965724)))) (node (node (node (node (lf 1597573) (lf 12080185355) (lf 1597573) (lf 1597573)) (node (lf 843815) (lf 1035930180957028410) (lf 843815) (lf 843815)) (node (lf 7449731143) (lf 7969759126551875895304) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574827) (lf 8781587019075087368230) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7527046286980976582794) (lf 16644137032) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449485359) (lf 102263037689914) (lf 7449485359) (lf 7449485359)) (node (lf 119311441748119) (lf 6125012663782550487052) (lf 119311441748119) (lf 119311441748119)) (lf 16712122584)) (node (node (lf 117110136316053) (lf 85772108546076) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094124061) (lf 1053954471447314508) (lf 4094124061) (lf 4094124061)) (node (lf 69825498701911) (lf 6125012669280108625942) (lf 69825498701911) (lf 69825498701911)) (lf 3178821)) (node (node (lf 2214846487) (lf 810742501396021276) (lf 2214846487) (lf 2214846487)) (node (lf 57730333745223) (lf 7231754255613330292744) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407277777095) (lf 8560036935707285307424) (lf 131407277777095) (lf 131407277777095)) (lf 3375485))) (node (node (node (lf 2483134469) (lf 16644472967) (lf 2483134469) (lf 2483134469)) (node (lf 303113) (lf 123157382692936) (lf 303113) (lf 303113)) (node (lf 62128917192777) (lf 8560145008904202862600) (lf 62128917192777) (lf 62128917192777)) (node (lf 1076488969238724782) (lf 7674728336952530599984) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695919) (lf 1080980467862077524) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 1080980471687282772) (lf 16040583343) (lf 16040583343)) (node (lf 9076770979996205891734) (lf 6125057699778824273932) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 14093884496544902398014)) (node (node (lf 711652314142883974) (lf 117659825012822) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106115624206496) (lf 1117021364810498134) (lf 106115624206496) (lf 106115624206496)) (node (lf 1585320401054597152) (lf 7010528442413815775254) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3457357)) (node (node (lf 12819095703) (lf 105563585839132) (lf 12819095703) (lf 12819095703)) (node (lf 12175202411205714526218) (lf 7231799291609604079624) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 9076870067985174806694) (lf 7969786163542802956324) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 12080840839))) (node (node (node (lf 1122439) (lf 116561118134283) (lf 1122439) (lf 1122439)) (node (lf 6862972516324592599178) (lf 1080980470881976404) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1745107) (lf 7969903241739952013320) (lf 1745107) (lf 1745107)) (node (lf 1085498367919587504) (lf 7969930293024530235454) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14026940557) (lf 1080987064931844192) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 16644571262) (lf 12148170915) (lf 12148170915)) (node (lf 136903762026649) (lf 7969786150348663422988) (lf 136903762026649) (lf 136903762026649)) (lf 3244303)) (node (node (lf 972865490711134356) (lf 16644571288) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1613893) (lf 747674512212148236) (lf 1613893) (lf 1613893)) (node (lf 1925347) (lf 6051252716781923729434) (lf 1925347) (lf 1925347)) (lf 3318163)) (node (node (lf 123705863938193) (lf 136351522848812) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535388921869) (lf 7231844327605877866504) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288167125515646877738) (lf 8560054953404329705510) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 10201686142))) (node (node (node (lf 614411) (lf 12885934091) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 136354878357606) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510599237781) (lf 6272559594774731063308) (lf 121510599237781) (lf 121510599237781)) (node (lf 135255098540210) (lf 8560262136579375169606) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12013723795) (lf 136355146457194) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 123153758814280) (lf 1531963) (lf 1531963)) (node (lf 122060556353738) (lf 7969687075554907602964) (lf 122060556353738) (lf 122060556353738)) (lf 3244321)) (node (node (lf 33537319477261) (lf 1080976070956417100) (lf 33537319477261) (lf 33537319477261)) (node (lf 98531217821735768159698950) (lf 936839990213214246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129757943185572) (lf 7674611231267590848538) (lf 129757943185572) (lf 129757943185572)) (lf 3539307)) (node (node (lf 11476983971) (lf 1053936877918814252) (lf 11476983971) (lf 11476983971)) (node (lf 130306155323533) (lf 6272640657369000624136) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315742765) (lf 8560145025396877279270) (lf 7315742765) (lf 7315742765)) (lf 94567060275244)))) (node (node (node (node (lf 1597575) (lf 116560312827915) (lf 1597575) (lf 1597575)) (node (lf 126455045701766) (lf 112163072409676) (lf 126455045701766) (lf 126455045701766)) (node (lf 16040730831) (lf 7231916385199915925512) (lf 16040730831) (lf 16040730831)) (node (lf 110620845065368920025317422) (lf 8560289140584953397286) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187975) (lf 963882479772155980) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 117660629778504) (lf 4228243495) (lf 4228243495)) (node (lf 135804250415303) (lf 7231817308207136849932) (lf 135804250415303) (lf 135804250415303)) (lf 1007723)) (node (node (lf 117110136283269) (lf 918828892184739884) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115691405487) (lf 1117010369559838804) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321423) (lf 7010483406417541988374) (lf 15101321423) (lf 15101321423)) (lf 3227975)) (node (node (lf 4228112411) (lf 837768497206870044) (lf 4228112411) (lf 4228112411)) (node (lf 57729796874309) (lf 8559919828922833928200) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608413863) (lf 6272640672762163413028) (lf 128108608413863) (lf 128108608413863)) (lf 3473789))) (node (node (node (lf 11074084997) (lf 12080627723) (lf 11074084997) (lf 11074084997)) (node (lf 860209) (lf 16644472904) (lf 860209) (lf 860209)) (node (lf 132505178595533) (lf 7674728314962298044424) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488510992464) (lf 8781541988576371720240) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214731789) (lf 1035945571099918422) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607919) (lf 1080981571198910550) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287348821) (lf 7231871351402665394188) (lf 53332287348821) (lf 53332287348821)) (lf 3482023)) (node (node (lf 963857191810515078) (lf 131953476173936) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 5033730115) (lf 136354475262048) (lf 5033730115) (lf 5033730115)) (node (lf 123709890961617) (lf 7305766419586253045782) (lf 123709890961617) (lf 123709890961617)) (lf 3244369)) (node (node (lf 1297054836638056464) (lf 105563586281500) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 129206509478091) (lf 8191029983444245594120) (lf 129206509478091) (lf 129206509478091)) (node (lf 7047274569) (lf 7969849213937586257956) (lf 7047274569) (lf 7047274569)) (lf 12886147207))) (node (node (node (lf 1122313) (lf 123158188318816) (lf 1122313) (lf 1122313)) (node (lf 8633913991695749628042) (lf 1035945574119817302) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14430134467) (lf 8560226073697495678984) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 7969885260326791331908) (lf 974965) (lf 974965))) (node (node (lf 11879587985) (lf 123153758814219) (lf 11879587985) (lf 11879587985)) (node (lf 837768498751226002) (lf 112158642372680) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1117012018962530456) (lf 8781505939988143390732) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3227925)) (node (node (lf 1269787) (lf 117657945423944) (lf 1269787) (lf 1269787)) (node (lf 13758931139) (lf 855760903269236748) (lf 13758931139) (lf 13758931139)) (node (lf 15504007363) (lf 7231844337501482516506) (lf 15504007363) (lf 15504007363)) (lf 3473761)) (node (node (lf 123708011454609) (lf 1116994973712465964) (lf 123708011454609) (lf 123708011454609)) (node (lf 12248998395249496195084) (lf 8560009900915381501960) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 131407411962059) (lf 7305703377987562766374) (lf 131407411962059) (lf 131407411962059)) (lf 85771235688476))) (node (node (node (lf 1663115) (lf 117656804573256) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 128654941077610) (lf 97318390243469) (lf 97318390243469)) (node (lf 990910679573217428) (lf 7305577262904345001996) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8523800663) (lf 8560262142076933308496) (lf 8523800663) (lf 8523800663))) (node (node (lf 1220629) (lf 131950456062064) (lf 1220629) (lf 1220629)) (node (lf 94905178115550791936065562) (lf 126452293746760) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122059885199514) (lf 7231844334202947633172) (lf 122059885199514) (lf 122059885199514)) (lf 3375405)) (node (node (lf 88521223397525) (lf 1008922874964869204) (lf 88521223397525) (lf 88521223397525)) (node (lf 963883583311200390) (lf 936845487368699952) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1892455) (lf 8560081968405024210970) (lf 1892455) (lf 1892455)) (lf 3408241)) (node (node (lf 15235113123) (lf 8633995055385167888428) (lf 15235113123) (lf 15235113123)) (node (lf 8707800064226900869260) (lf 7305658325498614562824) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177963) (lf 7969876236634862157862) (lf 16175177963) (lf 16175177963)) (lf 963864887586111532))))))
set_option maxRecDepth 524288 in
private def p26212 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b7a38ac7931ef11c4638a87108e0b1c5438246f18e2a1bc23b0c7630ec11d4e3b187528e971d8c3a547398ec61ce23b7c7850ee91db63c2876c8e6f1e1439b47298f0a1ca23b3c7a70edd1d063d387668e271c4c3a047578eae1dea3aac7790ea91be63bc86f8801b1e5400646ab8f461aaa3ccc7a10d551e363cc86aa8d771e7c35546698f1a19a2006c6bb00193d8602d8f608d6f1a7435b4f0f8d163c3a770c07d1dc13b7e03e8ede9d3f017474f4ea581ba3a9204cc0790131025603c80948437016c10d43cf80fe0f3a10fc05b043d087602d821c8443016c110425f80fa097a12bc07d04ad096603e825884b701f412d4e9380fa3a4a12ec07d04b90e0602e8380826f016409b413d80b204f209fc059027d01ae02b806a812701e4049409180f2024204bc079012d04ee02c813a8273016409c416b80f605aa1c1c05d07050e1602e838486ff01741bf46938d121a4a75fc34b1d7d3ad60208eb48447016c1114f9d8c1a1aba797c1ab00b205047974f9b8ac600b27ccc6030d5d1c0e3c28702828f01640d58147026d3e5e30882889e5b01640d581471e593c5e01d80571e2d3e5600d802907013e4e0d7853d03c50e1e02e83869f2314a47c7c45d09f93e36070844a8e5f1c4c3974ed1807e3b42032c03d00c93e2e03d81b51e753e2601f8eac8df706ac05c42498df6092274ac07d1d291b6606886d89f0f16ec22746d980763aaa04dc6d901353cee071841d01711b2e00e801500cd022636580889e5b04dc0098f2c8e3718f421d47178e2e1c6a395cf350d811af602780770d7a3dfa36ac09b0daa1c7e3ca872a8e3301f415280b88daf026c79d812e8da7026c36986d70f261e3c360871f00c200141b846c380b60a9c05c435b8d861e5438c835a9f0b14ac21e4f838c2a2c127c0c0a5059d1c5e3c9871706b53dfe204804f06820e541b946db8db6026a7bec04f025d3dee1a285749ef31b4c04d478b8f361e2c3344f778ca60b2a793c09b1e4e070a7bac2a91ea93dce15586369ee301640dc849d02711b2e365809a8dcb07c4108416185f2026c37281609edf0aac32a4f6d81aa0b1a7b5c0a1058d3da636286ce9e3b016c78e470b8f521e6c3854f678b8a1a527a5c07901aa09fc7a54f6583ba153a7b1c1bd06693d86153821a9ebf12ec0a484b09ebb0c6c19a4063814202b40314f1d854e3c727adc7530ec61eba3a2c79b0e893d6608782e49eaf076419b46b78cfe145c35b4f5583660cb27a9cf2506713d46169831d05f93c960698f248f2f1e5c3554f2d81b23cb2799c03d00d11c9606887248df7026c79986fa9e9f00fc03446c58f1e1b12384c7a70e113a5e05a832c9667123459946cd8f2a1b323c4c6690d563a5c3c44f4d8d6e1e963558e970f491e763ce86aa9e9701140484f4983b20ce2365c6d30f261b2a392c0790076024235ec72501361af436d4f478dae026a7a2c33d01360dcc36b8f438f1e1c7a763c03d1d8d3d0601f8ea29e7f00fc7554063807a018a036c0d900d93cf603f841901711b863c786e09e771b843c786d69e730b941084f2580f2060c79246e78ef21b9a79bc05700c53cd63c9871a8dcb1b94799c7950da93cc637981c09e4f3c9c379406582860192797c0ed026d1b760df81010dea1e5436e4f2980fa3ca2796c14700c93cae3d487718f361dc2794c2af04b53c9e3c986d29e4b010c0484f2381423c86051832c9e3f016c1598f1d83de086a78dc05b056607bc10e4f198f5a1e0e32086bf8d7e1e0a78bc0d100c93c5600b802b04213c4e0208ea2864f036c1654325864e02cc1924f118a1e11f2787c4c90d2d07ee0fc81fb0ced3c360de85329e1717c43574f09839e0642783c68306de123a782c1f500593c0e299867908a61d743a3846c9e031a2c26886969dff1a0435b4efd821e3bee16a82e49df311542658511022211fa77bc69d0d6d3bd616a8ef3822e0b92778c5050d5d1d1e3c887468b8f171c777c6890d291a4e2e386929ddb037c1634eeb83b2153a774c48f1dcf1d0c3a6c7a70e993b96186830f05b60962771c2c5057e02e2770c1ff0562096276fc2af04ad3b763018505078a0fea227c69d0d6618fc3d287a70ef9111e22380a5089d3b6e2ba86ad08f93b6633c84c108a611aa76bc01300520daa0f9c1f303e20c4276ac30d06223b4e03e81f1055e0962768c05701b6018a0f2c50903c901a602b806883cb07940f181ad06653b3e7678c5b07263132767cecb18be0e5c6254ecd814a02d40f14ecb87520e446284ec980ba0e04346837e9d8f015c06c814d00c91b8e3bc86e29d8b01742108591870216442cd86769d870b541714ec1815602c401641f583e607d433b4ebf80ba10841bf4ebd8caa19741558ebb885602e275cc66b0ce212d275bc6890d313ad606c805702a60192759c14f09c53ac6076812283d3142c20241e583d202840f24eaf8c221aba756c05701b6019a755c05700cd12e61558634896712e433684b28a87150c3574ea9896a12cc346841b1d4f01741a183809d4b106c2264ea380ae03740334ea180ae03740324e9f88360dfa74ec45f08c219d41718e9b841e081c0164e998a261aba74bc7a70f2d3a56158825a9d2707dc12b4e9184d63a3e35587030f0a1e7a746c6111d17142c3574e898f4e1e92743c45908b600b2111c1f7055a088a742c5f907b9) (q (ReplayFast.packedGroup 6 0x1f3426b84d10e0a22ca136c26d11d905ee479869d11c222cc33c817b108e1e620bdc8e111661ebc1ef88ed02f62344136c4d90f9905ee354826d0fd223b4479807300e21bb40bd8865037a1f3426888028ddb12f447688f30dda1bc43a387510eca1f3426887059116230428b84531db21c1429848e191da0f7c26b87cc908f09b4423480391823d7435b4705897a23cc33f848f0712222a136c50704da1aba137c2af065509b63d988e700e201d42f8860f202a200c3bb8705057609bc136831504023f9a415c45708f91ece2838ff687c70d2c1c043df91160f8c1ef850311650f8e1f188e111a10f8e44587b300de20ac7f6880307c60c643f4886503b2153c2a483391f5a0cd27f6c88b10561cd630786ae87c7222c41588ed00e201d41f186990b92239c2fd82bb04de1bfc3b3902a87c7222c41583e311e61a7433687350d5e11f480a88b30ede19e435d482b8a120f7c45947358be217f481b8fed0d5d0f8e1f1873506c622ca39ac3e30e6a200c308904111151cd6415888b0e6a0f8c1b188b3206e40d418c87e9021e1f3281bc3df1e1540d61ab888b11da40dc2609034a06f1cd407f8679206e11c2451c6070cb90f8e1ab88a30e6a411423d83e2a08b228c1ab888b11660f7c1f1c6af00ee01c42f8901520120f8a470c8e10d5d410e35d86bf0c891cd639a88d111c2222c81888b320830f7c357503f81ae025281ec34506d53fbe2e48feea077172434d4735911640c445983df0e6a1aba81cc6730af540de479869d1f1b1d2c3cc4735911640c445983df00ee01c42f8860d11460d641f187350e8e3b6430388c10a3a3f3c2a3854908323e321efc3df0a0223421efc8ed00ee01c428288a308620d641ef87350e8e3b6481ac8c120671a2c34b50318a06115c23f502f85aa0c42816c4530e8a11aa2eac5f30ba940ae80a86aea053115c241501591e601dc03a85f12029409e10582e6a04b0b54173502384160ba2810c167031d407e1b1848291c323cc03b80750be2183430386011146239c4708fe52012175280ec45509010d1e33885770aea01341a3836aa037115423f501986c615ea80bc2510621405630388e70c0223842eac6170ba9404e2ab85e6a0231404357500f83b20cd2806c505078a13da805c5072009175e1f085d720131d9c39850078e8a145c3ad8530a00b059c27c50038ab600b2800c74708d93ffe1578328908f1fa418b8319108e200c415820b1d853ff62828f9c9ff710d42fc83e09fa3156c7e84ff988ae13da0ebc50b1f3107260eb81c901713fde30386ae9feb0b0c19c4ff38b921a527f8c2510bd13fbe2ab85769fdb228c28788b29fd70b541854fe983e209627f2c07700e23f927f3c8471d8620aa7f2c43507c13f8e3ad8fe19ec614ca7efc6050d5d0c06169831d06013d5615783071ea9361639b86ee9a37004c10846cd8a0a13f2334c58b0eda19a2042c1bf0d9a021268cc0470125069e0d3819d1fbd069e0d38d19034a36120d3c1a3033e069c68d4fdf8342067c6a14d818aba179a689c50d03211cae395806099bb3604689817319b93f7601d80929fb7149422e84f69fb306c407a816a8383021436681c09faf03ec16a816a9fab036c7e9c0411d553f462ac802c9f9f1174280851d09ed127609b813f093a05727cdc0ef035205fc0b54f398c023ce207ec16b01fa13da73dc2cb016e112a736c0db00d515962b28f9a9cd739b420684151cd539b673d840b1cd916862d085a50ced3ec62fc86409e4b037c792818300860a0c13f80931f6204a27e6c5110d5d0d3e1a7834d0ced058603a829b02c13f2e1a4836a9f930cbc0d683289f8f10a41c04fc58a263e727e1c059036e02e27b4c02f07420f6c0308f69010d3f060dc81369f7f061c3574fbd8c0617b27ddc0111d553ee62ab85749f6f0aac32482ca8df7016437d4fb58ca21aba7d9c65308993ec628786ae9f5f0c8405c4fad855206ec79d46cf83761b3a094c123025203c41714fab8c6a18cc7d4c55d0bd93e9e31180b89f4b18243574fa381da04fa37ac04d06d51b3636686f49d773de417d46df88563d32367c2b71d75040604281010dbe1b3a7d0c5ff0bd93e7e287847e9efb106c224464d8c9a1aba7bcc7090f2d3d461a1836a9e631c547984f4d856e18d279cc5570bd93bfe01380131dfd3a9e2148ea69dff03dc79c4ecf867a0dca765c1b71d8b03b409b406d807e01b2742c0e103c50d261a483470ced0a1614286ae8f4f1e643d1c7610a611e8607084488f3f15bc35747398e721e623cdc03f1e6d022603880888f2b1a747a6459180ba16423c9c03d1e6d1af620886bc8f230d2c762478f8b723b3a0f2c51103c9019e02e80668f1b065c7be47858d423d423bdc69d1dfd1de61d58eca80c3013c03045d98d3e17622eac69f0ba9175e34f85d68ba71a7c2e945d18d3e17420b1c07302c50dce02a8372810b01c404243b980ee0ee21b8c05506e10dde02a837686eb01541ba412f80a204ba1dbc077076d021e03880868eeb10d4742446f8cf211ba238c67908e111b633c846c849701d412543bb80ee0eea359c69d0d650bee35082fa86031a8418042ff8d420bfa17ec6a105f911ae33c846a8d6b1a7435a46b98d3a1ae2032c05900c91dae3c8876a8ea31e443a847078f221c1a3b1c79b0f191cce3cd87328e031e6c38046df8f1e) (ReplayFast.packedGroup 6 0x332a29ac3d50a691f7e2878f9c8f131a142a987888a6b14d445c880b00fe01f484589030fb319e4169831d1d751f1e33c8e8e8a6b41d429a47a79bfa0bc46a545358a6a1e9c05480a70ffa1f1a3d3c3d5103214d435087ff0fb21f9c3f283150d1640cc34a84bd0fc619e43ec87eb0f4e1f7c21b85c90fd91ffe29a8799028e01e4012801120ea229c3ff88ad0d2a220440e889f01060d641b5889c903b141440e489d991e0bc465f48198a6a02ac04e807f00f20094008807b0a2a0f5483a84fb1ef21ffc45e87e5115a14141b58449113e2204041835908623382400c4330c7d1fee16583328a6b14d47e787fa8ffb074467e47fb8a6a121c3cc8147015602a4053832d0a520cd40e887e1063a1f5a3f0cd4305e237d23ccc0a90e9f008c10d4535890e1a8403f807b07aa229c34a8697097a1e6427d84fd0a2a114433a881d0a6a20043ec87fd0ff61f8418b867919ba10d43d345358d2a1a5c40e80ab013a01fc03c807d089214d43f188b1113a21f4041843119e2334229ac81d0a6a0c5435088190e9d2076055809d00fe01e430685c920ed1d3e33c84bd0d0e0b4c350807f00fa221c2e288d31e0e1d3c3c5855320cd1e661ea8079004a004403e850506d61e6444388010fce22c4450835901063474666824711a9202616583388fc3172440447998a0a121c4538697097a0f5435087e10fb21ff43fd83170cf2114c66e87990e9611ac1ac87f88fc314143568487114e1a5c25e83d50d0e0b4c3508147014e027403f807900fa0c5429a87e1103a19c433a85ed10321f8c45a8083048e2d6467548198cf23e3440c47e18a0a14d418a86ad07aa1a8403f807d113a19e422987990f121d2c2a888470bda1f8240ec07b00fe13fc28a85050a6a0c5434b83d50d4201e403e881d0fc6020c5b68b5919e3091c80d4b6d897a1e643b08531086221f240ec5050a6a1a5c25e8021004619e422987890f3215443a58677108e11ac16f80ff1039229e05580a700fe01ec336852909fd207628285350f321d8435d870300fe01ec17282e90cea080427f8515206e14c40de83db06720ae413947e18d420c5433c85050a6a1e643b087e1114e091c40e8cf116d9206622984bf108e11ac07f82e5103a0d6440c50758152029c04e90751e02141c19681e3066940de81b8532a11f137434b5087899a40ca5aec50b16b9420e0ee8156a103077419c507d9d121ad2838c31d1a5d419e79c88d48fd701fc03e85f70fd5406e79c88b48a6b17f429a4fcf8a2a3de6283807f00f613ea69cc5ed0bde17fc31a4d1d80fe01f479c4ceb862a1a842fb8f7905a605b418a82471d760bfc1778c8d1a7205c40b98d1d19d6053c0f14d5d8ce60b8a678c07f00f603fc0b782e50a6619d428a84fe96bb18245ae4cdd80fe01f42fa8f39100d2f2e03c807d0586421a386c07900f61c325b7c509098e406a5b5ccf902e231ca5aec07f00f2110c200470d8a1a07640c6453580fe01f42fb907c87ab01fc03d850308ae13f20a3cb6b0152029c678907121020cb401080a7026e04fc78087ef062e0b4c1ea82fd0e1a1c1c83d807b004204ac6ae8147179608b417a868112050f5601080a7026e2d7418b813f00fe01e403d845d1f9e1b3427f88db20f622ac481851519ba419c34087950ef60f543d787610a692dae01080a7026e2dac09f458f8b1e19da5b5cf0110e52d7603c807b0cf22d745b788b9107605cc08b8b6aa10333c401080a7026e04fc84184d12101420e67880a70042420c09f508d848e422e79c88f6a1131aec35f863e96db1a8403e807b05fe2db47bc50878c160a2a842c76f0e1d420e8199081863a240a83fc31d11f11fae79c87ea9d771a8418a8ebaa0fb3ce4453507b9e5e0cd26aec07900f632766578c9c99fb0cb419a4cafa0ce33f40b98cae993b32746ae50799f120ce283bc44d080141d603f807b1f1d41c6838906ea0e7074419a507180f201ec356818d1e5e063a837c5070d5d41b6055809d089941ae35f86baa00340043ce50699f1a11aa678c0a7004204fc09b8f01109d327667881751939419e0b7817118f532d60b98cb4a0cb0a9c82f5063808e0252830c69d0bee18743b187a920a13aee2fb82471d7507f60fe81ff0ced417e0f7821ca0bb161c1ba505b81d61b5a82cc3cf0a0a1bb282bc07708261c5282ac11305d1414e06a82770129414633e86b4a09f06b405c504d81be06bc05c504b88520e12824c2a504ea411e0f882569853411c614822d1bd1411e11f8229047a3022822c45d20091cae3958370a0830e541ba50378ec21e6281ac07d055e02e236bc0510dad40ae026802ca02b029405186329fff15ec306860f01311b2e05b80a50d9608727f6c1b101ea04fa7f3c4991fc7109c1c243e388420f8a7b1c1b3060e3ffa6c2c31901060f946c2817c9ebb174c18d82450615389e14182d181aa0252164c2d101460b22697c2470c2e389a479c335030a1aba476c44b0a95239e154832c9183230419c48e189b21a6a468c31b1ec523067d6854e9167143439a488b8f9a12fc28b884706361d147f1486585de34ba423c453097e11b23e6c4530f99200e29987e98ec21eba3e6c4bf0d6e11b43a387aa8ecb19bc17247058a121aba378c50908f91bb622e84f887bf03bc0b5426d8c2e1ad20bdc17b07be1d843a9874b11da23cc25e826d11a2))) (q (q (ReplayFast.packedGroup 6 0x5d40b78ca0902b1154287901e8fa30f142f3419d833a416a3acc759174a2e240b88ba28eb31d645c6817317891d660ba816f171511be30485ff079d0a163e8846f050a1d6442f84370b9221aa3e8c28510a11f2e0de8154850b1f2c3ac828509ae1f0c3e885c90eb21a545be8cbe850b0a14237c69516fa11bc02d822d0486387a3eec6070ae911be02d8057177e301a1adc03306b60182142c2850eb217244488883086a3ff443c42858b92171414280ff0f961d643e884d10fba11bc4578437116d11be3e584bd0eb2205421b846e8fbb1f2c3ac85c90fa213441d08cca88df22ec46784531e0e3b9c2374285850a1f2c25e87590fba17142e487d109a2211421b8815116d211602e805b00ae22ec467836f1a1208b45d5481591ae239446284531e0e3b9c42347dd850a1f2c25e805900ae1f0c441887b09a2055443f81bd1e050a163e584bd00b2015c142888902aa06f40e8822d19a2220c43d87dd0cf2205477d82e9108a1a8418b85c9041622443fb85fb206d33463ac805d00b6007c0078395074237ec1b5856d1de122263ac8cdd0f850a16056805900ae33443e1815503a21f7440a82e505d23f5c444809f00b6015c0078bc902e62e4404980910a0a0a12444c8890eb133463ac8cd119bb17243e84cd18f96134466580b1015a016c02b8529180e310c2b88ccd844a2fc2665c759016202b402e8057071214a46274ba997560e245d44bbf80b2015c1788bbe997f017402b8c8f1cf20eb46274c8f872a0e4c6344b598d161a523e8c7c9086e1f423e5cb5900b601643e58d5505e238625aec45308d52d663ac805d00b601643e584b316b2323c7048b5d1a612d6602c805d0966015c1168c4f16b20e4443f48898b8a17244448b6d086e085c4724c638d16318a647c05d00b6015c1c883ab17fd323664684bf098a21fa646c883098222ea444c5c5111120a6058809f1051318e02e805908aa12da5bec0b1015a1a2c2944b6d842e233a5acc05d00b2015c6318bbf0916313a3acc75900b6016402b87cb16b22efc1788c0696bb122c43f4b598eb21f2c34d80b1013e016c116823d1c263ecc6f347cb816202b481985288f7702c404f84491de202c404f844d0c1211223acc7cb0f7612f45ac84d10f921f5433e85310eb23a2435986190b921f425acc7bb0f9602b405885290b9215fc05880af013e017402d844d0c6a384c73985871d051f2e3dd8b590b8a1f2a5acc7bb016202b404f805b00ae134429485c9089a31741168e129053172422647bb8f763bbc05680b109a214a425e8b5d1052218c428868506de2db2414c0ad016213442948b5d097a1a54337867b0d122d645b68b7d06de0cd40a782e510512df619a814f05ca20525b6c0ad016214a402d88cb117622fc29887591d121acc2c385811c3d2d6618d8b6d16fa0dbc4658b5911752df64788b59119d2db644c8b5911052d7602e805b00b2353c1788e0896b319ec47ec8e91ded1eee25e80b1015a1f243ea87bf0d2a19bc34585290f760c6c47e47bb815a027c02d80590fc20c743dd830d066a059c0f148fd8ef623a63d187ae91ab09d41634889842e2222469c60f0416233681c82e29187017402d85bf117b0dbc70548b58aaa16ca458c05b116208f411b8da09163016c02b8bf904622f82456c4531e0e14c4453c74d0eb1228600a821a8d8f1b1c390839506e20014030489f8a0e064244ec04100d1224e7608380828307ec10d412181e2005416b81208273050409c488d81f2129c09f484d8a0a0ef47ed483586d201242bd48319fae0b9a2efc4250bbe0d4c1e741c983922076286854a903306b481a480f8ba23cac35947ff86321ffa406c6ad031a062c021809490170f1420148078aee15d4026903c8fff17f404187fd8d761cdc1f247f185b2042c17347ed8c2a154c2e847eb89aa40c23f3c04701311f9603f807d1f5119a629a86690f7a20b2334c7e505a614d43f387eb0fda02a4011821b0d422f2c055807f00f2008403e8685042e3ce430787bd0c621fc414682df0d2a15a433b8451106218542a98b7d0cd11fc629a8bcb015602a431887e50fce1fac3f680230436051c053802500fa1a2c1c3832d0fe21a443ff907f0ffa18546ec47ff9a5637e46f78df30c2a122c46147fd80f60c7417c8865119a345c2458d6a8fe301f403d8dd71ae60be46fb47ed97961ef441a47e78fce14d45e587ed11d216fc44947ed8fce17042de888c8fcf14d43f686890fcd1fb62dc86950fd714d43f3c7bd10751f9640787cf8a6a1ef603c807d0c1e082c146479989ae1a5a29ac535109e14d43cc87bd0f9e1a542e485c510921fc405580a9013a01fc03e884d05960aec10b8de11e72374442586310fc7173c6f547d785de368a3e7c68b114d1ef605480a7065a1ef43dac1dd066914d629a87e30f321f3c3da86970fce1f5c40347b589b21ed23ebc5cd028e02ac05480a70d12201431b832d101a187418e8d4705e237e23e7c7d70fca091c68e87ce8fcf02ac054807f00fa19ac3448d388f9f01fc03d850109fa19b434b84d90f9d1f5e18e850100fe01ec27e866d0d2e13643eb47e58f32051c05480a700fa0cb46e982f11a6d1f8e29a870d015602a4053807d10161fbc3f18b5d11fa347419689030c6641c447b47e380fe01f44558083211a051c05480a700f201f464682ef065a) (ReplayFast.packedGroup 6 0x2a1430b8681089d449e88283c1106e4472892c931098624da891c2a501aa0b2a890c30d061e01f488e511f80f601f4187511d85b60b74016511b80f601e40c75119854a09622f0c30b0bc219da88bc60719d544561b19113868a0f3a888c2db0ab619da828c4d70d3528062dc8eee93ff27fc2fa85f70be628023d1c4c30f453d7621889f8941f154c30e8f5d20a1282e50585f70be6283a887c5c51d6d3f7622a84c908f93f6e214837e9dcb02cc0dd8ee4962707d410846658c2e174433286b4811b141c7ee8fdb0c1a0232505cb470bf628324ffc9ff162617f4505510d829e0cd24ffc5f90bf627fa885c137097544261958ee4a20f0354048510586220c341578258a20719cc185510181fe05f287fc6070aaa170c2ba50fd8a063fda87dc68d0ced40f62818457009a0124241501f8c0e40f2795d01f1e5643d287cc7570e4543de0e88190a1eb187433e86b2a19b1a2c33b47538ea64332879c4250ca943c635684d921bd43be00a8f60a13b145c35950038aa618742c44f73a07a1d4c77786369edf15f42bb836720051d4e7b7865c8e973dcc32e43bd8ec21d4c3a5867f08a6145c84e408d8a0a434c1de81671fba13e433886751daa0c342bd82af07e20d9c12c818d011a007440c50ed8cda1a52875c2ef092143a6268868b0d3142e62e48b58a0d319e4834408d811a063485c818ea1cf110c2a550e59dc60ce2871c4430ca943860228098a1bf07742a450dd8cde1a527eec5071fb9436e229846ca07b172432a465b8b8643542d88f1d0cb5407e2a9861d0ba1401607182c69fb7407c81e8fdb00fe40140b3818d016e02d40c78ee5024a0744195501f804e00a480f50d986d615ea86bc045012543562aa85c30aed426e20c909aa1a711940b484f89f1b10641e744719f1a11c281bc517206d43461a58421079d433e33a830ca19b109431b50cb9e5e12ca864c6890b6d431e20c8546a18b02d419550c3854a097a860c2af03660ca285fc029002e049285ecf0114b942ee22f802c838b071405c50b9839e04927bdc3531ef542de1f786aea16b133c25850b38ce219ac25850b181c21132857c4250c6542962e2855521492f162e28bc4a15b12f481950ab8b8a3bba854c67d0c321aca853c0e3059d429634485aca14708a46054afb8c2e187457d50a183960cd284fc6170c3a29d284ec46b091e0e24298478f805a0b74230c4610ced1de63c78778a137109432c4f039e06056a84cc719066516261b785888bb3154c30e85d895f32be4580509786fe16da84ac4c5097e2baa849c367212308342bd508d8cf22962845c61920a141fe0d480b8a0eb253c1b78952963b130c58e5071898a12fc51a506785860cca82ec4c5097e2bb282dc4c5097e257a822c2b10c6539de25f8a64893b1a7434f8a7e838302fc0e0419f837212720b0c19f02c11b1e06486c69b0b17f46c246bd81921af26a3c42f1ced2eae3028d4691130e6c4444ba5974a2eaa405c5051015406e20b905c9eef038c7bb4fe58bf23f927b4c0c31ed1404e283901a8be3140c2f8433f88120cfa6b0c1531ac104e60d581388fdb17cc3f64fef8a0e4112770c6071fdd019e06d80669a87180480945938b26350a631c4c918c517862f08ee09d270ab4749427d8bba0fcc13e8fdb9fb640f404a5005879e00ac1a8900504b940f600a8017203f096405b83cea037059c27d4fdd82ce13e433a83109fb7028c052825900560f3a7d9c2b1017120ce21a8530905f1a7435d481d83b220722f8c1671c250f861f0860d10350f8603b80710be2205c303883308660f8439887670c0220bc3038fb310653f3e2dc86949f6701dc03a85d5107d1b4e153822080031b4c00080090e553ea60f7821e9f3b19cc2d94f838aae18042bb4f0785aa0c32781c13d1f460572773c4250562178c3184d638092049a65ac31913ad32966528cb51ac53aee284847e9d07038c06f854c9cef0e5466e4e7395f23e0c57f4af98c32185c57c48b78b7a2bf23c7c8b70f1d398606d82ce97470c4413a8ed48ef322dc62f877918c922de5d188b69c3303447ee4e1388ae13e2704c1b507bd37d62b0802c9bb30d0c74f433f867e0f4c1db4dd386220cb26b5c5971f8d358606c806a8ac7180c2b183c30bcd3556163860b059d353e16382cf0a1a2392317c1b7065518b631680b70c5d351e12882889a8719ac33881fb1a6f0a9c10e4d2b808e0242665c05919960e3c1ca8d4a9a2f143c2414c5d87123172326c3e90c9933f629f86ae99e3065c06586d699d708442bd4085817e0212652c17502de329266eccdd07420e9c73a4cdd9cba0eb47304cd1803e003c282847506d52f6e2828400971b007c007850917192f66338848297af2f5c5ed838917b1332e02c8057176e32fe1c48bbc91130e4c4444bc58aaa15d242fc01f001e0dac0a7885e977f19d433784ba97572eac72f83af1cc12eae1d283a71ced2e961c7839b073239a25d1c399072a0e6c73f4b8d8a160daa5c5c38b1841239630586ae90bf11e442f847911c92df662a83d91739239600f800f0c1a0daa45bc8b707560eb473b48b79ce20ebc73a48918e423d0c3718f47000e04ba444c38d187d21ee2aa857690f319c433584b690bf006c0078e990245211e2e585550af516d6057809f0c9e183c16545b18b6a19ac2d84845908a35840b98cb2908b)) (q (ReplayFast.packedGroup 6 0x40662aa805d00b645ca46bc8d7016202bc31a48dd85720cca46bc8d711b20174852828511ba017402d8059119e18645b68d351c1a12343e48f0111753fc63028ff0899b1a2c26644138a2a104a448c5ff2261217e283916090571844849480b8c1a40623c6c60310151e2628091b68e57140c415413981da04e2371c69f0f111b1e028889087ff11e442f43fd87fe1ab41fe4033874200cc03040038d8e0e54371878d0016000c395419d80e606728fac03f1e0947ce16082bd017147c60258ed7024513362668698a3df082c14751ed8e8a44d28f5c0e3067147a6025836aa3cf04fc8f2c2d905c9478e3038658a3c3135475d50df89aa437a3a5c74b0ca92c6658c8b470bf22c5258cc5f30bea2c628efc28f051a0af412f51dd816602d431951dba38e0b2a5d2c07900fe100a1c6cba518820e3463240d181a202528ecc55906c215d28e8d1d11571203e2a9880ea3af076468950d98c0e155c40390d8a3ab106422451d388be0d52084c20f0211474655384c1158146e631291c70cb109ae123826aa36f1474376519586c2116424151318c4217a2230c68d08c143668d191948e7301ec03e831087bb10c489883dd0cce1ce2669c6070af6012c6694f0980fe46e2711c10f1e1136d60dd830c99a7181c8db90d8997332e47118cd704ce36da65cccb904c609a46694cb9997209946da51cf883a14a28e6c5b11a963afa8e5c2a504b544566a59114a3933e4427d42c7816e0b1a8e3c2a5055617a28e2c8071a85470e1528256a29b02848a646e58aae15dc37291c1809a15d27b5c0b31ed546fe3248d42858f029416351bd83e209728ddc1b101ea04da68dc0271a3546e61a2802ca36f0d142bd51959a86181c2ab9195002a00ac86c4e6b825e001c38a4413882639aa8dac2af04bd3a0674089d6a367120c8d8c67505c946be303915ea35b0acc10e51aba0ba13f28d4c2b70c6d469e2138380a34b12340ce51a38aae181c6a185ed03e246528d0c3150f09467e1e68d429c77309471b838f1c750e361c68c4ca33b141c2328165233a44dc27e519d8a0e45bc27c83cf02ca3b028cdc6211a85461e32e91870cad042674d919302111d9e3b385d2a3330d0c8c951978c0e09748ca8d429d03286c1238a7c821304241724c8f9cf2323c7404d5d9aba15da8cac5ed0c4a095a372c5570bda1b942bb519385ae0b64016519193f628242628a06a31f06e40ad518d816a0e028c5c4a3092e19da8c4c45d22dd461e20f8448a30b10742245183984212345da518197821234628517f856a08728bec31d151d45ee2188536a0e31fc417382d7005925f6838897d149d45e608782e8967f2a9c55c84c515912cb65858b2d098a2cfa82dc13f02b1203682d880c8003015400051778d1e19da383c7070f5530a66148243047e08bc5fc517581e203cc33b41e7814a02d40f351738b8a1a242d941cf835e14a20e2c1cf038945c62e08aa6916f22dc583516f8a0e13da8b6c0ef0319459e218916696ff2dfc821516b85560b3a8b4c5c1147d459e1ac84c51cc94596302906e9f5f0c7c7d75163a016404c23183ce9a9335244c04d4b8d1a16ba6a4c9690982261a5dbcd4b176e0e546a44fc1896e3f04258516182ce13f28afc50d0d5d457605180a10655456e0e9854e9b9719bc34b4dc79b6a371c2e78dcaa2b30d0c1c1515785520caa2c4c6150b11455633f8f5b0d65454e26c8696a2a3144423f514f8d1a19dc6fac55f1be9451e0b3830ca2870d742414f5b9eb6124289ec8d10a65449e122826aa0fb41f43be510989921a62875c45321d5200e4018ef69dcb154c34286151cc7085c2c5474d8e9a1e5a671c3591cca398c1eb8ce299d710cc1ee4983856a05024bec4c3146520364be895c824b260c4b0411b814a14a2046cfc5228e44f40b391270a0e046c0468ee5101a09bc33a866f05b60b7427e90d108460f3c2948017068a44bc09284d1096e3cbc8848cea901b046c046913d02ce449c283880d0d163c0422e85250cee13f416e9142901b141c35781671dca046c29480a50846203427e81d10cda423a8a3c167228d453605a8448a29744fc2985149857619028a3c2d51daa3b0a4c1c4c1130525f6261897ca00f13148038ed8a28b1a5434d868b09b9450e1e78017024a44ba7aec4351eb9450628b90a8a27f1d843c3506986b241a2137c31104de0c323a0c7410ef943b687684fca27b046c7e287b3150229bc525843514fa2a14046851522761ebc3b091170a614426772818d101a01e4884513b8c2e1a0435951098146442289cc69d0d3e2d2a89bc423079d44d61ac8ed8811b059c283808d09f544660f89118a26715542bc50d58c0e4352898c4c506b210c423583dd0e6e1d22897c18b031e034c04a512d802a00ac1b5512b86be15ea894c2bb04d53aa67978ea8a24f19cc2ad9104a22f28fc53784c514b141de4c68969098a2602772c0a71dc941762118528964701e403f809d015641da58fc45320d117c658f905d0be12c7e58f8b22a22b0dfc2d84b3180b2015c0ac4b1f95ea130459845f1963e130c572411b8236144422b85f102ce13f421191149fbb10d421b8a308423154c30a85d28237144422b83d50be2059c23e84830a2a13f4772811b023a108c2948fdd093644448828673222e449c4ff8a6f225216e41088578a2532a0451f843714fa) (ReplayFast.packedGroup 6 0x1ec1b6845108a613fc3a688c8891f02ac053807f00f647221b6c8db120622e41b680ab014e22ac2fa848f0a521d3624c88ab1172236c04e80250022225c1b58f7d22cd123e34e867900fe01ec27f8f790cea11743f787391192213c25f867f062e1d3424747e58032009401080110046280444946ff8dfe00623b3c5091fed1bfe055802500f61e241bf46378c0a1f922d6c66f0ce616b2135c26b048e1d9c37f45838b720e6c66e431396d633b2134ccab1aae05cc67c4019848600620b0c60d164502060b98cac803316e42c180810032008c88f8f6104d1006668e80ab0152029c00c809d02c214d45e5874f0c6616c20b0c0ab0152029c00c809d0e9e22d434488728103212c0b088ef05f2347405580a90c6e02044248c1282c305842dc807d00f6219c43990dd0625219e05488e302c316e442582f900fa01ec0b0853490970be403e807b0b72212c334816182c20c42425c7bd05f2347405580a9145a3f3c42586370102304a2c1c0a9014e01f403d85b90b06219c4528b931ba619bc34a883a91c7029c1954845908a33d2452c0a9014e19a41914161810219bc0b048678b0602a401185b9043609a605480a700fa01ec4528dd284c709a44338b8f04c62e52433c26504ce2f922c1c8f510e60be447a85b91dde219c040c0a91a3a02ac31b8023043a160c425808090933474424884b11c602062c2808091eb01e403e911f0a6a183c14548ef8152029c29a8322914b19bc7ce48438a52201628084fc85f302747dd41618d2a23ba040c0a90046087405580a700fa01ec5fb8bc9010218d431b88f50ce6374c5fd902f06260be442140818152008c10e807f1802104403c8b9100f62f2403e8bf700aa029c2dc8c311816160447788e30bd617bc30286030ce61a6440288a51ba623e4041808102c22fea47cc07b1792029c01080e901d62e9c5d98145026d212e335866f0152008c10e80a700fa01ec6e983131092212c47ac0ab015201fc03e8d389097238c47c884b0b0a0c745fd4849828e02a4011821d015601f42e686371776303c618858511ea0c744244c3197ee173c6054c0f981e173c61c4bbb8152008c10e807f18622eec1798c00a05f447c9324b9380fa01ec817426997262f8c1348c0c97432e84615826917e9314e4648c4988ba13fa2c1cc530b062ffa609cd1d00fa304c03f8c4918a6173c47b90a511c53dbe3068f6ea4e718342ba4bd98a1e0d8c5ec880aa4e300a423186cd242f485c27b526f8c223a62936c25105ba05a418850918c1e0da48484bab84a22eac935c28d24d3035404952678ab608144055265979614d2931ca63086e28d2930c4df03ba136a92fc1d90a9149760e8815ca4b718142ae85e89cc71a1473145e1a18e1b4c32b44f1861213c42f05259a4a616da92bc2b31e3e495610d81f905c5494e159814084d70c541354dc397da0e646e1525185ae0b8a927c4330c8938e61d08e38a49b143c1b1847ca0270f148094db5836a36d22c4c5bb0b11492e027805100aa2ee27adc6ad03193bde33f8f5b1ded4926229867f0d6e145c25f8f5aa48f1ab414540d180760342922c045207d490e5b78509098e012c23e4ee996ba114c7745241863a0b4c17d523f8c0a0944187830b0ce613cc2f6523d885648b291dc679126922462ae88909dcf192477352398c1a15f291bc511090548d60ba816f192d48ce159821a8f4b0ac412f46658d3e17cc919876f0ba2199433087a4a4671eb435d865f0d6937a620d83849abf357c11f8239045e36826afcd5f044a08c46f44d5f9b7208a46d84d038a8e03842a44cb18cf21d8a64fcc9f02e605bc6584c9f993e05d46af4cf599ea31fa677ccef18e933ee74f80171d5533de6428cf702e2340a67acd0102e233d2677ccef02e233ea918c029027d2c4e01f8b128e9f1d3c05c522f80620182916c2b70c6548ae60b8c13072e3062914c6010d5d489e1cc8de4a44b07f412b522383660c1c07e522183ee166410e521f83fa3b7a90ec0e30895486e05080b50895444e20c9112a4330b4c17e5217836a05aa90ac3610059484e03a80731931484606d8338a41f3c4c2a74d2385da348a45dc2f11175483649c89370a2e250a905c5550b8a15da156c1f7055a086a031c0ed00c604da904c42106960e1a903c2ab1f0212e287cc58106ee43e430f48d98c022362902c60b0511480e1e286cca40303b409d50c7856a088228fc51f218e13da84ccfaf21323faa8ffc2b90c8910ee204843aa3fb437417151fba32600b408282e48abf157c1be85b286a719c427c84fd06a644da25ac6750cde12d28fcc66f05c547de76f8332a137426c31185e6a36f1db43d65173863623728b0c3cd09ed433e157832ca08b0134784471b835205aa067c0cf0e35384e0fd821e9bdf07bc10d4d3188220d041b84c8d81ba14ec8c24b6d8bc6411246cc5570bd1235e2818e12919f085c2c647278e8a1c9a461c55d1fe11f563ea828490eb059c867483d8f9221bc142868b10b6145c43a4837876a179a410c7c9106e20841428517107922ee1778dee915f0e3c73347d58faa145c3e2489990fe145c44c48838a061aba413c2ef05da34c23e4c8d900ba016c3e488271e02220c45d88d70cde1a2477988cf16da22bc1b788c3191a1a4470348d791b23fcc46b5131891a000a849c60b0586195a46bc8d711b2)))) (q (q (ReplayFast.packedGroup 6 0x31c411980df18f1164e2ab857a8823112c285844c80472e242ca80230136164c1558f3a804701840118011004a01fc00c8c811912104463f85971125165602d8c0e8b2723dc63c459189e63202030c0610b2231e41538c7505520bb463d459191ee018405180131d5512961e7850509f10186030843998ea0d261128229045a31cc63c8f8917110186013821a806703240198c7d069201841ca83ad075631fc6448c850b26167c46d8382867f337463a429f818a0182115c0c900aa22847ea8c7118fa066c1c48f44844f228463881991902108c03f809b177631e406d86c30c9231d42c38c8a83d71b0c0668c74833b22840ce801706860d2c1158c890196037475081eb044e055a065c01700ce31e44508c7101960d2c640834318fa320c45a8409053e3214297839d08720cfc39e429f9fce167c5b5422b833a005c75681f6844f12ac67d41eb8a763234752860903631414201419d884e228463891a706fe121c24c84ab190a31b40ce8c750b52167c6458c89003207ac0d88227190506c620781b083d7026c148829703d5089e06e8f131e7e44ca0d8c19700a20324297863b07521cec21e419d884e0dfc2558c6d094a121c8d3809b19da320c0d880c9019a32242cb859119160a840ce82f318de31ec66e83051e423aaa0f5cc1318f106c66768c83081e322c6b58c89019b089c1158c731f1231e204dc1eb18ea1c74641809b081a321c0dd8c7b03720bcc636409b813631ec0db8c6d03d62a5a04dc71d190603240d880cd18e207ac63a805303260a7c04d86f90b2a31b40dc8cab990e14b40e1459583d60a4e1798c74836307ac63a807318de06c40d98cab18d903360f58c750b2a33d2064c0c9019a0a4a6abc1f104ea096267ac22d171132ae1798c7a974b005c79b471d8e3a2e247a08c7303d632aa38ec1eb181d1b26325844c8d7b07f412f4341816a028422640c78196031c149cc7111422e220f5c0b3043600540508eab03d507de11f8c7883d72e24059821b03de3452096c2431711007613a82ca801b07dc63b807503de31cc63682930566123464381bb03d615fc00e812d1902003464180e3174904b60fb81f9056606ec2798dd2803b31cc636848d190e07ac011801d002a02e420e8423190632040068eab171100361a0805500623dfc35e871d025a0032149c1f718ee07bc63984870056008c00e829d19160a4c3678c87091a31fc2d48429070d0a4e14e8c8b052631e467a86c89a7306dc09f4d37a0ca345611b8c728df7037c37d4cf9844a08c463a890398f2036c4814cf799560374481823118f1165663a80d90b2933d62cc8c89014a0284051809d19ea2e24609823518f133d62cc823b19111c4e0718c830812102c206840f190231fc6438c8b069612ac7ed46c981b62e240718c83014608b463a86c919ea0872364c0db171208b463a80a30d9231fc67b821c8d93037c63880db1712065c03a804f01c6320c05d80a501420e54001848d245e121c64386c10d921b1438a871305360a7463d8c8b0dbe18e47c2852899ef00ac052838099eb1024205840d190231fc64384a92411210e0dd85e3108533b606e85959e7e165266ec03f0b291cee39f873b0dc239aa656cf3f1d5631cc00b8ca51957089463a4ca58b3e1b2c1c04c1380ae036c05c4ae98a5a2ba214dc07505363d1a607c22d18e91cb61a78e9e8e3f0d24815419983320e2463e8fd518f208c42b88c72833303341a08055081201dc02b871f18f20a54607872d0e7e3d1c0cc819b032e065463d8c8718da31bc07a8c130876314e642814b1ee1304e03d84090c7218f464586cf202a17341dd471f9faa31f41a0840918260dcc38e833f8e3e0cfa609c0db0afe3cfc7558c73002a089469b8c74981f10241a08f4306e62eee2bf823118e63cfc051905f16d50a561488293052a0a5c63b8c752442322a5d3c6f303852e961198c7896d708a463a4a01846231ca450cf2d18da280463c822918ea03641778c7b05662282500ca01152f0bc463a4a0181b2240a47ac6c311ea31d2450c8a11d55240e8778eaa87cf0f9c889461f8c3e0f442e683ce91f313cc63748f7847a2e2247acf890b2b0894639458f8b2a163a477c60f108d238e4718c41072a3992471c389071e316a0e0c171006e14b40e048db893e125433b44a9894a12a40fd48c9a2fa2b5a45cc093050d22d645a8d1507b2320a45ac3db07a6320221dc40b0a5e0e4421e43b987a610ec2e7873d0e3e0ee2455c04b024d10ee1e9843a8daf1b5c363800b06e1209e4138db104862f82413c237047230223f0c8270fc1229618881b30615213e33b83030bd9177e2ef869482d703ec0b545df8bbe213c345866d083a14a48a681b52405177e2ef869a90cf1a743508a968bbf17fc7dc85ff0caa188c2ef81b510ce17fc45245df8bfe22942ef85ff0d5e11d45ac84dc8bbf17fc32a86230cba136426b84d10a52177c4558505225a3e0c2ab8f3904ea465c86e8db4915717fc32a84d70bbe43b2452c5390d5d225e1ca83891889177e1e285df100d219e5ac8528909f14ec34d484b88aa43ea3f7c11d0fdd21261ab92728fdf144488d47e58a023fda37fc60d0dfd1d366528cf68dff143c1b18ba486db2e4c3e7401987aa34743f289030dfe236c03f807b0032145428b8c5280331f9447b80190dfe123c28288b900fe) (q (ReplayFast.packedGroup 6 0x14ca31dc63b0d821ae4363c4bf13e21b16780891c8d87180c74c45938c02164a360c52b23211ae64f7863b898a14ac8c884c3140a3c0449043f18aca3e821dcc3f10771189678c86b88817059c19640038816000a30fc6470d5d021e2ab80cd0c1a164c3c681f1008a09ec043461b8b32431a2e9c319062e277a2d4c05d233111c633c84708b2b30fc1eb8c3c806f00bc01b803917cd16461a7837e8b0b005401381228ac7036440c452f863a2aa228dc18d0086062a0c7c049008a063a254c0f321750bee2e9908505f5129e7e8820b0385125e069843d8086024a21dc34f070507de10586ad03ee40e4173443988ca118c74d440fa4c629721f8c22f104d0ee6413822d044a2fca1dbc6030fa10e1e015825704ba0ac42b143759fa215e21b9c60504a20a321b8c4350c7d0d963048e8a86932f7c2968c68867f182c161865c85f318947d3429fa3260b9a14dc5790ce60b9a14bc3651a2d0a56284854e852717e4834426b9d9a14a2115c36f0b19089e47183a1189908463058611089507ee22a924c83ef0d841b4847b20e107ae2f982108387183c2bd41a39fda0c320cec2471c510666805885f1b6a41720b1c1bb0a5104be30282510bd9033e08f903d204903361e28fbc8137082408f82e6810f024405180d71dba0962030c5fb0c2a154c1354041856e413a019c0d5008a025474c8f4a8063256418e8944800b103406183d702c61ba4373872f0da20edc002808680470fb481f80171f1900363168635084a17b2004c0c52261001e1f89062800303340008009000e2e240718c83181e003463f8007171210342078c87191616a41c3400d800e102c20b84151906322c0118c86800300c41a48c75000231b400480bb0146001c5c4821b04423c7c6398233047631e464480e301be167c6418c7118fe00340014031800231b463d8293008231e463d800717123c746398031001234dc0008c6d01c6320c0d180bb009e08ec7b082ad191207e463b859d05361b140194001819a12a40038b89000231d469b868d0331000604d8061026e002406680df0952001c09780cf1e6a002406680df18e2038c64184a9090e02ec0038b8900c20e54205901b1a620dd46458c810afe16146448ee718ee0a64000819b0b2906660678f35001203340718c830952121c0518007171234dc2bf8141094e31fc3899040825f05742508c7e819f0334254800717120d2463a8d370d1a033c6428497025b07ec7b040cf8012001c5c480cd069231d436080e319060eac14f8f1d18e503360208c7880130024020c00711ed00260038b8918f200246448041069231d42cf8d368083010421c40cb8896104475740418082026c02d82a70e9d032615282ce803b0a9400e40c7854a2352020c0410872031c35682ad1e3a0a32063c009016e3224165800717120d2463a8d1500cf170c8324041801202dc6448007171201047db82cb0ca6193c11b822d18e631d432d90648083001c5c486af05023452005c64922d500260968007800e0024052829718f2002c0048007191203343658c7480173e247e991328013001c64481f7000e322400c809b01b607aa003c22b190603244508c7100ce31b40cb8051019e31e414a80411916001c63f85971ad60f8c0658c81190e415c2968ba6800f08ac64188a118e20664640806718da001c2468c87001201cc47c4009819e31e414a806718da01444508c71032e08ac64180c908161c543798007091a321c24380411916066464084250136070c2958528800f2284638806718da08ac64180c9019e31e414a840b032e1b1c00386d719e20e240058c7d06ee3f4c2bf80a304422a5a003c0cf18f20a540338c6d0456320c20588a118e2065c06486c70082322c0cc8c81084a01d4003800918ee04bc1bb82b10bc61b842bf86310dee089c6554041819e31e414a822b190603244508c7100ce31b40cb8051081e18f40638c7f0082321421d848b0e75010663f822b190601045b540c78456320c20780cf18f20a5406488a118e2019c636819700a20674643852d018e1bcc38a8075045231dc1568c7480cf019c641822b9e8233dc63940c7818e070a033c4a9114231c4033819b032a321c63784ab18fe06642c8406781360a5c63c80db05f208ac0338c87084623d2115c8a118e232040cc83b918fd019e14b8c7905f2026c2978c8b0456019c1a58ca5067d08ae2068515052e31e47ea8c7d01b60dcc064842f0952121c4508c7f07120cf41b887211e861d5439f851b087a186430d806b0456052c2a688848a5f10941558c128953018404d813e87730a5c63c80db19590dce4508c7100c214b42978c53190d0a5e5b5823118e6015679f80a31bdd01064508c710332320402a8f43019e31e40208c7d17760872020c05700c2010478481ef1401087620583891d9d033e7c48cf918e5015606788a118e2066464089030dee2284638814b18da065c205805501920a5c0e18f470a5a01cc47c8c86819f228463881991902102c736806b113a01a41b98c790146029463e8015002e1c8c7a182970c7a0e2410e87570e7e033c2bf861e86e7102c035889d00d2028c63e801507120cf410e857f06e50e1e69b842718f20ee41c384a9043d0ee67f38c8507560324015833b06860d2c63e8c810812088c8bf8c77191618f41dc4595833e321a14fc031053e) (ReplayFast.packedGroup 6 0x20062fc88008f1f44443c743138ab607bc2bb40098826316473e8e6f1b3a00246a8426984d20c4a629c6ad21ee3552626c07b20fd09a6134817502de3252607c5e723bd1c5e7c4833d94d60ce210ec52922dd00e61ed803907120cf438b821c977701c403b8ca28653029c5c98328974f01d40388077199d2e267438482919f01cc46744658cee118e232846300592db618b8a8e8e0f0304080c03502010bd638382f496d7037c19782cc96d3429c05b86c8969b358c455857a96970fe468c4b45862e26b2182d18118d105ae0d9830502d5032e32980e31f6e107c0654b4386660ce40ed80408faf0bc43eb487990f23ae20d2c19b034a34820c4c2f11a89040e081818896833bec192471f806a0304132810082e706dc0d583351ed504060748173020103ce33b82e501e61c7a364c0e308991b1e36486c6952f031405e8cb28803142c221865d080203543934a7f84a2236253ec66f0ce616ba393c4011a560fea1d8c4c11db21c9c1d84a7ba49a19c44054a73926224e42628934899313240fd4a6b81b23cfa530c5570ced29562f9865690f3469c43c49bf8c5636024d8c9b1063a26fa3fec4550de111c6658875b0cf20d6421884c508e214dc0ba87fc947719e45104a298cde19d435e49f581ee34e24d3c9f5134d2816704871b0a99280690b84fc93eb0c5c50a49f389963afc1bf89f1884e23e24f7c31d0d6d27b618e877a8de7041c08a802c81c30384379458b8cfa162a39fc6c30e7d0ef626083bc93b719fc84e48978726225a1e0c3c124e1147e280851e933317fc84d48bd804e22f223fc50908fd1b0607186c08ac7015c2b1497f8c223bc213bc27722451e4e0a88792928b143c8a1414385864812031c14300c524f61548fc88abf1a342af4903884a2db247cc5031ff1125e0c1849691ef18047dc48f580e2484a471c4552485235602b91f487bb19e41ee48cf882a4692460c689212d22f6009919c916b17fc8dc465b8c0e196a450c343069a120a442c5e70bda10a47d9480d80923c12019c27f00651fe60e583308fef142c2a747df8562178c7f44227844e238c1cc8391071630fa113c2270fbe0e941ce8c4a8fbf39741d58c3a844f089c72f47d18a12134c2a3443b8cd619cc21d47a3856608823bbc60b20dd1d5e28b88fc8eab1a2c884473fa4de0232389c5bf0e7d195e53e875514c229fc3898a6b0a2e195c53d87571475195e53e85c90cae2d645304657947629f42e48a7f0d02195c309871314d61ddc84e87af077a2954828893c8caf181c3d190ff21aa170c2aa86570caa3c742d88d4b1bb11e8e3038a73042e29f42e4901f0bc228ec2df86950d1629846f488bc8f3b145c18e87948e97228c3a580b511cd1e3630c86a48eef1c4c53584c314751dce2828fa484d706bc13547578e2629ac21b87570f5e45048558a728eaf1c4c3d18a6a86e317e41b8475594fa3c0449e47138e2629f48a9893c8e7f1a1c3aa47138e7e29f438985150fca29ec33d868b0d1229fc5308a73215218643d5876b14761d561b788ce8e7f29f43f28a7b0e7e1a2453985bb14751cfe53e85b90d32136449e473d8cf2400223fc4d308fd1cee28688c1201d1c8e2868eea8e4310ac319471d8c1a3a2a389c71312791c56286925e8e2728a428081dd0e261522354c6a923fe0ce2389c4d914f91be618c85fb0f391bce20f80408ccb199437846e98a12437a373c50b21cd1b862df82171c15089e1138e708daf17ec89446d19a06112c2a346cba35a088c18546c98d922d0c30e8b468d93185c30c8b408d8f2d145a6861516951b16282860d07820d7c20146c1883e1b222c5c5530c3a162a35cc31901063a3c13946a78bda179c15886348d4b41f431f4125901a04944bf46658a8e3aa42a446618aaa43ea32fc4b701da3f02067c0cf139919062de8ee48ba31724236c6070aed033e36289e10c8227bc4f8845301fe033c2278ec3097a276c350891d22f2266423683171e164002227cdcb05c50bf6269869a819f278406786010cf227bc4fd86af0a2211b44cc40cf93ee19e44f785030d72057c2e883b51ff2033c17e89da819f19e44f7850313ee1b1c22b86b90ba20ed47fc866113f214543fb87f913f627343ef89ed0d4a197c06782d502d2059c7e880990cee1a244fe89f50c5a16f45b483d7089d0bf617e831d13f90bf628a86c70cc6197c35382fd0e221ec435989fc8cc319e487e89ee8ba319e44f785030ba23fdc4fc45d193ee1b1c35386a50cc217443bb87110cc627ec33c89ef139a1dcc3b585030fbe1b0412289fd0d8e2734353866506363fac18e89da8d8f27f430989fb0c3a185c4fa89f90b8643542aa86890b5e181c78e86568d7319e44f789cd0fbe1ae2360cff713f21fe43fb84570d72057c17f89db019e0b540b48fd10cee1a244fa85bd1cc51ae622b88d709fa44dc8ca8641822e2472236c46d0a0227ca236c46d0a0627ba236c6c70d8a27c422986410cde247435c846d01fe0b944e646418d8a27c422986c70d820f44295816d0d2a1b2c23685c501fe17244fa89cd1eba111c174820f1f52026410b864102ea3302365c6c508ce14ac35c908e8d8314144f646418b7219042e489f91eba14dc3af89fd0d7e18641b846b99e0227c425f87430e8a3a243ad89fd0a2e44f435b46418bf217244fc40d181a20552299c641227e))) (q (q (ReplayFast.packedGroup 6 0x13a4818847d00960d8488e86770d161a2429486df0796350a277c6a3060e480a274c69d09ae25aa235c4eb03760a1434f869d160a219c2ab846b0a0a0f143518595076d11ae34e8ae7050a2bdc2b28b0915be111c21a846b09d22e1a235c69d050a2bdc5848adf086a111c34f8b050aae180457384eb0a2a159433384bd10661d6c3a2846b06ae23dc5e286910dbe196c27785e68d47180c1e280cd0bd6157436f44eb8d3a1a7c58283ff050a219c34e869f160a16d422383d995ee2c242b28ae707b213a625f896b1e022bba1ecc69f0d3a2c142ab8ae715be10d443386670d462e1c0f48507138a0f641ab846b0e921cdc3ba83e5076a020c09789fc87b3003c34f869d160a180444d886711ee164c5e28b830d22196c27584e918e22e1402283d916c5196e34e8aff1c26085c5bb41e98d3e1a740f445b5a01a404c33881e48b2b10ac1838f908acb1a7458540b18a0e02c21ffc60111050a1634e85010d3e07a69148b048163003c0b380b12016046463841e58a0a0f14066922309f50326007846322c200b2058d02505aa059c809818f202e44ba057c00f0ac902b62808548813f132c818405d891a2ba202dc5051f31016630681e880af0d74788401f81be032200dc595172d003e00780ad0f7e16d400d801f00ae0ba42278ec310a2134c094865b11ce403a02bc01f0b6a21443db401f8b6a0a1428a801b0f7e007c1718bbf00ae322419c40578b6a007c00d82e3050a14545df844f05d202b404f814f07fe13743f981e2803f16d45c68820803716d400f801b00ae421c3e240578036007c2da8057228a318c3e2405780b2082c2da805b050a14543df801f015e02b404f805d00ae20a42b785c90ae21abc16582270672078c0f2818518fa137202dc01f0f85006e00d8487003e16d402d84d30161016e243801f0b6a016c058c7d50f91016e2da869b0d2e19b4435801b8036121c44c401b8b6a2e2c02c801b0b6a1a5434b87bf015e027c105856f05961abc2a083388037016400f87bf0036003c33782e5024614340ec8c8080b31edc00fc5b510a20a1428a8f01112a22a446588bf00b2016c34a866d0cd6007c66887dc80b717242da405990fe1f24058809f00b2231422684370b76016c17887d30ae2354a02dc05d00b6015c70a8e05191a300a475c38f1bf9232e80c85b4915316d44288f01113316d414287c90a2e017402d8899203223c4465836f086e1b842e488fe912b16d44288f010d3616d414287c900ba015c4148571044e2262435c5710de116262a985888faf1f5c6918d2488df082c3078d5c803f02c400f84f708de1aba3e9c05d00b2015c6658bb710d635323ddc1e30671196e3df801b001e3d2484081228b6b22543e987c90b6a196c3dd88a918ed1eee3e987ba8cb71f4c3dd87d30f9222542da865b115310c428288a88cb723ec44a805d00b6015c6458c03189608bc62f86490cb631842c388ea9917017402d8237045a090c64a48fb8fa61f2444a80b1013e017402d844d11f610dc2e08c8b046e08b464acdab1c2a3814646c38f0ae237f2645c89511f61f4c3e48437013e02c4226805b00b2015c5de82f1180531de63b805b00ae31fe6f188b1845a30922dac05b00ae16d4614879f116116d6057809f00b6015c35785b518fe0ee23e9c7bf0fca140464581dd0fa5322e3df8339015e027c39a82ca91733e5c45c4c818f7e02bc04f8c810d5d32263df80ad10423b0c643c8e70669321611b822d1b5d320e6668c0699030ce463fc2811fee0b2a63ec2e5177f017402c8bbe98f718142f448b198f608b44584c7780b6015c637c23d18ed232e02e805b11e2232c3dd821706de38125c6cf010f6d2e2e2e48ff70d2a2e34437c66b0fb921ae1d08bb884e7020c139485189b2214242dc23d1bc521463df805900ae07740ad483d8a0640a2408c11d18dd1b8e2fb86e28fe704748d89236891734f471f848b1c8d1efe4088851107a21ac05880af013e017402d805900ae0b3c3f98b8b10de1efc26884d910b61f242268285086e460c63bc22918052e2e63b80af107a027c167885100ba016c116823d1bbe22c41c785711bb91fce057883d013e0b3c428805d00b61fcc116823d244e377a3f9cc77015e20f404f82cf10a221ac02e805718f615c410587f30576307c5c58c2698f7015c458822517cb08a45f24c77907a02bc04f805b00ae0b3c614486385de0bb46994189831237da41ec0af015a017402d805910de214441e908710b631dc344832b10c60dbc45dc8bb1a7e0bb46964c779fe621ba41ec86f107a3fca639c5f30c2a18fa638c67508c609541884b318cee0c2491249f3862a0c5c4ce48af897217a2450cc771de60b6433a8c71022e0ba44508483009a465401648a191422cc477986730d5a11d42ba4897912e317c4578e749143045c779867505b231c417488a1208a31ca450c11705d23bcc33a8c7705b219cc450857106aa3a6a450cb31022e27cc28188a098f3045c811493d9f1224f40aa49839bae08b460c45b3856e0cca2d6c6730cde19d42d989830b5931de77a87ce9663045c1748ef5166231dc04e81471e7e056263bc11705d23bcc33a8481009a0b6463892148563179c2f682b1244931d61578a2898e7140c24148979a8e225c62840d19fda0342638c2d71de531be288848498db03640a98fd30909) (ReplayFast.packedGroup 6 0x31f633382e28afb211c2be4c7786fa31d62718fc098e7081c17147f3886229223f7c7f30fde0d840844b8b851a430c147486b97160b547618efb220a083c4354c719e3e0ab47f54a2994520a224e2c43718e50b6e05982da8fe3202c37f89c517b1026e3f884a7038619cc04d44458aaa1112058cf790161000e06280028b2b2bfc2ca41698a1a05a2631c50720412dae1548b6a878314141e048bd805222f257fc55915fd2eee0398bba91df0c0c63a46cfa1fe23ba20bc41721f10f765c986ce83430d641ee4005834200125d5c60517551b9630086e483ef1ef40fb44a78f7a129a2c4c6830b1104260848b6e93bb012c09449b3a402479409d499b93360c6418a89b29337277418b899a90671554425411d823a20cc8a84c4d93ca0c644dd4bbf8d1a19cc5df866698772e4c16a8efb0216210a194c0a906512efe1be85b6928b045c8d891e0852f19d44a282d7110a0a5c3334b9b83b214348b691d69433023450c831513a91c868ee872122152e3630b89da9717081c40c4b898376239a5c3c04505a309fc16841ab83560cd24e4c1dd0f6a267e78181b702b5265e4e48997062a267a5c2c1dd02b91d4e0ae80ed02b5050e305875302852e0e13a8fea84df36d4137408199de48d40408d5896fb05ac0d983df87be0b925bbc173066a06ec25d4b6f85c60ba408c866696cb06ec0db84b296c70b547618fe90615206616b881896bf072c0ad49c986320c5c4e448898a3a1992288c75305110a2e069828a83230d8416b888481a3144477c811103a20644068818a8b07160c4448c3b073e312a5abc667110a0b925a9cb53160217dc4fc4b538be617ec4fb4b43899e1c524d5c9d5063226aa598c6551bb216c237ac6af1e2a141437a465b86421a8c0ed865a965b0ccc19a81cb08c50f4e1e9854c95ff0d7c9394aefa2ea048a022c04500920642574c36324e52b9e2ac84591db52b7e00688d8950f483c0ae44e9866a1524274854e93fb183c8f749c58ab2156c44249b7816623fe05082ca9133140439a4879844645fc2f446f58c0e1f7437a85768ea7435c1454609820a0fc219fd093067e038483341fb899607ea222c55910f1110e222843f0171100644c860908861d4c20047cb88a6145c77b87cd100603fc09587ca91f7195435684f691e3235c21188c49197055c0ad803d1d450a5626a81dd0529120e0aa8fd30905231622b850309fb280407784fc8237028408d48bf88ae19da454d02d0f5122863048400910b047c44248998c12438a44acfc302b51ae62fe86b8910b042c016487f88a60c6439e487588be1efa435c0ef0245219e0d68f2103c5199622a85090cc91ff626387fc8ccb2dbc26386648fef110c3fb46e78a1a07647a4900f1fea239c0dd81b3103a1b9c0c6851b207d217e1e685e690a3023c289818c8e770c7474487090ef6145490c815f11ad1c560ec870d0e761c52315c6290c5602e2297c52f150d213e0fe825c908711543df43d3814a02d40f0401b80362df41e983db173520d68c68ec4906704748d848299d6a3c5c6894821814e02cc05a81b3035a0b6c0e483f71eb520662c282e6812f035404b400f801e2e22406c00f1899119600784648fab003c5a1478f801e1e3a3e9c00f11411f26007880c81e7003c07946f3801e1bca3e2c00f1109038600780e08e77003c39d41f7801e07da1bac00f06e90a7e007829e8873003c21c44a7801e129a254c00f0951072600781c88f87003c6fa47bf801e453a17cc00f05f11ede0078f3c8eeb003c8224041801e01023adc00f1fa11d3e007874e8e33003c8f946cf801e4262365c00f23f5071600781c48d53003c7844109801e0422351c00f1f5d199e00791928cb7003c8724595801e3dba2b2c00f103113ee007871889e7003c82644f1801e40d2275c00f0d9d13a60078fac8947003c7c5446b801e3cea231c00f1dc511460078ebc87e3003c74d43d9801e3a7205cc00f017100b6007802c86131dc43b44307936e0c644f040fd81fa13ea16dc00f016a486c0e4425588a213da0f4c6bf0d5105a626c915a81931a7434f8b050192016c87e869d0d3e2c1406485ff02d20b6c1a341698d3a07a428389c515be1a7c58285570192219c0b484ed1e72466c097825504a60c2418389fd07b22cc40418b5f08c63b84345905f1fda0fc2231c69d0a02219c5968b6509b6128c36583f196a60bcc5ab41698d3a1a7c5828557019217fc0b4880705b7172458541698d3a07a428389c50a022b7c34f8b050aae03242ff88671e72350c09784ff0c4627f404183d902d23c1c52041698d3a213c421868b09362cb45b2408b801e480c0b4900d078a17fc18383f10bd61b3c222808b17b50a161289103025d0326007869d10ce1a7c582846b050a115c28186010aae118c44d80c905b60f34279912085b7003c22b85030c02155c231923f1e72350c27e825504a613c42158169005a18d42d2836106a9032634e828508ae140c34f8b050c02155c231846b1136219c86980c905b60954185446386d220d4241436781321f9c0218482850b003c235869f0d3a2c1444d88670aae0a141e28fbd09d20954043836706be118c016816924050f6604c87e7008a164a142c285088e1a741ec44e990ea217a166d1c701aa0b32235c00f0d3a1a7c582889b10ce159414284eb037611ac22b85030aae)) (q (ReplayFast.packedGroup 6 0x81c105857110fe0b940ae815905b2072c09f487f81fe0b840828c95044e2bb44e18ae510fe27ea64ac59b18cf0d3c760859098ab0d6c84084db041e082c22383411e06076c8588091036310640d84c1186b6082c608886b132b26044ca89490fb224a2608c35b0ade40442a5820f040e082c2b885cb09b62e8c0e581db059602a43658c1100520b8482d4c1189b60b9407f8c11044e166c1a74c1195da2b94585888b15e92e8e0ad81731e05152e1058f7719ba02dc38e86c886b7152c1ad8eef0d2a19bc1718fa9182230a434d86950cde0b8c8a282e50092048c077866d1746315461cc541187131565ec88fe9307260c62a4c118a960d6c34a866f05c60b947778fa90c5a1a6c6668105029e443419c82a9181e319c64a8c110eea355c62a4775840e1dd262acced045e225a608c5831d7e0e14052801d19da31541cf8c10992b18b457d8c6b045e302a633c62d18ce082c7698c9522b23326121822d1c160e5470a4c958b063afc4c1c243045a260c71085cf1c1d319e3168afb0486315e1168e20981f0aa422380e312fe0b2a2a5cb090e2e33c21adc35b0b8a18b42a54be7847a08dc1168da08a970b8c227867505d23b0c2a58335066644347cd80df09ba3e4c2a084f88a970b8c16b821f089e19d4174816b11de2f9c5ec84dd02521c7400b804b008623343568c0f0a9630e629e84f88a970e0c2a59137110200e41128896981f33742a2833897cf0b8c761867305d2113c089814f0672303c47f4267844a2fdc1338b9080732fa45fa8b8f17c22fb45f385870071303611b822d1b1a32dc6d58da51aca05c47b44be397d62fd42e78be293eb2fa45f6838917cd226e4fa8c02910f08dc1168da7072a36aa440c237045a36cc6cf85cf1b510d6e2e2835a90fb21f444388810f9a226a4facbfd07122ffa4a3c2e513ea0552433cc2b0b9e30321adc2010ae2082c2b7835b10d6219c15c8c17066a037c16580b3016e078c1c287e30a86089c4b38963123a01844a34c17865e23fa433c86b06720ccc8088866977b13743f1c5410d5d0d6e1078207041615c466687e31e9641944678a9321420cd406f8fb7059602a405b8afb0d962b8c014813f06b50f6e6fc82ef1a690d6e19d8bbd045a33247008e17017a0f6c1ad4bbd98722f0c1798c0a95270cbc4cf8207041e082c15482cb013a1b2c01480a1065e2a4a467cccd041e081c1058571119e0cd415482cb013a028405286cb186200a4549c13f02aa0b8454948cfa0ca3d2c666820b0ae2037c19781cb003a0b2c7f580b705220f7c57183850a5230c40a488cf173308b4475c8eb07420e546fd48eb91d63812467c8cf173233dc17682f1071234fa5cccbbd05de30ca5cbcb97173a0e245cc48cf9722300c06188ce8fc7081c19991ad0fc6305c3168afb047a08b46f54c178c5a2bec8518c2a8fc70ce41038333235a15bc105820f0d5e3b4c0e58ccd0ad215c460b8c4705c2053c618862d016e374c276823d045a37443f18de0988f0ccc6668efb05ca19a433a8667192a332c1c2823d045a38ec1d08ddc982f15bc199820b041e0ce40ed80910d5e3b4c10391ad039633342b485710e3e0b840a7862d186202dc6e984ed1ffa30442238c55073a305c63385cf18ad30c65718385044d1c7e19c81cb0666333477d82e50cd22df433a866713ea32541968cb319960a441c28c310e3e030c4678229187b307c1c48c20919f2ecc5e48bff119e301a618cb9104522e5257dce7315f5225e6188c008547302c1518bfa8b07160c44b4c119822311c2e78c3c99ef2edc1778c2c99eb0e841c78d4c979f012c02682e88e3f30945e78c150e3e2eb2678c44f02a20ba2677c33918c3219c1994c5598c231542e78c1499db316460c85cf18d533760718e7a99a3185c3524ccf931a130c4c34b099e663d3c1744809816e0294766880882433c747b082e302420ba24bcc67306a91d1621b86450efe1d1489a8ffd12f12bee57d8b088f4b49a4469860f0416303c8968ec30f4a0a32607c8d30c1e082c14f82c10e6a0dac1a28b4b225a3b0c6074ccda10213642278f8913912b8e36490b106712a4e34882070ad211924fccb0915c62a4c3ec89f8999702dc74b4cb38376058c05b832c995b27d41724caba2961912652d23d24b12a6617182e500923ac21f2c2ab0c6105de0bb83e48d43114c44586a11531328e07f8b498fa62ca489c873c8d431a8418b873c965f085c5924b21897a1f4c7808697089e19bc1728b3513922c7658e8aeb15c212fc5794b1d963a42542608b2e963b2c745904b1994160a7c58c4b3b95d62b8458287cd15e52cd60a69078964f2cec59a8b270f9a2d2264ac4471bd20fa41aa4c8d91a611e40fb4bd991a6082c4eec9dd05d12be657c8b0491ff0ce419a88e7055223fa37fc3590761041e37f8bd91016041c08a875a90571bfc08b8296894f0c74845400f97b20d8c933820d001d0a7e3de820b053e044c08284a706be31f214fc20b0c220b9c14f867322550a7e10587bd05ce0a7c339882a87bf3f5c1ef4c8b8aa618747314c898c1e220a636c60f20dd2a1e2fb85f313a9121636c8fd5051d116e28484d5090a116c6368a8688b7135475d815d02b2116c0e6813e83ef07dc3de820b0136409c8ca83690ccd165657f83f10b29211e306884724710a5e14b82e499033b0c7f58201224d) (ReplayFast.packedGroup 6 0x3e322d5c5ab18060e445ff45ab87320eac702426b842e2b620d8c1b1045208b461341b1980a08f46f2419d93023012070c0e105e20bb46a040e190ca37ca048cc051c0e0e5470840618e2e1d12004c0090e8a1c5c004405991d6226a004c061001201640d880090122113c2e5806100b2277476182e917b2038409480171606089c1bf80b7014a332c3fd409180c2016400481b1033a02420d8c69b13210246030809100b22642048c05900121a5c336866f05ca012409180ef17b221ac01488ff1d9a09ac25284fe80b3002403080590122201458e81b100c23b0c4cd82e901fe23b44ff8b371652114c5a441b1812201640048061036213f40e583f905c20124082820710fe2c0c3bc85ab0876456435045ab8aaa1de463385ab0b4a1a841a18ec122291a869398b151652459c59e41b18012016427e81cb03620fe68f38158836302442e582070012018458e820f132603fc0d8805909fa076c2b883330a9600741138feb13822bac5708b530d422bca0d8c00900b202442e584fd0ae215bc107820700c20c6c0d883f9195a05621fcc0ff1326089c59d409180120184666844f0d2e1a6c887866f05ca03fc0488333119e2bac5708b0511162bca048c00900c22c8434d844f221e15bc35786970cde0b9407f820f00b213f40ed80910ae2072c316898d199a0c6c7698b3b164e30c405b8dd309da3bc422383f9164a2cac59786191c390fe66718b0f162e1f34586405984160162139c20b089d002600484dd07f227741718ec305d219d413988cd0d5a23fc29e8f9b09f10fe600484df09ba09cc1fc86950cda19bc172820f10d6048c0778c3911fd0fe6139800909ba15bc43583f90fc60cd21fcc009182e2ef419c427397b2002600482e91d8609cc0a788fe84e7002402cc2e305ae19cc3378ec307f1002625e8061040201641ab8bcf0e3e082c10380091382223c5808aeb15c227dc5a986cb16ba0aec18c8aff0e922b6c3818272801301642b980090827404426d400984161c7c02c8bcf00c213647778695131a4564336866f05ca03fc0828145029e44343ba833906360aa46078ed31e960b2c5938ba70176046c27b850506d60cec2e0924b191e002420981a507761cbc36d82150e7b3324604471f8ae2016625e8061041601644e38b371652136c5058a0d08a61ed40ee83191946251a02cc05900c2136477786950cde0b9407f814f221a0ce418d82a90596303c59d80a5070a160a02cc4bd00c2016458180c913822bac57084d908a619e4579820b13ee2d4c18c873d01fe3bec54886870f3a2c1202cc06104161c7c5a389c71652136c50690811e96152c02c8b1508660d640418ce08e3f15bc2b4820f04162f14467833306723ea476981db029e02443578c470e3d265669c893c93270b840828c94931b3c7478f8332930f0dac22383430ef10fe60e1860f0d5e477c02383f9169649a47e580a3145126066ff838f1c0d1a7e051869e8d9f1b3c47f469f8166078a0a6c71705d2044c0a6869e9293420419884db133d23b6174811305c60b5c76188ec900b420438e8cdd100921fe223906d0b2910e61058b7d0a6a32cc21c84fe8363076c04881dd088e06c485848058a023d9227ec99f17460cc21adc4db033b15bc80840939a7241ea030c09300c20b8c1748673033a04a40258578833b018417482e305ae0b6433986751d86024c08985791aba1aa435684fc80c3024c1ad806109be3524237886b237a25a44c98929129217040ce406181260d6c2378207041e018484087b503ba1c5c154894705960b84082809d0eb620143478464900b024c237806121021ed415482cb013a1c5c0ee8947020a083c3ad8ed31e3a405443f40618e2e0d6c26d8093100a01846149257066501860ed84db041e081c237820105720cbc78e82cb003a3fac05480b705561b2c364855910fe0e143bc8b0715fa27ec0308a9490ff47344c14805900a267c198480588de2e8a3f3c27522311e9620d86c88a8f267c19a40938126151c3a2c2e9007a3b1c34fd2111d55151e38b809386b6172c2dc887f05c63b0c17486750cde0b6407080930252137c5ec80170096282c42788cd108e1ab434f8547140a44dc402469f85d204a4021804b1a92137c57682b90d3d1b3e06f81e301660b2a34fc9691326261c4c087451319024e1ad85cb10fe038417182d70cde19d41748ec30d3e2c6408987a5139217c44ca86cf0ada024c29a884f0d960d7c3f38cb913f626745038a091406277c18b847081270ba40898ec3053e27f4144809301461af2367c5cb0aaa3ffc3678847109e2bb665c89fb140e28248b38a02932b21fc3d289c905d2044c1ad85cb05c60b5c33786751d8615547b089950ada2bb40ed86af1696477c29a8fb70b5216da576c2e902260b8c16b8ec31e062e8c050829f0126477a4cac5f10b961554367884f1746076c7db85b71d7e371c11b89948f4b21fc174811306b6172c761855509b6053c840871d0f4a23fa4cac897044a2f8a070c2e30cde19d417485550a7e04a45ec8011002e012c74f884719ba0ce419980e124b114fe17182d705d23b0c089853f1392111c476c847053e0d7c29a86ca8a7f3b0c26d853b0a8a42043da853f0e3a038c66588ec90ff0d6c105887f10d6082c4ca487f98220d6c1058a0b0ade15c42e5869f210217c426d8c55041e))))) (q (q (q (ReplayFast.packedGroup 6 0x492079c31f06a2019c16a8b930012076c0e58efb009204140a780af0d36081c47b80f30eea150c6a18253017218a4347431f863e002403383511df623dc7fe91f088273bec8a281d723e223da18fc31f0012082c300841309f903ae4fd89c315ca19e435c400581d605c4002431f80ce2e4c0048efb0092041405783511dde0cd419c831f0416180447b82cb0eea0294353435b9d7e165c6a143518ade15a42b8820f0416019c0048efb0b1e172c1a884df1a922bbc638859b06b615040d8435b89be0ce42a5813886a3163c2e5856f0ad2083c103806705aa2e4c00486cb06a2094c1ad81db039602e431483c90bcd0d6e10584fd06b6163e0338efb0ade15a42b8820f0416081c00485c50d5e21e42c7824504a617ac0918aef00521a441c185f10a82191a092c1250361191e0d88501024917c610083391eee089c0648967123a24244ae85fb06321f1c36b45eb8012019c2b4856f0b8a163c1298efb0ae2083c1038b930d9617ac0a781db03961a5c05c866d07921f141aa45eb866a2a4c19c458f9fd6236418f800c871b310c62e8c4e80cf019c1c6800908de081c2ab86010a8247dc2a1c8f70c02155c79c90b7100d150606f91da871b019c2a0854308de0ce4033800911ee0d5c3008557071a352482491c71e720b2c75f80e30ef203244b3891d1212257c4ae85fb06322c7a2a1c3390a821d4c0338009209234742ab86010b2a11422a0c067071a002426f84db03ae420482485570c0211464038f3880ff17a42f5807f015d0e36004869b0d2a3bbc337866b05ca01241c6814f09ba048c0eb8ed711ed0e3619a833911fe332c8248605115d019e033845124c215bc10582070012155c2e5838d0a8235242a191f70bd1150e2cc81b08a83019c2289261041e082c10380091a3a172c1c681cb03ba1b2c1fc85f105c20d4474981b086a33ce446c83510b1d1146033838d00120ccc0d684510d2e19ac3448ccb065a3d34157856f0bd11146033838d0666002468e8207041615a42b78edf177a17a42f684250fa90e3600480df2092082c7db88d880cf082c47f405d9d8e0ba2004c05d16120024033838d08a111ae7348e65075a31021c6c05d00ce11ac2278d49103200241c68333246606c219bcf6124660cda025c04b15dd128e5f78dc9072a37121c6c9dd0c9e2332033c05d1e9e0024303854300ba26cc1c6806709461a6c6a480090cba0cbc2a045438012181c1c6805d1366019c251869b1a9211b40d683330a833c7407044a380ba002426e85411fed019e004805d08d6172403383331a921e72236c5431d0911ae02e846b0011019e1c6805d00120cbc03389b308d617246a480e0887f192c32884a3166221ba21cce391c810e361c6805d06720cd41728f4b02d619bc21f869509be352421c443f871a0b9433780091df60cd40b583391e960174329843f08d62e242a6446b8b92137a21fc4dd024a1a5c21cc74d12290e36004805d00920ce47fa8335024600a4435860708d610e421f869b0fee35248f890ff07060e344b4443f89be10fc777874a8873002402e80ff00920ce47fa82e1024600a423583351da613748a28f1f08720e0c23685b18ef225a2236c31b058a1a3c2d8443980120cd402e8ff510d63fdc87f91f107de10e2235c6530ae217242e184df070604e6113896880bb053409c800900ba1146171867308d9017609c805d08870b943378695068e072c0ee84db07f10d1e4a3833480bb04e4004810500ba072c0ed833f0c8e0ccc15f8b6307be40bc23184430c0e0fc42ca834708a20f1c27f4443801240bc19982bf16c60f7c09c86510f6e11ac221834709fd191e004813900ba076c0ee832f0c8e3c6c6144647865e181c87f88a31fee0fd48c3433f97960cfa02ec0091fea017427e45b18d3617c47da85b1071a0fa459d45b187ea3f2a251c64b0e5a16c202ec009067201746668145027210fc25186470e3d160600184eb99921602251c6070ca910fe3288cfc80bb0514004833506360ce41628ff51da603fc09c84db1dde419421f887d16760fa480f904b09d6000c121822f17aa2ffc5d98c0300ba301a001c4a3045a38547058e1f1b2e34cc246800287d33ed4325898307d2475221fc009067204e477790650d2a19ac33682bf1e960b1419a8ff51da61c5c0d9843f0e8a3afc8258fe311f51d1666484a30b0308bc5ff83931805128e3a28c08887f01ec05c84070c96128c6f4843f0f6e492c3ee91e90676173c2c0822f0e8b0bc45e045819812301c5ff8c0b1766225c2c08b328b9f08b45d386d5073634b46c98e0d1c06375454b81970b9d1b565d38cc71c3e365c7078dd71c4202f40cd85cf8b9e0eec14e86d48e2f002419c81391dde0afc19a8ff51da60b840828ed51ba6332c8d4901f24ca16548a64139829a04e236dc717180904e636d813905c619d4337874521020ccc2f884db24a606c23a2c13905d20b8c16b82d90db63d8404987448fc708b41128bee82731b6c09c908109b617c400483330f3b06c40f785c3235904e636d81391df60b9416c89950f6a0cd426d81cb07f104e600482c30f3a051409c84fc8f9b19dc2ac87c88f3b002403386db0e8b1d140ee832f029e17c4070474580121b6c0ad84db0c9e404238fc41302b51c5e6ff83a11c210a8605f8f2685330a641508c1a8db7172400446a187d2) (q (ReplayFast.packedGroup 6 0x14469825902120e9c113834d002e00a401583470b9632541bd82d5044e3afc39188ff038e08721d3c0050e2a00141a38fc5088d0e7e087925c8713106c571437588d60dd41cf83a118c90dd662d83a71cfd0d565838add086a2bd21a3c7b300090cde0e8810f068d086e19b869f04350a6e4b3895b086a2582026c29b023e0dd2002c0050fa62c24026414d829a262c2198970867f0cfc7fa431f9d7e412c6a140af855a186c46c404d800a0ffc026408986aa0bc402c404d800a022405782e305d209640c8804c84c722041318231063d0136002804d0a123fdc044804d015e3b0c47f800505c619d4378853d05d23e6c46b4355976e33d41c440af800a02bc3b3804c84c7219c61140af815e0014026850907f102be00280af0e5509665c98534815f0f240028263009a14248d9847309a60b844c68207015e1abc2b59176815f02240268259000a14243e991b3023e155433b83dd015e16941aa90af055616ca1aac35516ae0ac461440afa39a02ba1eec0050fa6160c75f85a10885096612c825d014602cc05b83dc8887260c4c8443f8c5a104e2c1840984a622dc1f7cc5718d50f26044804d0a8a0ce419a80e305470aa41654263800a0134284879e81333d2c7a9404d8112001402682e31d860ba429a8191009a0b8c00280990ce619d4131800505c619cc3e985d109c10266002804d05c60ba40448ec30a6a064402682e30ce619d4002809904c711f4356857a8133013417186750ce6001416b82e9023e0224761853516ae1f4c27084770d5e0a8c8fe825d10120f2404c85c5070a087c1f580cf0d9e2f9c1314039981a099c01c43eb80b22e6411289f4879301343f88004871332fc5dc42a3888e2b8c1f5841b06a9013602690fd000902be4c18964809b0f2400283890546172c02680af023e081c57383ee87130f2400283890d350f2600283c908ea0fe62b986ae8793083c10382a3000a1f4c04484e110120e1457183890d2a160c336866b0cf62d4c1e483b506aa0fbe5ab83d5972619a21e4c25312c225944b5895f12c6145c40743898ade220a151c00505460136026820706c20f545ab435b999e25a21a8c36116ad0ac604e80a905950a8e151872b00090a8e00287d321561382061c05904522e646108e3b0712307a044c0050112142439a4089800a082c30782b080a30ce4199849711de0a1a01bc7d7044a08dc6018b9117660a8c600801b081200dc061805101110c7e4408be285630b8c16b866f0cea3b0c3e991df05620a2447786bd0d3e0cc2158c2e305d2047c339880b24d1094e57d8af8829b10c421b8976824b049411488b0824b342c6608de30e0e35b2057d1b10901019e5ff838b17f9012e2c986a91e7100260048c03074a37f2004c3ab073a2ff2002c00516120534002c25300ce012c12980af024a001419f800903ae3fda025c04b0671075e47b90d907de468a025c005057e0b0c12980af001217fc02586210c96412c0eb84df0b61075e20991450d2a411c0eb866b08a1012e0028253015e00242ff86550562236482482d51df631c421f868f0aae012c47b42b1a28a33f434d4253815e0024002825305620c7c2ff82e31d860ccc339835a863f02bc12988190012001416186491d86470c46c42b1815e094c40c8005001217fc7fa833905c63b0c32491c30561094e18f80af000a00242ff82531df60b94339835106660d6e0d6846d116a0cb21a8c2531df60014004864920922362129c0af04a6001218fc0af000a00242ff83390c92094c77d82e520920ac633985e884a7012409185c90b8615a43479174815f00241298f83000a094c2218105022600242ff80af03b6072c03f8d1d05f102be00282530886041408980090bfe0ce419a807f0c4602bc79c877511ed02be03e865b209101fe03f807d015e16548e2425798d208b470f4253801200142ff825305c60ba4761867305b20b5c08992650d96095c0ed81cb05f2217a12bc5ff1fea0ce432491c300fd094e2e485ff04a6076c0e5926107f2012408280f3066634742b482f90bd2266427840f38bfe192403f807d03e213ec07986ca84a717fc1a38339066a0124082864900fe01f40f890490d96196c079c3c91a85019e7c18008800b019c002800913ba164a049d0c924b23d84199400580ce00247c180f300ce0ba408982e305ae0b6400485cb1a3a18042c986a91a8626fc314800503b6072c05c400580ce0b8c17482d9000a024c0ad4005801203cc68e806705c619bc33a86010ce63b0c16b82e902260b642c986a90562172c6a1862912921c640c988ed24d209842cc835b0a7e136c0a287b50d5e14e45be825315ba001411682371b5632dc1eb8da884a70ba40a285cb0b32094a079c06705d2044c17182d705b219d47618009089e44345be80f30b261aa46a186df09fd03ce03382e9089e44340a7833905520b8c337869505ae19cc761800901e63afc2cb85e70bde181412b40f380ce0ba4227910d029e0ce415482e305ae48cc7618b7d199a19bc08982d90ce619d400485b70c52058c19688ff014e00b407984fe84a7221c002c005190507061128c06800b07041128beb17622f1c5e98b8f000a2fb20e0cbe117aa2e445e481c1180503ce3028903078649aa033c06706a20c7c07981258012104c26f8c711df6012409180ef1e0e0cbc47b91f103ae) (ReplayFast.packedGroup 6 0xadc7e142c5800a138c7e0837d17b2083c12c802c8233000c0538119066e044c0af85cb000a3b0c17186690cea19bc33986670af20d0c16243378b96161410f8c288233029c0028119020a044c19b82e1073e2e4c1058534873f0f643df433782263b0c17182d7066e1b2c03e8079050e14d219bc2e30cea0014346837d058b0ce415fceb31e5e12da0ebc68d243e012c91e8337028a12c208cc0050d1a029c271907723e2234c2aa825922ea2bbc1ec80491f8204642cf81b0814f000c05382e90416075a14cc37d0b59075e17282d905d209640eb85cb03c70fc48ec86ad2329075e17282d905d200140d485ad06fa0fc20d4c2e90ae220f2053c7d3014e06a417082d70cde042c3e98003000a22140eb85cb03c60d0c02641e38b96042c22a8fc108f201320ebc6730cde11541be8fc108f2164c1998ca502d6235a0d4c2e3041606a2053c09d014e1eea0d4c2e30216047c002800304b2210c0afc5cb1f5230a2001c00301d742e4002407f99963b3419a4003875e0b14161800504b2057c0d480b500060cd40f1807f084e0de407580f385d20b9416c83f081d73cbc7598113020a12d46398ec080ff06a405a83af058a000c19a81e302be0014292807f05ca19d43378f5e80ff3cbc75984b2800706a405a815f075e0b1400282c304b20afc47381611df6000c21083790c120e7c4354003800a06a429283af000a0b0c0d480b511ce3bec0af82bf02c203cc0eb820124ae0cbc03f8097057210b43248627000605143bc80c901d62b72001c5810006090c56e89c313f62bf404182171721075e16a852503ad03ce1d78005035202d44738efb057e058402482d502be108c0eb81050eea03cc6e981ed89da3fda079c2c505863b4c07988f683af138c54c84b28353057c1d782c304b20b1415f8005017205cc0d482e905ca075c596833509c613cc25a41d79df606ec49e84e3096906a61d782c3057e0b1412c80b902be00140eb81ed165a0cd42c281a909e63c1c8e183d9053213fa0f6c1d7075e0afc16282c304b202e400286a3037606cc624845d06960a64764921e83af0ebc15f82c50586096405c815f00fe00140f681bb0366075c62441ed85860afc16280b902e62cb419a84e309e612ca0ebc00505860afc12c82c501721174125866f05c61a34369866b02e61a8c5b284e3020a1dd40eb8089160627ec5858a950fb22b920ebd0490bfe3fdc2f4864903ad057e03f83af000a1f4c0af80b51d9a0cd44738efb1d8a07b421089f083db07b4292842d096611dc30f41ed884607b21cbcbcf0b510a66868889107c5092e0b98b7709e612ea0afc3af05860afc16282590172057c19a81a909e6235a0f6c3dd0965057e1d782c3057e0b1412c80b9036606ec46b407f875e0b14002914d1efa11248c2841900fe0cbc0f18c4907be3bec88690ca80ff0ebc1628449080e106432986c1230a19441d08f7d229a10bc00282c304b2025c15f8487066a239c92b816105ee0b5477d804901fe0fe43e9810500fe11746248fe90f9a057c335824b23161f741ab91e9067607b414c924b0b9d07b68a6833511ce0bdc1628449080e106432986c11efa18e41f481ed18122ffc6058bf7053a105a0f6c1ed045e3062125c0ff058a112420384190ca61b048c282c3012e1f741ab91e906760e5c125429987d20a621cbc04f045a090c36a424b858a112420384190ca61b047be842f05860fa4125829993822b6c6c289f6849748ac0f68c09180a0e5c5ff41ed853207b412586fd0e5e0eec1178c5887f3453476283f908ee138a1d7c339075e0ccc0d683ff065a332c15b87a123c5002600486da87ff0ce419980051726196c77d8ec3020a053c79783ff06f20fc21ffc52509650fe67be918509650ebe19c869f066606b419683af09c63bec1eec4771fed0ebe1998339035a1a7c1d7832c87933cbc8f28136875f0ccc19c8ecd0f423b0c45192570ae206c44b483a9873a08a4004439d87520e741d283ab1c6d0e76612839d183d0ea621c8c2686eb14347da8375103909ae2a7854901c63ed420e844a8037302400d826a874f02dc05282ca823315e48998118874703a436e43a19f6a111a1bac5230a42118a10ec7791ea208741ba83af07460ea461f439f8aae18043e24347840e15541bd4001908a1d641c78c9f00020d1c0b88cf286f7118443a802c86d70f8c7e38d4284cb30945ce826518290d7e20a840d18950d6e1d083951c690d365d48bac868f33fc1c78d00866f1a3465284ba843b0dd410e83a5073a317a10ecc450756399a08cc6710ce619ac2ac844505ce20d432f4005843a046400282e91f120ce40e8806c843b0464002810f1e650586761832c823300147e28118823b06ec4104119800a0d1c08e81d90a1a3d2410e811902c2082c168818d02ce23fa0b0c21d0232058210ecf490a1a07641748b8723ad05868078f4903b23b0c8af8e271eea3d6a08ec005066e04743f784dc823b001408e869b089e05362b7906e823b0d1c002821d023a144c38a835f02c2042208ec21d000a04741cf814d068e1c545e7898712d1053610e8347000a1c540a685130ae20d7c0b08b6e829b08745e78005068e04741b58343073e15c438a844706b625a4251814d046e316a10ec21d000a20441cf8d49068e1c544698259021200a443f837512d10876002839f12d2))) (q (q (ReplayFast.packedGroup 6 0xe9c001804905c23c7412c8001000a1ed419a80df003a0b2c155871d068e236466e804d0ae61c148f8404da10e172c3fe843f1f2a048a001c00105d20b8c0268e8d00060ce424b828f0c0a0142001c001009a3a341718005057a01fc197800317b2234c3de84cf072e2d940b0407f809a0ba400087b50e6a2f6423d809a809b3b0c0008005009a0ccc5be8788809b3b0c60b8001000a3b0c17483351f361e22001c4c70a1209aa000c00301d60002008cc870671000600280030d161a547878f01000215c44ee4001800600147808f0f17b200441ea83d9000218343458695119a15a433b82d5009901e61e18f38802300140088002809b1b3c63088fe800700043b98002807327cc2e989b480070134000807f0072000c1c4807905ca19cc1cb85cb24e501e603c804907c600e404483430702081c10586cb101102261fe820b013101e62e5803905c619cc1cb92728007000403f8039009a00141be800301e500e603e8079172614d4923803880ff013400087a506da01fc17482e51e960b641cb83fd06960fc203fc001009a1e941b6800307c601fc7a583fd06860e0410583a680ff172c0444003809a000c000800501261a3403f409385c60e5c423404d80021dcc026407f85c20f643e68677020a03b42718444809b0db402685cb0002024c03f82e48127000c1b6804d01263ea42e580010b2a082c08284e312d21de461480a7874e1b22049c36d009a172c000808985c601fe16c8594809b00043b980050006000403f808905ca0124103804c81130004001807f05b20b541e083f080ff001434682e30cea0b644768c74809b1a3417084a90f7e0414271865e80732e4c01c85348007000400183d5052e000400183d50a1e3e942e5810b0b29000e00280030fe100e63088b228007046440a4001800a0004780868b20663c3c34a8003092a126401c804d07c6083c2b48aef0cee3bec16c84ff02d61c6c19a404d8022001201cc0050d161a547878f011d860ba4094801700fe17141c0401b888e0a6c004c125046e08b46d540038002001434586951e1e3c04001800900360ce4199869f035a0cb477d80490ad22bba00dc0051e1e3c045ec80050d161a5478082b1041e0f642b4856f0ae219dc35782d90cce474c27284bb02e604da008c68b1ecd002600080051e1e3c0400184471d860ba440c812913ba005c10d800911a6164c404825d079e004419c869f0c62030c1318964802300147808f0f13ba234c40482e90252005c2c983cf05c619d416c8ec3119a1ab490b881904ba086c223801b00221a7c154833480233c3c78081290d16010c00882cb0496037c76280890072033a004c2e30ce619d47808f0f10323b0c345809319de0ba47878f010252010c00882e305b219d4761868b0556006c03f87210e32181414685271206002200dc68b0d2a3edc06f88fe801312ec8dd84fe8003029c00180010b9600241748efb05ca19a433a867305b2006c1f183970aea1ab4500401ba0923d2c36985cb04160e9c00d87751e720f940268983160501362e5844709d633244c18c5f18b231445cf8c6b18120f5c2c38b1080370e9c2e5844711ee160c45b84b901d1002605380010da6000c2e5804d088e0014004804905c23d2c07283e3023e041409082b1074e1d6c1f888db09720d0c10e8d43116e006c1298c56824300141018893004a0d3c1bc8719093e12bc5af411f82462f6401483a70701039617080490da6172c072810504160ac41d3875b07b219dc25c811f0eea350c20485cb088e1de40a7918b0936160208fc5cb088e23dc20940e984a60fba072c44709c647c409c40098b960392000c04d014e000c002868d00120ba477d82e51e3a19d433982d905ae0b1400085af0b5a0aac21480e902b205740a386fa81d310a415580050942055406f81cb059602e431b863280030ba41728675000a1a3416c82d7058a3d2c78e857f088e121c2b8820f04160ac45df86cb0b2e3edc19d80a10176076c7eb8155033e00044e18759045a0202000c00117322f5c1a6838d172e066c0df835f006a1bdc36e8f4301d20ddc5e64009814e000c002855500120124170820704160ac41bd4009809a0014171800922660a648f44009800a1a3405382e30cea04b4761804d00060024089811f06fa47a433388d30a69047e05380050006013434682e30cea04b4004811324d20b5c761855522ea16dc15f811f23d215b4354802502420b048ef862b026a149c25d412597da0894601412185560e9c8e18faa823f044c17182d70cea3b0c346855522ea234c0eb83348013111c271907723e225a43f1800881cb0b8c1dc82d71ec1013600180e50b9601341748efb05ca19a416c81e2809b000c07285cb0fa6029c002811f021611bc158875b02420b840c8804c8243172c23782b108aa111c17183f106c23b6c46d858312d10396053800301ca0ba417282d9035207dc15881e281cb029c0028003023e30ec072811985c220ca072c2e305ae0014072837d0f9e2212072c2e30ce6042c002868d0fa6048422a8fc10b6e11e464682ab0b260e9c31940a780060464174815f02320ba44c6800502320b9433982e90006029c77d82d905ae19d433782c5041e082c12c866706fa0a642b891d321c2111c5df87df084a030c072871b06aa0494132822d10b5039619880e502aa) (ReplayFast.packedGroup 6 0x90c5fd406980d601a40508013026d071e046825a81fb02348de40798a0a180c07e81c6801f0814306850f00f21bcc007429388a6130414943dd86320dca1ecc5c1249d0da622a836106d21e3a056c51d01590f561ea891a87a702cc1e943d7956e0aec4f143d5857625521e9c0a1059d0eb605b8f8087270eb41c98c2e87933f8c1c28de907a5046608c82a91fd50e0e1c28383014a2e921d9c41f0c69069e6f483852096069a115c61906de1a0c5ae87490e521db41d9822d04550f0e7ee8a3c85bb185c16e43c1888e0fd475743bb8c1e164c5c543afa25a0a2a0fec32f03f90a2e307855b040a15ea0fec28b0a2107d60fa81fc87430d6458f43818a2e0e021cfc517086e0d52137c50904dd0e5e2dd824a871f0914748438d93ae17ec540438b8aae2b7a1c4c505078a28021c3c05b14950e0633f90f5236e400a1bcc5fd08e10dde5c08b7e86eb236432b42d18b760b4219dc43706750dce2fd906b22910db628b835486bb10ec8ac857486b719e452b43558a621fa485443518c323e1a0f7c1ef10f10cee2dd82d684d309a41128080866f0cec112823717a9070619b8c8503810d3e2198008869b08a47244347874e14a21a2c8a709210d0e28b867f0d3a40dc4688794866f32145f8431386260cda19dcd8d045a2f4a19bcbe717ca2f82189c231044a08dc5fc40998132162a184cb4514350be621b825885bb44fc31f42d99152276a168c2d113890b5e34e861921110b463a08588858b10c480342c394de39dc52c42bf8a060afa0fec1fd00a10afe22b800c8247180c80683c502450a6e07180b908820b2a14bd09f0cad0a5636c8f3f01ba10120a1cff503b6050a03cc50f00f20d741e1827b08050726072832b1b6a0722091c1230bcd0a260c58fed090504863018120850b0b74186426f89aa153a133c1dd0dd2099c14a426b8a0a123c045c3c5025e0a14338808a806700cc41e404380862e2a092c5ff01660abc092426789aa22243958f130215015e22c805684cb19fc3e54263943226aa0a1c2c30285022e045825f89de16d212cc67f0ead094e30282511fe222943158ade84971864400421b879623e20dfc80119d6184c41b4043808606fa0fbc6012021077e0ef89d50bfa29220f1c4331fba28da0efc5f90bf6273a0ebc9190632241207ec3c5076e141409786a7085602d407e40479756011c1b941d5868a350a074c66f0cea03a20e3c3c5076e1a9c044841f0e4d06fe028843d0146097a0d4c2a9059d069e16386588323132c80e417f82fe2b4a0c7c105022600b20c2c18f225d05fe15d89e882e71fb4184864082c3087c7d4925082bf0ccc2a08334828f180410f80af062504e61b786e0825338ec1ad8c3c824b0be42f4403380662212091c42b0d4d012e02589e8824321341e286a68163059c13780b0823f38ac2348d0e82330c2c452832a82130f8c75385e681d703ac4f440378232042401b41199c9a30b41cc8e4e8217463c7814109874a0e2c61740f39a3e0bc46c840eb862a2a3a074c51d2169039605b90c4819f117c866409b8cde3d6204cd1b72115024e33a89788113028c052863480ff2b0c18e8a8880c330dc72c83951ca901469358288809b13e427f86ad0d4243cc252404b863226f200dc2d50cce0e1c00d40419b960b9201bcc35071e394a019c3cd1189006e339801b0ccd00a633e878c80370f0c7de400da35613e2002c4352085000603080008007390c1148e14800300040028003201e3d24286870d22be0dd408e87350e1a3d241ba900f05521c5416580e301aa20748eb8b9b0926126c0b082e10f99000e0008005001a082c30788d30f7a0f648bc8ec305d20b8c5b783430cde1abc0c28002801b00043d98259000204242ac8017005200141ec87ef001a3bf416a88750cee1a2c028400d800200140198b59003609640008109002e00cc7e2800d0672075404a802b06663b7c002844716b240cc2e283d90d16384c2ac867700520b840c2817f00961abc2b68ccb1e9a00dc06184990dd900de12980cf17ce2e82006c001006600145ac800d00370534174400d80660e9c12c8001021200ac8e18fc5000a2d642dc9033097a17141ec868b1c26156433b8f01002e00a43f782e1001a0f9447f81bd038e0f24792832f02fe23cc2b680410932434400d81a7088e013401b898f086e0022026c989006f1f5c4408267006d01064ff82b9088e474c25d83b50a2a0fac129804115e62bdc7958af0806709640008109002e00a400283d90fde00cc0e8804d00a3138c4b485cb10fe165410e4033867209640008109002e00a4019859500a2043c8bc82d1113d0146014887f002e00043f784e3043a25a2019c00100a20ba42b78033113d014612c8001021200141ec87ef021e172c026c0290d1a31da006c601009623648e382e1068e0032020c53313f22c02001c3351d9612ec0dd8010800300043f280030416000c0008005210e096402683330672077c0288efb05ca26346658041041e2efc2e58c2880a30004026908104b2000c0028049040e014409180ef0f1101461a887fc809b013477d8c17009a0b9416c8efb0002001419a871b0f1101360018f1d04b2000400282e100920e9c02882a9065e0b2c071807f0e3a0f641a3804d099e04140ad8e83095a1f32026d0870b9647c447b804c80ff131c28484e880a3)) (q (ReplayFast.packedGroup 6 0x25cc4bd896f12da19e42298899123e0c640d2835711ee25d483082eb0dc506964ad836f12da04747748977020f145408340559132015208ec5bb045501561e880551252133434d82fd0d2a1a244958923123a12f4490866d0cd619ec492913506de0d64774807b0a2a249c083c5010c0e201c27b4055820e1a7418c8055040217f404b84cd0d360bf434a83c3097a47e449a83a11261025e4ab80011281015604183d1012e0152083c9430002256204bc061020e047404b8b6716aa08bc1218f1d1da22d3a08ecb5b21c22dc2083c23f047a2d9c70c8b5080ab020c1e880610d720ae411f823d0452041c02a8e1921c22fca02accbb00aa2e7a083cc291e2e331a055cf6124660cca03dc7431d121d243b685bb0c321ad4176858c80c3041c4a5852b02da041c4ab84cd0d2a1a2405580610d36151429d838500f60a44059813d014604743cd81a50b7e254a0d2d24b12b2253c3e0895306de0c1473c8d9b034a14641b8411d820e255c34a866f05c624ba03dc0ab020e255c03086950d1201ec07180dd039101ee28680ab020e255c030869b0a8a1abc08e807b0a7602e47fb860d05b504760c6851b01ae0842083c0ab0a1a403c7a481d90e1a0aa4083881d037602e406a818d0376102a083d00f1e920aa438681d90156038c35180b90dce23fc0d98851089502ae286811d016a041c7a480b701561cd414d411d823a041c22080b7014a255c34a8689059e072208ec0a500d5041e08e86950d12029405b810703921a54344866b0d36133428683830f2620a40f88204839308846144107820e403c0e441f18b061e6c2bc41c9814a02dc6a7411d92ae0294391881d084e148426f8fcd235e01e40ec8f490e460a8c03582830b0611e48eb41078a1a03943578ff71e92183c1d3406180c2041c19286e71e92457c08e88e6820f01840f8850d0d2a19bc3578739020e3d240ec86a301aa059c7ad41078e72072415482b31851018634a866f228e403c0f886950d360bf408384cd070a00c4030894a840b3fdc03c406180c20e4c728839b186507c6799869b10523c5c34a866b1a2601b42bc40c1817e03046cc417786b210c40bb917a805b155c0978205041a49b41e6802c83630d5c3618086818f0d94063894081df178461440c78b921a5434d866b0d162ba426e403b8076005410e80c703e23cbc0704051853e183c1058050818f005401d821d01de031c0d8810f006106c60de81b113620bb460282371b5a00c47a5815b19863f640b88d6e843b00ec00a832a83e336541168bdc81df37cc1168c34818f00ec7f58ec31df63c1c5c981f1009203bc01683fd018e1f9c13a80d501c6036c16486c5233e43f4324869b043a2a9a1fecefb007600540d8832b80c6038201dc01522ba0c9401d8ec3048e3cfc0d84247818e046201dd15d145a091c01d8287a0663aac0358013007a06b669c81568077091c8ae80e50ac606b419582a91d5600ec01f82871972272a123c015048e0aa40d84247865618bc0d6815b125d005600a8a2d048e0bee78e92511ec1091e1568015145a09047f582fb048e08c41fe8055119230d21fec8c91b7d091e1568a2d04823fac12342fb855a005451682411fd608f4123c8c91c5d005617d8015047a08dc1238db685f7443c369401585f6443c10f8221002a028c75542fb984e08c45f78247a21e3ea2120c3251e3e3b0a11dc23b156508d62a9861d046908ee0008a50846b17dc12382d305f508ce11d823518d608cc6e74235848208d45fa423b9c9630ac11d8dba85470ce4151833487ef195c542906113ad08461fb8211207d0fe62f18e9487eb19bc8a943ef85c2358a0dad1cf036a1b321bfc6070b92407c2ef842b1ee50d2e1a5837f092a1e421f5c45d0f91041e344868d09bd003e007810687d30fa4566438b8c1e09441c543e9800229da1e1c9370002253a1b8c0c51e610176535805c82330b5408c4307805e00d45d742d98a2e23a44ed4299897e24e20c4c863031102462d58090819332d44d64025804a0a641bd407980f203240008a3e8197350c32b4079a156032400082d90b72033451c89311e020f8c03c8a3703ba1364520861901960f944e68e8d210228c415c8fb08197186410b86850b7200043c0877d0ed63a24320858d211642a432b8489063614540a383310a9a032c70e40798192000416c89311e020f8c2dc80cd000228e4520861922821eac3d6876b0d7e398c32083710aa2195c51886c300f10b6616c80c9000224c216cc0c90d2a1a2c1f1866b0d3612f47778001019a41444708a41147228cc51b861906da0b6442483c28193032450e42739bb608b460e40c992962a9c06680c9154209cc4f0860f11a60a7c1058a9b088e482c0b08485086a0022139caa712960c1c26883e30d0e09cc8558aa284e709cc5544307954e2aa4340910f154609ce30c85bd15520aec2fd826112960f943bf877d0e023a2435a831b0a5e3bf41838c8081932a9c4a580c9210e13648558aa90d361a5c55185b90cde18647ac827313c20c1c1f285fb0efe32c454e811708b50f962fd9148819b2a940008a3c808f155c8b282510b26033402342fb863a0bea1f1ca3500022a7a0d4d15d03510eae2518dc307560e445f443df81b23f4a0f6c20d040a00b2026c1ed07be181c7bd86710aae44dc02643df8c0e220c403425b845e) (ReplayFast.packedGroup 6 0x1a5c33780ff05ca40cc53382a3008e1a6c2dc866b0cda443c5418a4106de10dc16886ff0cae048c52642a385321a5c33780ff05ca40cc8878715135e02044a142998d2e19bc07f82e505460a640264081970a420c7f681dd042e07c428583351c321e8c04042a38d36172415186970cde03fc1728217043f40cc5318619008e119c34e86790d3616e434b866d221e103c4be83550a2a087c4e883dd06e6269418a900b1425087e4bf8447075e087c7084287a066074483985470672036c14342a38d2e19bc07f82e5008e013428b84bf08a61a5c07f867b221e0a8c924849106361d443ae8fe0854704ac0ab81bd10060c6c179886505431b4c199429b8a2e276c8aa87af02561d8478681568533077414ac50103e10a4607f9030835b1b643a641038d2e19bc819907303a2267c19c8157035a0aa406d8fed036e004c08182cb10a2414c6e941ad835a0cd2141c0c306260b842c8425fa156000416480cd09a2097c141836f157d0a0e85580011595097e000825f042e2b2a12fc0011bbe08c411e8da717fe3cfc03481510146028445d8efb064509461288229045a2ed2128cbb3047a34a20f7cd35045a2f0a094c12904b210dc03c41298c72130c03c41218c7201e421b84c3063a096208ec4c3073d006e10783d705922a743008ab710b215c408e842f086e10cc11d8aab0a16006c14a83fb073a04a41df834a823b0f5c16485570c022ae42e28ab503de047410b8de2823b155c30083d7153a2ae42e281ef156a083c16488591e820944555801b04b604741b781211561096e2ab831f019e0daa08ec11d184109462b883d713c60b241e89245088e3d0454e860122be26e40418b9519aa0e9467e8cd684970004026402d9a3a00b2034c14b00d108d61ac82c4824b02a4092422b8b762712110c77304bd03c607883ee843b13a419c421180e20a82106c4bd075108162f98cd083e3421c0f1c4d90a9e15240858ea31196004c0dc813e83b30c5411a41d784b630dc1168df683932a8409c8aba837f29bc023ca25021229b402385c9067d04be780804c8213075c5388681008e042432b81c914d23f7c2ae81bf0f5a230c128812f0c261ad418d84ed061d075e5388681039229a408486570aba06fc3d6870f008e1814036831d0d6a184c63d8245248241bc4d341c994de042432b804712723c0452e82170afe051c51b831f06de25fc31c8a45088e078c70241bf94de075c5228a370b8228dc0848657008e155c2fc86bf0e6e18140df8357178a29a41258a70821329bc8558a690c2a0764084804703ae0ebc2e68639042e16f410f81c883b3042402381d7075e29142e686390b8a29a410f81e3088e185410b862d1c2d075e4bf8046839318b471041099912011e0e48557146e07240f88f83015e07240f881d90c02075c2c9810913a6011c53682bb14d229bc102823712723c0452e836f1bbe3f545ff420583e208940ec41f1808e29b40eb8a690b7a072478a860106d607bc0f880a71f12085c02cc0590ae21cf20f8c1d703923c541b589d3008e29b415d8a6914de085c6ef836f217a24e20ecc04714da075c53485bd13a60aec0e481f11b7202bc0ec41f1808e029c0eb81c90da607c47ea859283e3075c53481c90c0215ec0848009042e369c1ca8be083b3274c0238a6d0576075c53482171b4107260e481d7a15629ba0e4c04714da29a42de81c90cae274c320876b0f020f920e4c04714da195c30b8a70808f29bc2e3893914d23c0452e8a3706de172430385e106ba1b82016c02d008d05de2fd837681973cfc76140c7875a4872036ca8b0002285202bc61705b101364a080c71e1e032c21780c7009a24fc8558931086e10cc49c89330a12134c3e8854f06c629ec02b91a700da089a065c943126e031c026893f039242ac49c893b224a0db2063c0cb018e29ca065cffd1266013449f8931086617e491d8943018e24e410680cb12760cec0bb835503ae24640f881d8819742ac4a040c7818e25041028ffd1266013449f8931086617e491d89430cfa05dc16b802906a2075c18d8515125e3d5c66e881c818f2504026893f126216ec102404d809a25043f285c92289013606389330422250c026821d2249013649883d1086225042e48755126e42ac16c893b0c26187402680ca843b42b44a042118fca24e2106c20d126a24dc14c920d127224c426e8941077a1ebc4ed86130d2624ec456842f203d083649a89370532483449c893f126210dc1aa8941040b42ac49d41f18a2a3fba0ecc3151259072626981c903b2443c49d41d983b2115c92641d9926e19fc49885090c7224cc2fc83510a2a1b4422b851e83931ee4345845509921ff426688e312660d842b385b90b8a1e3c2fc893b125a0c7401441778b7617e4125877f0f0e1afc39987610c1e4044307869d127231b44418905247624d453981770d7506963a08640823b08b46ef4107a38215da049c571012607b203dd0f5236e162a02ac07b00aa24e203dc05500022542030c62b118501560308055122a1a54335807b24e60d5c44c89090d122444266890f05fa243434d84bd122e047448988a1078a100203dc06100aa245448486950d122444266890f06de19ec335866d05fa243434d84bd122e242c89a835900f63ba4083891280ab015404b84cd0d360bf434a8689097a19b4335867b0e3a)))) (q (q (ReplayFast.packedGroup 6 0x48442e868b08ba3e3c1c480fb14c1023e023807710da01bc00387db005621547f285f90e621cdc384808f005a2102047c07300ea0c5c17f8663105d01de023802b002e3b84105881280df00ac302804720222182015c04710d200ac03f804700ea01bc4208317248101be03b80750e1e1dbc2ec817b011a005c307806e811b011c409407f800e011c3ed406f8416482a015c97f002e011c03b807100ea21a442a85f5005621b4472860b1106140442b886110260b54037885d0d16117433b88530aa210c42eb406f808e08d4429402b808e067444c8860802f011c4384007808e21c4023816d011e001c046812305aa02c2003c007011e01cc3fa884110ee218418a831d0f0a1c443d8877b13de14548c4885c800f023c03980070a2a21dc3fa8841062a1e1438589ec800f21dc4208075002e001c192831d1c49005e00b8f010f81008e18e8840802f218443b851710b9001e003808f00e23a4c1fc90c1002e071c059816509ea213c3458689027e48240bd8023035a00ac0b38cbd0b0e336a015ccdf19ce3244246807e8047141c13e86ae802f17748374007811e005c1fc808f002e3a4c039807100de071c07e825d014602dc01581ff20b223040bd9209012a001c06980d70b0e008c64b400784ba07fc0398071000e32a206bcf2923963a4c039807101a6161c64b8d6d1ace35a413e863d0d62196448040d384ba07fc03980711942001e13e80070af502566c58d710b0e361a037c017011e01cc03885dd0bca01bc6538d8b01a6362404a82cd1afa18f4436406f802e023c749806f01ae0a9480240d780e601c40698c970452326a069c41901ad01be0378073064a210443b831d1b05025632c88b51ed901be00b85e50bba023c430807300e214b403780950cb222d47b68eed1925025648085170a0e1bb4463406f886a0edc42a401780e601d46bc801711b201d40398d7b00de237c35883251ae901be039807511ea023c0118d7700de14b46ad818701a6060c7df83e107e602540c281ea802f01cc03a8d79084a23d4047807300ea005c2ed8fbf1ab621842968d7701af0fb406b8448802f109447a807300ea008c6bb88610a5a356c0698fbf07e6025400b83ce82cf1ac443b408f811e01bc039807100ea141c102816718c645945dd818d1932093c126873f117a07140f381af00de059c5dd807300ea01c464c824d0e7e458c283818d18c6086c0e741c5838a04341e38ec08437141c0b383530d161bb422e8677226e149416a81c5217d06be78781ae840b49bc28388e510da086c43041af8a0e063446b81af057d023e3bb886110da023c102421b80e601d442a884110ee3f943988709060108168b2885510d2067443b41ad998a33a42c38ce482db011c0d6816d22be0ba4172866f0ade1a520f5c01716dd06b60b6810f0f8105b61f0915e808f06b4808816d0002011c00083e10d5e220c282883f103e206c0268f01104608d440b41ad80020f820cec07700e201d47fd90090ba905b6000883882bf1d1c0ce412387c241ba085ca7905a2299a084c6810409040e7878ef9012d033652a8a8081732a1c32b40918ab2474a045c6810d0e2ce2040c69b0b920004026808102461a6c2dc86970cf619bc887903301221864066882507c6040c509808b06360c2c18687b5066a4284199824504460a947f68047081e076c15c80b901c2190c4be877f0efa1dc474481eb0d66195c28a821a8117209430c85b90d6a1eac3d6876b0d7e0e5c5218c8b07ca195c04589d0820740cc06683e30122013404081230d2e19b425387ad0d7e0e5c5218217249a293c0af821e819b024403c808102461864026811d0212040c28a90a90f561dac3894091809a020409186970cde443c8198a671482085c04881ad021102461b784c305a2195c12d81471c0d0206000804d0002020432b8a830476048c34d85b9019a0e040d681be810308ec09180810d2e19bc887869b04b6051c04880cd042e15c41b78067166a3422048c1230d2e19bc887825b028e164c066821702da042c04883130782029a11dd0330002298a10ec61911ba190a085d033020607740b6810a833b130486d4067833a019c1d283991bf5078e26182f8835b40cc0ee850103c5057e0ee850b03e1048e0008123035a1a6c2dc910f000229e4023851702be291c2e48a3914ea130c21882f90bf245cc655415f8002443c0af8a530d2e19b492641ad82be443c8198a5f16361f4c4c2415fa21e40cc0af800114bd057e0008081221e29e4091888b008d048e887804d105a0774280821c8207077434b866b206643c42a6854702da3d042bd40818d2e19bc07f82e520760204081804c8103020434b866f01fe0b948878a3901021a5c33780ff05ca443c1488a53024613044d4893b207629d42298a790cd640cc0d68047046a0a6c09082f9148e184c14b8a170636180c53f815e835b07748418b851fda06b2091c6970cde03fc1729033221e297c040d03b2066443c07f86970cda1a6c33782e502460204527848122b211fc7cf844707c615c414c816d07560894048416d9faa0f7c19c40818d2e19bc07f82e502460a4452d82870d360134040823b0b92295c08e8078810305b407f910f20660202143c28702461a5c33780ff05ca0a444d142878d2e19bc07f82e5050e013214cc7a30541048e34d85c90532) (q (ReplayFast.packedGroup 6 0x8f40118a81150a20ec340805904c20b0413f8037198e00bc03380610cae033413680778c2e3c62033c193036602140b88d7280b3006402f8c29055200941978243104e008c47f82cb1a3601642ab86e511ee180408386a90d5e13b40f940598cae405430b8c56804b006402f8c2900460f4c8ab801900be209c6148023059209d41e98075048606240eb8059012200940264059945a046446440258032017c0eb8243031230a401183ad07a60b2403a882721d223840488a230a5206fc51785171c3d006600c8c09004a01640268a2d21d223845178a23037e145c70f80670312018c0a58e1b206212fc510406781ca058a02cc0250032302402c8067004a0064604806323763fb477d90e9064a23246fb4067804a00646048d7300ce3cb40318d971df63434192816f1bee00c446489b10296026c34c4067804a00646048059831200f6192915d0195009600080191812013436c8cc7004a0204034815302a234cc6cb8d0d006b065c07380bf02ea00d436e4025809a0064604802503b64842012c01918121b646638f3f1d56009401e8d97113e34340ba89ac806f0fa40118a810c3201cc71040198046006401b8059010d01965328a85037e145c52c82c308a6020a02cc0370002008c8b88ad2806f008c01b8095006e08e402c8ec31abe0c9406d87d700ca0ba202cc03700463d3c87488e100f23cfc2e0811b157e2b54563851700ed00664138c2900b2075c1778bb300ce00dc00c802305920f4c04880959456170450e409184ea080c1048119006243a491886ca80cf01640eb8c29104e008c03382c9145a2e0c46440678002008c0434059804601640338087a2d22a02033cc29104e01640008033145901666148023035200de0118eef00f200042df85c114e900ce192915d048d00b603382ed006d00961dc8d5f065e3cb40c482390fad008e3038023005a009451685c70b9243a451385e114460d7409c8a1c804b00b4303802518f2082c23788d30f660a7c8968ec321aa058417484850ace334c02191bf06250096011809515ae1a743f28873159200b44f480250b721ecc2e18aa7137a012c1f48217015e083c10385690ae23ea401982d51df63bd43658ab9167e0de401d8aaf09b6054446d80590c9a0242019c21715ae21cc19288c9151e37b40ec8ad1010e00cc5578359157102be10b8ad71d860c944648a8f03b22b4405785931b4608dc1188bfb1faa376a012c095004627a456b8607004a21ec7c18ec307d22b440ec8a8e804b025401189e910e600b410380b3004a0fa47d4821701a60fc40c781331df60c94464818903ae08fc7c48dda81a72b5c34e87e51592181c2ac91d915fe1f7455c8aaf0f662a9c1ab867908621ffc4de4025840e083c2aa80250d9502ce103820f012a008c56b88730fca2b24016860715821b2c8ec8aff15722abc11a8aa6812b00b401186070fca171c2e48695015243a42f0846f0cde02cc0d38f59012a034c0e48ac481a71a7428b83e3156227944dd8c4d06f23ff4556409595522b3c09c8ac2805b008c30387e5012e24bc4a885c70b921a542f0846f0cd61a2c4ac87dd129e227428b80ef058e3dac09e91570a521f82011c24b0c0e1f9400081bf20de02542dc85c90b8628fc4d683e9150a1a7487e908d14b2034c3b98a4b08620d643ff89d720ce00b40a1865711de17d401140d3800202542e490fd211a2a142e183e90c0e41bc50d8309063a034c6658f2301ae0fdc7fa8ffd0aca07f206bc0d31e46181c000906f012a172418490fd14b22a1434e87e5135a28fc0df8557024a0cb40e581bb1fea07944eb83791495034e04a85c900022a1450d831d0c0e41bc18487e521fa2964846869d0b860fa44d68a3f037e419c4eb83f706f20e1a04ac001012a00045428001067e181c83780c9135a28fc069888314b1034e3f281bf0d3a275c1bc8773149502de855816080bb017414a40b38b8e181c2e486950bc201dc336866b06fe177c08d87dd230a0f9c0da40b1a3da1dfa054c799022e1d9204ac08d0b92181c34a833f0cd61bd42e8408f8b7a185c2f98517171a01ec3d682290f0501863158061219e496a046c4d7010101be5a181dd01021f9403c806f0a4614840468b8502b61d4c255808f012a112c0fd88ab1ac6211a04ac1dd23d5023e13788ab044d02360ee833506720aa406d8fbb182501be3f28b4303ba020433285490a9a1ab419c88cb1d0604cc208841b21662d340ae8f1300dd020e34381bf150a23f429882ef068901fe0d2822a80fb44d4219829303d21d2203bc07d045e089403b8dcc80fb387c11c8243047e36bc6038f891bcd01de12b8e1f1f120d3203ac09d01520b3a039c62d1e9a0adc1c58cca80e30abc03e8565112901be7c4857c80af2a042fc83870199011e2e28a268057195c5328a4b037e10d402b402399161da43b687710f5a283a00bca4b135a020c4eb4007808e1f04046804700fe001c3fa831900e601c403a8877002e1bbc37587030e1246844208ec304021b5c138886d0bfa1dcc42a401780fe011c00387f5063201cc038802310c2440403780168047011c43b801700fe001c3fa831900e601c403a817d01fe3bec420802324821c443d886b7005501be1fa82e4800f001c023887680573c0442e4007802e001c023802b00de14ac03b886d011e141413583c51082) (ReplayFast.packedGroup 6 0xb24008802d05d2004401182c9005a0094172866f22a6009400980230592000c2e285711e02008c03c813f014202d41a08f3f070a030a016c023004a000c03c85c5002202a4009806302260514087803b062603c42b88569040e00b41068893019e37a2012c003004a008c2e5402f936e1fe2012c011004600940008ad2804b004400080030022006409585b910e62b5c55c869d0cf20094564802f1df6232417482e524922b0410589e9000a03ac1b9803f0c262efa017c097028a2cfc01d40258006004400c8ab90cf22b5c34e8023012e004c0128063021e00bc1718201041627a4002817f009617ec1c78fea805f025c087806300460b541708fd906260f4c3c4813e804b21cc04b801105d20b9401281d30a1a01140c586671fda0df4074402580220ba410589bd00223bec7ec88c9000a3cb43928c9c8033025c4a280970fa63bd42dc8023159201e421b8c7910561fbc01c82c913d205fc223817680230064337866d002604ac0018023004a1a2c0d18010804b008c51685cb0cc206ac09f4019809a004c0018023004a00cc78085cb00460064026802f004a004c01981351e0220ec027860f037e01e4540843708ba15543308037097a445c92690910e56040c0fa836905bd013e223884d0e3242c41984037826a004c00180370942052c0a48009066207b404983c70e3100de72b82ed1c2100ce02690a1027d00960018a2d0043171400eca2f009a00bc0df802300f228ac5168a27023a3c045114019809a007400c8149066900660118003009a006400e8f010666008441d8a85150201e4037855508ba06fc0538437004a37c4708831d222e286c1b4872a804b08b411282ed1b7a2c4c61940219e02172a00ec019025e28b200cc04d0026008c09f81b9136e1fe44e58a2d145628bc51182bb22a606fc28b8e3105da379a009c12b002603dc07a80ed003a0b9c0268133004200cc0128037145a28bc5088a2322a61e6418e8019037d00de076801d01ee0b9c0268133004200cc011833503ba07440a481bf132e40c4040908d05862994542838d068500960268003004600440128a2d037e403c0ee89ad0662441c134403381ea0a12012c023002229945408a850242286a010c0ed01ee0074173804d026603d4095800300460c34010801114ca28b45408a8514361ed409081be804303d407b801d002600840138024805f454c3da8a2c804b0c3400184650ace1cd42838505077638649348312803b03b407a80f901ee04ac001830d05ca01340988133003a15a433b401d809a008c0088a2d15021ed403c81bf057e10dc03240118cf61a4434480811456289c5178a11042e001e25382d3063a0bd2002c023059223240bf82728007008c002822f0452089417680070022000c0eb8f891c65000e0118005045e0894176800700220bc4114801d185234ec0318eff000a08bc00e8023044a0bb4003801118523cfc00e8005045e30a406e8003013a08a41788d3b036e008c11282ed000e004410b81371a72052c87480791c8a0fa41c8868d0abe38f444688d4803b008c002822f044a0bb4003801105e2085c11682a9059226dc1d382b116d60b2c60980bb01aa038c5e08b9f003a03b476281451f4602041f4868d0abe0faa00ec005045a08bc5ef8baf060e05d400e8bd1032a0e8a00ec005045e08b462f8bdf05e22f0410a80531fda03d48dd819f02ba095c1a484a103360d7c10840119abe0ee46e082a9064d001e00282f105da08941178023000e357c1dc8dc11a4e0aa4796806301b639846c782e9009a052c04080110db2341465d828d02ea314c4d640119a0a363c13b8cbb02ea227c4d6400784c2001417882ed045208bc003827504f630a47198d3b19b23cb403180c11a2204046bf83391ec5001e00282f105da085c0038011009a28b451390e911c23adc5178a23037e135c00cd24914410046003800505e208a4117801100662d0461480631a750046003800505da08a411780230312075c71980631da23984172814b055619bc3398e5b18f629f434c86c6800f000400282f1045a08a411780071a763e245e04007800e30a47968338800f001c0db804d00221a5487488e70cde3fb41884011800e0cbc13f8281000a085c116822f07d23e245cf8bdf20de20ec4d6817102ea2f445d7816b1fda03d40248843024d001e00282ed045e06240eb8f2d06690016011801900be090c11e882718522dec5bc8025000e06240088d9701be3cbc00e8d0d005e098415e828104fe1abc66380bd020235cc7f680f52376060438d880d0a0243a47f5884d037e2a044d68057149605e4002402f8032090c011805f1852209c0088d9701be00746eb800703120b2c1558c57005e01340a488d90d363a043638a7d061500be00080248023001c0de83350049001e012801900be30a4413824300460cbc1548d97006e1a5402a80591c2a038c1658261000e09fc663802f00cd001e00380190486008c02f8c290552009401b8eef104e1a5402a80591c2a0ecc62b80e3003a375c14e82cb04c214ac345866f065e365c062804f0022473c3db82f70e721a8c70f8983080e066c12440598d1619bc1978d9700b214b40528ccb074e387c00e82810622139c357405580aa238400081be80b314ac29681631c3d00de01280010032090c02f8c29004a0cbc6cb831b104e))) (q (q (ReplayFast.packedGroup 6 0xc0118ef51dfa04143e18013056e48b412985c50022006a009c00b000e001419483251d863bec02481050f860b5407280130d12432433b845d0b21004e0058007000a0ca41928ec31df6012408287c31dfa3bd407f82d5157200464de867915ae1a740118ad300f2082c10389e906f61be40af8ac08017001c00283250006008c0088efd0016172a008c007000a03940118f4d22ba0c94761824712aa25644a9820b042e18641ea8dea8017001c002915d064a3b0c12380030b72008c00580a912aa25644a989070d3a082c10b861912360f545b983dc8017002c0038005064a3b0c77d804922ba091c07280030046004434885690ae215bc03c8aef0d5e134420882828023001c00283251df600ec008800b000e00148ae83251d86091c0728003004615c438e807908960832008c007000a0c9477d803b00164574761824701ca000c011857100f21134106400b800e00f40024007800628b42e28007004628ac002831b000616e4513821722ba28bc7e980990cae3cfc2c94007804628ac516804d000616e40038a270016134426b84d9144601e451081bf06de0b4421b86ff0cae0ec40d88a1e8017001c5138217004628ac02680050636000c2dc80e522ba28bc0388f4d01320dd2003ca2d0b8a000a002c0030026001451680470006004c003801d00323b1c01780df00160014517802314560044019401d8026001451680030d22008200cc013000a28bc0118a2b145a013400380110006056406c80190016443c00e8a268033004c0028a2d221e001c1ef8013000a28bc0118a2b0022289c10b861914d61f5c2c982310c5a37aa002c0050032010400c80071d8e007c0038ec7005e037c011801307a600b200cc0070026008c6b0802f07a6037c00c814f005b00e40f040198026008c0038d61005e408c16440058026000c0118ad300322ae404b800700220014070801f1d8e0f7c77d88d311920b240bf811e803f001c0098011004600bc0ac82c9003e043c0898050800b025c0038013029e358477d90230009001e0098003004600b403c8007012e28b45698035006e00bc164829f04162abc063834e806f26f4516802315a6006455c867915ae1a7404b86d902a23bec4648a8f16da32746579219009e1c4446986ab0bf627a201ac013000e000c516802315a6006404b801101c2232c59f91d10a3a1532003c02300260044001804b000e135c054815702b628ac51781151d5617145138089003b085c30c83da800f008c03c80130022000c2e2800714420074348868b01c21304511400780061714025802300f2004c0088037005e1b6402e89fd000e2b1c56a8ab7098a03842688abf04be145c7f387e0800f008c009804b0006171401b802f0db227f40038acf042e0112003c0230026012c00185c5006e00bc03c8011006a001a01bc2c900ea481c01f804303aa234a01ac1130b8a1b640a8805d1d56038406d808913fa00dc15d8035042e18646f54035956a131456240078096004c008815502ae3bec36c805d09a2001c5468ac502422af2003cefb0d02008c03c80130022085c029831d000e03cc68380351979014e036811d1511013e7e98571014220c2025c02d0026000c2dc8023125e25544ac89070d3a17144a986190096253433c83dd17b2246a025c013000617144a989590046255403c804b12a20474787894e8097000c2e2802300f200b40098011210e134c1e4907511750116009801100460b244f582bb1a520bbc6ed402d802600b44978b09005e00e601182c9125e2c24459802305922554497807912a22da421b820b001100b6011807900060044009802d0072056c017815509a2135c26c82c9021e49bc5178a21144606fc11a8a1e8073008c03c80030022004c01680390222043c086815114423a8c0708169098a06fa01cc0030022004c01685c50db2008c0ab84d109b200e479f8fd322f2164c5158a2f1446289c0df808f0cad00e608d87e1007228bc5118517037d00e62838e22805b025c516814d22f1004e19a83330572004c04b81bd03ba00b401180030b7201e40008a81037e015c7fe84371496111c32280090f0e15bc3b08883222e45ea019c2170c3207bc1778df8805b004c04b81dd005a00440a98ec707be03840008191222d00be008825105e20bbc01c402d8002004c008800314ca2a1401681bf0a2e1f845428a65037e145c0118a81012e16e40908a1b005e0cca018c435149500be54082b9005e48fc32b80cd00ee44ea017c02f068d00b600987b5012d004e00980259e02092a009c3350002020402684d9037e008c03c808d097a00440e58d6100262a0c52b8a630a2e099411a87e105de2924294825112fe0e9a009c001009a06f4011808109b206fc03c84bd086e14dc3ae875f0ea21afc85580030002020402684d9037e008c03c80110b72004c0858a7914ce195c1b7831f1175004e011804d00f2020426c81bf086e023425e8681043a294c52f81e30a2e43aa008c011000200940088013004600b44aa91bb026e04ec78383d3210e00c44a880a1004601e40358341086e31bc716402d8026008c01683d3008a04fa016c02d00650116019814520660092019c011204600ca021c0a90416183c14f8ec322f20ba41d78042807f00fc63e82030d9500fe104905480732fec11e8dda806f18ec4f340338046) (ReplayFast.packedGroup 5 0x4b40a08331056a06f446c85370cae033416e4005804628b451d80792156008c51585c1145e1a0434e80030426289c0a386570c8201fc04c855302e601ec3b481bf05d60ed428a878b0a020952001c011009a001c004808d150a1a0434e80231502001418d80030b72140c22b8267037e003c0098a4b086a17e401481090d4a0fa432b86131186275c06882bb0192005c1b3904316b6029c5b040138022001c026800904ce06fc22b8023011a2a04002831b000616e411080790cae10dc084400f8046004402680070012023441d8a81002603341c685f9001e292a009c023002201340038009011a286c54280051e46004c39d877d1996099c0df869d1502000c2dc879700f2113421b8b7504521912009c00908ae140c008804d000e023418481d102223be414440098022001c002831b000616e40118009004a2a0452c8013037e01e42e59117086e11742aa8661150a1a0408488fd0cae1454300900d149617e435286130bd2350c7aa8303076a1bb40d085070611004e008800700120134006c1dd099e02b2004c0110012003432b8011009a001c0ee80050636000c2dc80230a0207c4542808b150209b430b87350f5a275c35f83e4801b07dc004c009002206fc002831b000616e4011800d093a195c05c801300f2006454190ab0215006605c8657037e0064531840f0211006635b81e30f520d6c131876280270044002831b000616e40118a6515022a144eb85170c2e0aec312400d80b600440df8007000a0c6c011801b010212f4009800d15060964531400d802206fc00d8013004601e400481df001a296c53389d9149a0aec05883d8801b00440038081097a06fc002831b000616e412c80290b8a297a004c011037e002400680190c0a15742f683c52156006e0df8023150200c4032401992fe00440df8009001a008c855801a801b004400380050636000c2dc802300e6236432b800d010212f403c801912fe004a00cc65700322a0c531829705b10066084810a801b008c5328a81150a023c1f44009801209d400881bf004600344bf8447002631bc63f400d801209d419e8006801300140048f55000e00440df804d0046183c24280190386164c19083030ce2066400685051c320a3c197801b010201a40a8844700f2004c13487a713460d644d0401b95022a14161802a80330a2c2c991b48013008c189827904ee00140038313065e0cdc00881bf001210bc29681c102c6108c5ed8013804601e47ee87f28013008c004897f088d0046000800680170c84351862b079617ba003c0030016001c2e28096800f002c0038005064a3b0c77d804901fe0b548ae832901ca)) (q (ReplayFast.packedGroup 4 0x8c15a800711b23fac1058008800f00340058023012e000c15a80a3000a0ab41208feb000e0ba48bc811311b222e4004400d800a000c6f792548017000c05b800480132b4c56b88c9151e27a46978ad0800f001417d8002800b0024516800500060034003800b0156169c2d181f9117d001e0018f61004e0a9c0068009150a008c5408a2d000e06fc002804d001e286c0088335039607440ed871b0e9e048453288f1013d0046006800f00060a9c002832d171206cc46b400f80063d840fc856100122a140118a81000e06fc00282ad0616212c18d812914c9002e0068009150a1a0441d8023150228b400381bf000a013400182ad0156263419c83330ac207e410c81bd0396076c18d884b065a299400588bf0a2e195c2ce88030c2e08cc25e8ec7206100360048a2d0532000a004c007037e00140268003011a135c00a90331446130c50e4007800a0134001802309aa14240038081210e23848a981f1145628bc511861b0fd619b42ce81cd1f463b1c37886d31f52289c8ac8619091608c411e8bf4800f001402682671459001600280030532008c00390ab1501001e00390ab1509001e01180790b820014026869d000e077428081f114b20034532807d1ffa292a003c02300f206fc21b85c1000a000c15690ab222e0194346845d24a6) (ReplayFast.packedGroup 0 0x14000800d0016000c15680050482))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26212 : (runProg 6 (evenMask 217) (s26212,get4 s26212 0) p26212).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [57] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h46 h64 h84 h91 h94 h100 h109 h114 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u26 := (R u28 (R u27 (R u20 Z1396 20) 27) 28)
  have u32 := (R u28 (R u27 (R u20 Z1399 20) 27) 28)
  have u12 := (R u28 (R u27 (R u20 Z1402 20) 27) 28)
  have u60 := (R u28 (R u27 (R u20 Z1403 20) 27) 28)
  have u45 := (R u109 Z2295 109)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s26212 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4228,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,Z5265,Z864,Z864⟩,⟨Z1974,Z6812,Z1974,Z1974⟩,⟨(R u126 (R u114 Z2803 114) 126),Z7611,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨Z263,(R Z4480 u100 100),Z263,Z263⟩,⟨Z1115,(R (R Z5415 u26 26) u60 60),Z1115,Z1115⟩,⟨(R Z2186 u122 122),Z6895,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 (R u27 Z3031 27) 57),Z7846,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4727 u127 127),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1473,(R Z5702 u100 100),Z1473,Z1473⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7075,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3528⟩,⟨⟨Z682,(R (R Z4866 u12 12) u60 60),Z682,Z682⟩,⟨(R Z1814 u100 100),Z6515,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2619,Z7364,Z2619,Z2619⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4278 u26 26),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5342 u26 26) u32 32),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u71 Z2016 71),Z6832,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2852,Z7632,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z320 71),Z4528,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R (R Z5591 u32 32) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2224,Z6925,Z2224,Z2224⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z487,(R Z4774 u12 12),Z487,Z487⟩,⟨Z1582,Z5770,Z1582,Z1582⟩,⟨Z2432,Z7200,Z2432,Z2432⟩,Z3647⟩,⟨⟨(R u7 Z720 7),(R Z4941 u26 26),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1831,Z6730,Z1831,Z1831⟩,⟨Z2651,Z7490,Z2651,Z2651⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4371 u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z989 20),(R (R (R Z5362 u26 26) u100 100) u127 127),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2064,Z6859,Z2064,Z2064⟩,⟨(R Z2900 u64 64),Z7723,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4603,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1222,(R (R Z5623 u32 32) u60 60),Z1222,Z1222⟩,⟨Z2244,Z6966,Z2244,Z2244⟩,Z3351⟩,⟨⟨Z573,(R (R (R Z4797 u12 12) u26 26) u60 60),Z573,Z573⟩,⟨(R u1 Z1672 1),(R Z5864 u60 60),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2493,Z7261,Z2493,Z2493⟩,Z3696⟩,⟨⟨(R Z780 u12 12),(R Z4998 u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u109 Z1902 109),Z6762,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u20 Z2685 20),Z7537,(R u20 Z2685 20),(R u20 Z2685 20)⟩,(R (R Z3999 u12 12) u32 32)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4443 u32 32),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1076,(R Z5386 u26 26),Z1076,Z1076⟩,⟨(R u121 Z2125 121),Z6877,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2935 57),Z7801,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4695,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1322,(R Z5668 u100 100),Z1322,Z1322⟩,⟨(R Z2293 u100 100),Z7011,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3425⟩,⟨⟨Z620,(R (R Z4842 u12 12) u100 100),Z620,Z620⟩,⟨(R u114 Z1746 114),Z6081,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u121 Z2548 121),Z7300,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3762⟩,⟨⟨Z805,(R (R Z5235 u32 32) u100 100),Z805,Z805⟩,⟨(R Z1948 u46 46),Z6793,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2758,Z7582,Z2758,Z2758⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4244,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z907,(R Z5296 u60 60),Z907,Z907⟩,⟨(R u7 Z1981 7),Z6816,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2812 126),Z7615,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z270,(R Z4494 u100 100),Z270,Z270⟩,⟨(R Z1124 u94 94),(R Z5512 u32 32),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2194,Z6899,Z2194,Z2194⟩,(R u121 Z3046 121)⟩,⟨⟨Z472,(R (R Z4739 u12 12) u100 100),Z472,Z472⟩,⟨Z1490,(R (R Z5706 u100 100) u127 127),Z1490,Z1490⟩,⟨(R u126 Z2386 126),Z7100,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3589⟩,⟨⟨(R Z699 u94 94),(R Z4885 u12 12),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1819,Z6713,Z1819,Z1819⟩,⟨Z2634,Z7389,Z2634,Z2634⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4294 u26 26),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 (R u20 Z975 20) 28),(R (R Z5348 u26 26) u32 32),(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨(R u71 Z2022 71),Z6837,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2863,Z7683,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z325 71),(R Z4546 u60 60),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5597 u32 32) u100 100) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2232,Z6931,Z2232,Z2232⟩,(R u62 Z3192 62)⟩,⟨⟨Z492,(R (R Z4782 u12 12) u60 60),Z492,Z492⟩,⟨(R Z1603 u127 127),(R Z5784 u60 60),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2452 u127 127),Z7216,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3656⟩,⟨⟨(R u71 Z733 71),(R Z4947 u26 26),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1835,Z6740,Z1835,Z1835⟩,⟨Z2658,Z7495,Z2658,Z2658⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4404,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1047,(R Z5370 u26 26),Z1047,Z1047⟩,⟨(R Z2078 u100 100),Z6863,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2911,Z7730,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z341 7),(R Z4616 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1230 u84 84),(R (R Z5636 u32 32) u60 60),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2271,Z6970,Z2271,Z2271⟩,Z3359⟩,⟨⟨Z579,(R (R Z4824 u12 12) u60 60),Z579,Z579⟩,⟨(R u65 Z1695 65),(R Z5870 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2503 u128 128),Z7265,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3712⟩,⟨⟨Z788,(R Z5194 u26 26),Z788,Z788⟩,⟨Z1909,Z6766,Z1909,Z1909⟩,⟨(R u114 Z2703 114),Z7557,(R u114 Z2703 114),(R u114 Z2703 114)⟩,(R Z4022 u12 12)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4455 u32 32),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1088,(R Z5398 u26 26),Z1088,Z1088⟩,⟨Z2151,Z6881,Z2151,Z2151⟩,⟨(R u57 Z2948 57),Z7813,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4700,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5673 u100 100),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u109 Z2326 109),Z7035,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3449⟩,⟨⟨(R u109 Z644 109),(R (R (R Z4847 u12 12) u60 60) u100 100),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u114 Z1758 114),Z6097,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u114 Z2590 114),Z7323,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3786⟩,⟨⟨Z810,(R (R Z5245 u32 32) u60 60),Z810,Z810⟩,⟨Z1952,Z6799,Z1952,Z1952⟩,⟨(R Z2767 u125 125),Z7586,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4262 u26 26) u32 32),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z911 u84 84),(R (R Z5327 u26 26) u32 32),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u7 Z1990 7),Z6821,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2818 126),Z7623,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z294,(R Z4502 u100 100),Z294,Z294⟩,⟨Z1129,(R Z5528 u100 100),Z1129,Z1129⟩,⟨Z2212,Z6916,Z2212,Z2212⟩,Z3105⟩,⟨⟨Z479,(R Z4746 u12 12),Z479,Z479⟩,⟨(R (R Z1498 u94 94) u125 125),Z5743,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2393 126),Z7126,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3596⟩,⟨⟨(R Z704 u94 94),(R (R Z4899 u12 12) u60 60),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1823,Z6718,Z1823,Z1823⟩,⟨Z2642,Z7414,Z2642,Z2642⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4300 u26 26),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 (R u20 Z981 20) 28),(R (R Z5352 u26 26) u100 100),(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨Z2041,Z6850,Z2041,Z2041⟩,⟨Z2874,Z7702,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z329 71),Z4564,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R Z5608 u32 32),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2236,Z6938,Z2236,Z2236⟩,Z3231⟩,⟨⟨Z520,(R (R (R Z4787 u12 12) u26 26) u100 100),Z520,Z520⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5800 u60 60),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7224,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3671⟩,⟨⟨(R u71 Z742 71),(R Z4966 u32 32),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1839,Z6750,Z1839,Z1839⟩,⟨Z2662,Z7499,Z2662,Z2662⟩,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4422 u32 32) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1058,(R Z5375 u26 26),Z1058,Z1058⟩,⟨Z2083,Z6867,Z2083,Z2083⟩,⟨Z2920,Z7777,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z361 71),Z4655,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1234 u84 84),(R (R Z5648 u32 32) u60 60),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2278,Z6977,Z2278,Z2278⟩,Z3376⟩,⟨⟨Z587,(R (R Z4831 u12 12) u32 32),Z587,Z587⟩,⟨(R u65 Z1703 65),Z6021,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,Z7281,Z2507,Z2507⟩,Z3719⟩,⟨⟨Z796,(R Z5199 u26 26),Z796,Z796⟩,⟨Z1924,Z6777,Z1924,Z1924⟩,⟨Z2740,Z7567,Z2740,Z2740⟩,(R Z4038 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4463 u32 32) u60 60),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1101,(R (R Z5402 u26 26) u127 127),Z1101,Z1101⟩,⟨(R Z2162 u46 46),Z6886,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2961 121),Z7823,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4706 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 (R u27 Z1349 27) 28),(R Z5688 u100 100),(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R u109 Z2334 109),Z7059,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3458⟩,⟨⟨Z654,(R Z4852 u12 12),Z654,Z654⟩,⟨Z1787,Z6357,Z1787,Z1787⟩,⟨(R u114 Z2602 114),Z7329,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3803⟩,⟨⟨(R u65 Z843 65),(R Z5249 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1957,Z6803,Z1957,Z1957⟩,⟨Z2772,Z7600,Z2772,Z2772⟩,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4268 u26 26) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z956,(R Z5337 u26 26),Z956,Z956⟩,⟨(R u71 Z2007 71),Z6827,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2830,Z7627,Z2830,Z2830⟩⟩,⟨⟨Z298,(R (R Z4510 u100 100) u127 127),Z298,Z298⟩,⟨(R u7 Z1141 7),(R Z5583 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2220,Z6920,Z2220,Z2220⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨Z483,(R (R Z4768 u12 12) u26 26),Z483,Z483⟩,⟨(R u62 Z1520 62),(R Z5750 u60 60),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2418,Z7179,Z2418,Z2418⟩,Z3633⟩,⟨⟨(R u7 Z713 7),(R Z4925 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1827,Z6724,Z1827,Z1827⟩,⟨Z2646,Z7442,Z2646,Z2646⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4307 u26 26) u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 (R u20 Z985 20) 28),(R (R Z5358 u26 26) u100 100),(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨Z2052,Z6855,Z2052,Z2052⟩,⟨Z2878,Z7708,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z333 71),(R Z4584 u60 60),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1182,(R (R Z5615 u32 32) u60 60),Z1182,Z1182⟩,⟨Z2240,Z6955,Z2240,Z2240⟩,(R Z3235 u64 64)⟩,⟨⟨Z541,(R (R Z4792 u12 12) u26 26),Z541,Z541⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z5816 u60 60) u127 127),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2481,Z7234,Z2481,Z2481⟩,Z3677⟩,⟨⟨(R u71 Z749 71),(R Z4981 u32 32),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1894,Z6757,Z1894,Z1894⟩,⟨Z2666,Z7520,Z2666,Z2666⟩,(R (R Z3988 u12 12) u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4432 u32 32),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1072,(R (R Z5380 u26 26) u60 60),Z1072,Z1072⟩,⟨(R u121 Z2117 121),Z6872,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2928 u128 128),Z7789,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4666 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1271 121),(R Z5658 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2287,Z6990,Z2287,Z2287⟩,Z3386⟩,⟨⟨(R Z596 u92 92),(R (R (R Z4837 u12 12) u32 32) u127 127),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1723,Z6053,Z1723,Z1723⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7294,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3758⟩,⟨⟨Z800,(R (R Z5207 u26 26) u127 127),Z800,Z800⟩,⟨Z1931,Z6786,Z1931,Z1931⟩,⟨Z2745,Z7577,Z2745,Z2745⟩,Z4056⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4470 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1106,(R (R Z5411 u26 26) u127 127),Z1106,Z1106⟩,⟨Z2177,Z6890,Z2177,Z2177⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7830,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4720 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,(R Z5698 u100 100),Z1461,Z1461⟩,⟨(R (R u109 Z2344 109) u125 125),Z7068,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3472⟩,⟨⟨Z669,(R (R Z4857 u12 12) u60 60),Z669,Z669⟩,⟨Z1802,Z6441,Z1802,Z1802⟩,⟨(R (R u114 Z2610 114) u122 122),Z7340,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3823⟩,⟨⟨(R u65 Z851 65),(R Z5255 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1968,Z6807,Z1968,Z1968⟩,⟨(R u62 Z2786 62),Z7604,(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R Z4208 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4235,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z895,(R Z5266 u60 60),Z895,Z895⟩,⟨Z1975,Z6813,Z1975,Z1975⟩,⟨(R u126 Z2806 126),Z7612,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z267,(R Z4486 u100 100),Z267,Z267⟩,⟨Z1118,(R (R Z5416 u26 26) u127 127),Z1118,Z1118⟩,⟨(R Z2187 u122 122),Z6896,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3032 57),Z7847,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z467,(R (R Z4732 u60 60) u127 127),Z467,Z467⟩,⟨Z1484,(R (R Z5703 u60 60) u100 100),Z1484,Z1484⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7078,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3531⟩,⟨⟨Z689,(R Z4869 u12 12),Z689,Z689⟩,⟨(R Z1815 u100 100),Z6611,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2620,Z7365,Z2620,Z2620⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4279 u26 26),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z969 u91 91),(R (R Z5343 u26 26) u32 32),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2018 71),Z6833,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2854,Z7639,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z321 71),Z4535,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R (R Z5593 u32 32) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2225,Z6926,Z2225,Z2225⟩,(R u62 Z3181 62)⟩,⟨⟨Z488,(R Z4775 u12 12),Z488,Z488⟩,⟨(R Z1600 u91 91),(R Z5772 u60 60),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2434,Z7202,Z2434,Z2434⟩,Z3649⟩,⟨⟨(R u7 Z722 7),(R Z4942 u26 26),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1832,Z6732,Z1832,Z1832⟩,⟨Z2652,Z7492,Z2652,Z2652⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4372 u32 32),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 (R u20 Z990 20) 28),(R Z5364 u26 26),(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z2070,Z6860,Z2070,Z2070⟩,⟨(R Z2903 u64 64),Z7725,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4608,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1223,(R (R Z5624 u32 32) u127 127),Z1223,Z1223⟩,⟨Z2247,Z6967,Z2247,Z2247⟩,Z3352⟩,⟨⟨Z574,(R (R (R Z4798 u12 12) u26 26) u127 127),Z574,Z574⟩,⟨(R u65 Z1689 65),(R Z5866 u60 60),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2495,Z7262,Z2495,Z2495⟩,Z3707⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z5000 u60 60) u100 100),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1903,Z6763,Z1903,Z1903⟩,⟨(R u114 Z2693 114),Z7547,(R u114 Z2693 114),(R u114 Z2693 114)⟩,(R (R Z4002 u12 12) u100 100)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4450 u32 32),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1077,(R Z5387 u26 26),Z1077,Z1077⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6878,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2937 57),Z7804,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4696,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5669 u100 100),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R Z2294 u100 100),Z7012,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3427⟩,⟨⟨(R Z621 u45 45),(R (R Z4844 u12 12) u100 100),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u114 Z1755 114),Z6083,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u121 Z2550 121),Z7303,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3763⟩,⟨⟨Z806,(R Z5237 u32 32),Z806,Z806⟩,⟨(R Z1949 u46 46),Z6794,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2761,Z7583,Z2761,Z2761⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4248 u60 60),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u114 Z908 114),Z5307,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u7 Z1984 7),Z6817,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2813 126),Z7616,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z286,(R Z4495 u100 100),Z286,Z286⟩,⟨(R Z1126 u94 94),(R Z5514 u32 32),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2198,Z6900,Z2198,Z2198⟩,(R u121 Z3047 121)⟩,⟨⟨Z476,(R Z4740 u12 12),Z476,Z476⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5707 u60 60) u100 100) u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 Z2388 126),Z7102,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3591⟩,⟨⟨(R Z701 u94 94),(R Z4886 u12 12),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1820,Z6715,Z1820,Z1820⟩,⟨Z2635,Z7396,Z2635,Z2635⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4295 u26 26),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z977 20),(R (R Z5349 u26 26) u32 32),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u71 Z2023 71),Z6838,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2864,Z7697,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z326 71),(R Z4548 u60 60),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),(R Z5598 u32 32),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2233,Z6932,Z2233,Z2233⟩,(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩,⟨⟨Z493,(R (R Z4783 u12 12) u127 127),Z493,Z493⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5785 u127 127),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2454,Z7218,Z2454,Z2454⟩,Z3663⟩,⟨⟨(R u71 Z736 71),(R Z4949 u26 26),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1836,Z6741,Z1836,Z1836⟩,⟨Z2659,Z7496,Z2659,Z2659⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4408,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1049,(R (R Z5371 u26 26) u60 60),Z1049,Z1049⟩,⟨(R Z2079 u100 100),Z6864,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2914,Z7732,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z342 7),(R Z4618 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1231 u84 84),(R Z5644 u32 32),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2272,Z6973,Z2272,Z2272⟩,Z3372⟩,⟨⟨Z581,(R (R (R Z4826 u12 12) u32 32) u100 100),Z581,Z581⟩,⟨(R u65 Z1698 65),(R (R Z5871 u60 60) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2504 u128 128),Z7267,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3713⟩,⟨⟨Z790,(R (R Z5195 u26 26) u32 32),Z790,Z790⟩,⟨(R u109 Z1911 109),Z6770,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R (R Z2717 u84 84) u100 100),Z7563,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,(R Z4030 u12 12)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z4458 u32 32),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1098,(R Z5399 u26 26),Z1098,Z1098⟩,⟨(R Z2157 u46 46),Z6883,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2955 121),Z7818,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4702 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 (R u27 Z1342 27) 28),(R Z5676 u100 100),(R u28 (R u27 Z1342 27) 28),(R u28 (R u27 Z1342 27) 28)⟩,⟨(R u109 Z2328 109),Z7041,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3451⟩,⟨⟨Z646,(R (R (R Z4848 u12 12) u100 100) u127 127),Z646,Z646⟩,⟨(R Z1760 u100 100),Z6133,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u114 Z2593 114),Z7325,(R u114 Z2593 114),(R u114 Z2593 114)⟩,Z3787⟩,⟨⟨Z811,(R (R Z5246 u32 32) u127 127),Z811,Z811⟩,⟨Z1953,Z6800,Z1953,Z1953⟩,⟨(R Z2769 u125 125),Z7587,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4263 u26 26) u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R Z5331 u26 26),Z917,Z917⟩,⟨(R u7 Z1992 7),Z6822,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2825,Z7624,Z2825,Z2825⟩⟩,⟨⟨Z295,(R Z4504 u100 100),Z295,Z295⟩,⟨(R u7 Z1132 7),(R Z5529 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2216,Z6917,Z2216,Z2216⟩,(R (R Z3118 u122 122) u128 128)⟩,⟨⟨Z480,(R Z4748 u12 12),Z480,Z480⟩,⟨(R Z1499 u125 125),Z5747,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2394 126),Z7139,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3613⟩,⟨⟨Z705,(R (R Z4901 u12 12) u60 60),Z705,Z705⟩,⟨Z1824,Z6719,Z1824,Z1824⟩,⟨Z2643,Z7416,Z2643,Z2643⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4303 u26 26),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z982 20),(R (R Z5353 u26 26) u100 100),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2042,Z6851,Z2042,Z2042⟩,⟨(R Z2875 u127 127),Z7703,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4571,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),(R Z5610 u32 32),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2237,Z6939,Z2237,Z2237⟩,(R Z3232 u64 64)⟩,⟨⟨Z523,(R (R Z4788 u12 12) u26 26),Z523,Z523⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5807,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7225,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3672⟩,⟨⟨(R u71 Z745 71),Z4975,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1842,Z6751,Z1842,Z1842⟩,⟨Z2663,Z7500,Z2663,Z2663⟩,Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4423 u32 32) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1064,(R Z5377 u26 26),Z1064,Z1064⟩,⟨(R u57 Z2086 57),Z6868,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2923,Z7778,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z362 71),Z4656,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5650 u32 32) u60 60),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2280,Z6978,Z2280,Z2280⟩,Z3382⟩,⟨⟨Z590,(R (R Z4833 u12 12) u32 32),Z590,Z590⟩,⟨(R u65 Z1704 65),Z6035,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),Z7285,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3722⟩,⟨⟨Z797,(R Z5201 u26 26),Z797,Z797⟩,⟨Z1925,Z6779,Z1925,Z1925⟩,⟨Z2741,Z7569,Z2741,Z2741⟩,(R (R Z4042 u12 12) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4464 u32 32) u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1102,(R Z5408 u26 26),Z1102,Z1102⟩,⟨Z2166,Z6887,Z2166,Z2166⟩,⟨(R u121 Z2962 121),Z7824,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4707 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u27 Z1358 27),(R Z5689 u100 100),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u109 Z2336 109),Z7060,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3469⟩,⟨⟨Z657,(R Z4854 u12 12),Z657,Z657⟩,⟨Z1788,Z6405,Z1788,Z1788⟩,⟨(R u114 Z2605 114),Z7330,(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3805⟩,⟨⟨(R u65 Z845 65),(R Z5251 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1960,Z6804,Z1960,Z1960⟩,⟨(R u62 Z2774 62),Z7601,(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R Z4202 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4271 u26 26),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5338 u26 26) u60 60),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u71 Z2010 71),Z6828,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2834,Z7628,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4512 u100 100) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R (R Z5587 u32 32) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2221,Z6921,Z2221,Z2221⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨Z484,(R (R Z4771 u12 12) u32 32),Z484,Z484⟩,⟨Z1553,Z5756,Z1553,Z1553⟩,⟨Z2426,Z7185,Z2426,Z2426⟩,Z3642⟩,⟨⟨(R u7 Z714 7),Z4933,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1828,Z6725,Z1828,Z1828⟩,⟨Z2647,Z7472,Z2647,Z2647⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4308 u26 26) u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z986 20),(R (R Z5359 u26 26) u100 100),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2053,Z6856,Z2053,Z2053⟩,⟨Z2884,Z7713,Z2884,Z2884⟩⟩,⟨⟨Z334,Z4594,Z334,Z334⟩,⟨(R u20 Z1195 20),(R Z5618 u32 32),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2241,Z6957,Z2241,Z2241⟩,Z3319⟩,⟨⟨(R Z543 u91 91),(R (R Z4794 u12 12) u26 26),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1659,Z5847,Z1659,Z1659⟩,⟨Z2485,Z7246,Z2485,Z2485⟩,Z3689⟩,⟨⟨(R u71 Z751 71),(R Z4982 u32 32),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1897 u45 45),Z6758,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2672,Z7521,Z2672,Z2672⟩,(R Z3994 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4434 u32 32),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1073,(R (R Z5381 u26 26) u127 127),Z1073,Z1073⟩,⟨(R u121 Z2119 121),Z6874,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2929 u128 128),Z7796,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4668 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),(R Z5659 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2289 u100 100),Z7002,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3390⟩,⟨⟨(R Z597 u92 92),(R (R Z4838 u12 12) u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1735 u50 50),Z6057,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7295,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3759⟩,⟨⟨Z801,(R Z5223 u100 100),Z801,Z801⟩,⟨Z1937,Z6788,Z1937,Z1937⟩,⟨Z2748,Z7579,Z2748,Z2748⟩,(R Z4071 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4474 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R Z5412 u26 26),Z1108,Z1108⟩,⟨Z2180,Z6892,Z2180,Z2180⟩,⟨Z3018,Z7834,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z430 65),(R Z4722 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1469,(R Z5699 u100 100),Z1469,Z1469⟩,⟨(R (R u109 Z2345 109) u125 125),Z7069,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3519⟩,⟨⟨(R Z676 u46 46),(R (R Z4858 u12 12) u127 127),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1803,Z6443,Z1803,Z1803⟩,⟨(R (R u114 Z2611 114) u122 122),Z7342,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3824⟩,⟨⟨(R u65 Z853 65),(R (R Z5256 u60 60) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1971,Z6809,Z1971,Z1971⟩,⟨(R u62 Z2787 62),Z7605,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4236,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u114 Z897 114),Z5268,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1976,Z6814,Z1976,Z1976⟩,⟨(R u126 Z2807 126),Z7613,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z268,(R Z4487 u100 100),Z268,Z268⟩,⟨Z1121,(R (R (R Z5417 u26 26) u60 60) u127 127),Z1121,Z1121⟩,⟨(R Z2188 u122 122),Z6897,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u57 (R u27 Z3033 27) 57)⟩,⟨⟨Z469,(R (R Z4735 u12 12) u26 26),Z469,Z469⟩,⟨Z1485,(R (R Z5704 u100 100) u127 127),Z1485,Z1485⟩,⟨(R u126 (R u109 Z2382 109) 126),Z7093,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3534⟩,⟨⟨Z691,(R Z4871 u12 12),Z691,Z691⟩,⟨(R Z1816 u100 100),Z6655,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2623,Z7367,Z2623,Z2623⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4280 u26 26),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u28 (R u20 Z972 20) 28),(R (R Z5345 u26 26) u32 32),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R u71 Z2019 71),Z6834,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2855,Z7657,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z322 71),Z4536,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R (R Z5595 u32 32) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2226,Z6928,Z2226,Z2226⟩,(R u62 Z3188 62)⟩,⟨⟨Z490,(R Z4779 u12 12),Z490,Z490⟩,⟨(R (R Z1601 u91 91) u127 127),Z5779,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u109 Z2438 109),Z7206,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3651⟩,⟨⟨(R u7 Z723 7),(R Z4943 u26 26),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1833,Z6733,Z1833,Z1833⟩,⟨Z2656,Z7493,Z2656,Z2656⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4374 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R Z5366 u26 26),Z1023,Z1023⟩,⟨Z2072,Z6861,Z2072,Z2072⟩,⟨(R Z2904 u64 64),Z7728,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4610,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1228,(R Z5633 u32 32),Z1228,Z1228⟩,⟨Z2253,Z6968,Z2253,Z2253⟩,Z3353⟩,⟨⟨Z576,(R (R Z4813 u12 12) u32 32),Z576,Z576⟩,⟨(R u65 Z1692 65),(R (R Z5868 u60 60) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2498,Z7263,Z2498,Z2498⟩,Z3708⟩,⟨⟨Z785,(R (R Z5001 u100 100) u127 127),Z785,Z785⟩,⟨(R u109 Z1905 109),Z6764,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u114 Z2694 114),Z7548,(R u114 Z2694 114),(R u114 Z2694 114)⟩,(R Z4014 u12 12)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4451 u32 32),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1079,(R (R Z5388 u26 26) u60 60),Z1079,Z1079⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6879,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2939 57),Z7808,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z386,Z4698,Z386,Z386⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5670 u60 60) u100 100),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u109 Z2323 109),Z7019,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3443⟩,⟨⟨(R u109 Z632 109),(R (R Z4845 u12 12) u100 100),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1756,Z6087,Z1756,Z1756⟩,⟨(R u121 Z2551 121),Z7307,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3764⟩,⟨⟨Z807,(R Z5238 u32 32),Z807,Z807⟩,⟨(R Z1950 u46 46),Z6795,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2764,Z7584,Z2764,Z2764⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4252 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u114 Z909 114),(R Z5308 u60 60),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u7 Z1986 7),Z6818,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u114 Z2815 114) 126),Z7617,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨Z288,(R Z4496 u100 100),Z288,Z288⟩,⟨(R Z1127 u94 94),(R Z5516 u32 32),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2207,Z6905,Z2207,Z2207⟩,(R u121 Z3058 121)⟩,⟨⟨Z477,(R Z4741 u12 12),Z477,Z477⟩,⟨(R (R Z1496 u94 94) u125 125),Z5721,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 Z2390 126),Z7105,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3593⟩,⟨⟨(R Z702 u94 94),(R (R Z4887 u12 12) u60 60),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1821,Z6716,Z1821,Z1821⟩,⟨Z2638,Z7398,Z2638,Z2638⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4296 u26 26),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 (R u20 Z978 20) 28),(R (R (R Z5350 u26 26) u32 32) u60 60),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z2024,Z6848,Z2024,Z2024⟩,⟨(R Z2872 u127 127),Z7700,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4556,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R Z5599 u32 32),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2234,Z6933,Z2234,Z2234⟩,(R u126 Z3207 126)⟩,⟨⟨Z506,(R (R Z4785 u12 12) u26 26),Z506,Z506⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5788 u60 60) u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2463,Z7220,Z2463,Z2463⟩,Z3665⟩,⟨⟨(R u71 Z739 71),(R (R Z4950 u26 26) u60 60),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1837,Z6743,Z1837,Z1837⟩,⟨Z2660,Z7497,Z2660,Z2660⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4412,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1051,(R (R Z5372 u26 26) u127 127),Z1051,Z1051⟩,⟨(R Z2081 u100 100),Z6865,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2916,Z7769,Z2916,Z2916⟩⟩,⟨⟨(R u7 Z343 7),(R Z4620 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1232,(R (R Z5645 u32 32) u60 60),Z1232,Z1232⟩,⟨Z2274,Z6974,Z2274,Z2274⟩,Z3373⟩,⟨⟨Z583,(R (R Z4828 u12 12) u32 32),Z583,Z583⟩,⟨(R u65 Z1700 65),(R (R Z5872 u60 60) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2505 u128 128),Z7273,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3716⟩,⟨⟨Z791,(R (R Z5196 u26 26) u100 100),Z791,Z791⟩,⟨(R u109 Z1914 109),Z6772,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2719,Z7564,Z2719,Z2719⟩,(R Z4031 u12 12)⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),(R Z4459 u32 32),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1099,(R Z5400 u26 26),Z1099,Z1099⟩,⟨(R Z2159 u46 46),Z6884,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2956 121),Z7820,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4703 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 (R u27 Z1346 27) 28),(R (R Z5678 u60 60) u100 100),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R u109 Z2330 109),Z7054,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3454⟩,⟨⟨Z652,(R Z4849 u12 12),Z652,Z652⟩,⟨Z1765,Z6245,Z1765,Z1765⟩,⟨(R u114 Z2598 114),Z7327,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3789⟩,⟨⟨(R u1 Z823 1),(R Z5247 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1954,Z6801,Z1954,Z1954⟩,⟨(R Z2770 u125 125),Z7597,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4266 u26 26) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 (R u20 Z922 20) 27),(R Z5333 u26 26),(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,⟨(R u7 Z1995 7),Z6824,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2826,Z7625,Z2826,Z2826⟩⟩,⟨⟨Z296,(R (R Z4506 u60 60) u100 100),Z296,Z296⟩,⟨(R u7 Z1135 7),(R (R Z5530 u60 60) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2217,Z6918,Z2217,Z2217⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨Z481,(R (R Z4749 u12 12) u60 60),Z481,Z481⟩,⟨(R u62 Z1509 62),(R Z5748 u60 60),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2401,Z7158,Z2401,Z2401⟩,Z3620⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4903 u12 12) u60 60) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1825,Z6720,Z1825,Z1825⟩,⟨Z2644,Z7419,Z2644,Z2644⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4304 u26 26),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z983 20),(R (R Z5354 u26 26) u100 100),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2044,Z6852,Z2044,Z2044⟩,⟨(R Z2876 u127 127),Z7705,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4576,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R Z5612 u32 32),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2238,Z6942,Z2238,Z2238⟩,(R Z3233 u64 64)⟩,⟨⟨Z526,(R (R Z4789 u12 12) u26 26),Z526,Z526⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5811,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7226,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3674⟩,⟨⟨(R u71 Z746 71),(R Z4977 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1871,Z6753,Z1871,Z1871⟩,⟨Z2664,Z7508,Z2664,Z2664⟩,(R Z3984 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4427 u32 32),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1067,(R Z5378 u26 26),Z1067,Z1067⟩,⟨(R u121 Z2112 121),Z6869,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2925 u128 128),Z7780,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4660,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1268 121),(R (R Z5651 u32 32) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2281,Z6984,Z2281,Z2281⟩,Z3384⟩,⟨⟨(R Z593 u92 92),(R (R Z4835 u12 12) u32 32),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1706,Z6045,Z1706,Z1706⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7287,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3754⟩,⟨⟨Z798,(R Z5205 u26 26),Z798,Z798⟩,⟨Z1927,Z6780,Z1927,Z1927⟩,⟨Z2743,Z7571,Z2743,Z2743⟩,(R (R Z4046 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4466 u32 32) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R Z5409 u26 26),Z1103,Z1103⟩,⟨Z2173,Z6888,Z2173,Z2173⟩,⟨(R u121 Z2963 121),Z7825,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4708 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u27 Z1367 27),(R (R Z5691 u60 60) u100 100),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u109 Z2339 109),Z7061,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3470⟩,⟨⟨Z663,(R Z4855 u12 12),Z663,Z663⟩,⟨Z1790,Z6429,Z1790,Z1790⟩,⟨(R (R u114 Z2607 114) u122 122),Z7334,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3806⟩,⟨⟨(R u65 Z847 65),(R Z5253 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1961,Z6805,Z1961,Z1961⟩,⟨(R u62 Z2780 62),Z7602,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4203 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4272 u26 26),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5340 u26 26) u32 32) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2012 71),Z6830,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2836,Z7629,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z318 71),Z4516,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R (R Z5588 u32 32) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2222,Z6923,Z2222,Z2222⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z485,(R (R Z4772 u12 12) u100 100),Z485,Z485⟩,⟨(R u27 Z1566 27),Z5757,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u109 Z2428 109),Z7190,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3644⟩,⟨⟨(R u7 Z716 7),(R Z4935 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1829,Z6726,Z1829,Z1829⟩,⟨Z2648,Z7477,Z2648,Z2648⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4310 u26 26) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 (R u20 Z987 20) 28),(R (R Z5360 u26 26) u100 100),(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨Z2055,Z6857,Z2055,Z2055⟩,⟨Z2888,Z7716,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z335 7),Z4596,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1210,(R Z5620 u32 32),Z1210,Z1210⟩,⟨Z2242,Z6962,Z2242,Z2242⟩,Z3328⟩,⟨⟨(R Z544 u91 91),(R (R Z4795 u12 12) u26 26),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u1 Z1663 1),(R Z5848 u60 60),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2487,Z7247,Z2487,Z2487⟩,Z3690⟩,⟨⟨Z758,(R (R Z4989 u32 32) u60 60),Z758,Z758⟩,⟨(R u109 Z1899 109),Z6759,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u20 Z2673 20),Z7534,(R u20 Z2673 20),(R u20 Z2673 20)⟩,(R Z3996 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4435 u32 32),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1074,(R Z5383 u26 26),Z1074,Z1074⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6875,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R Z2930 u128 128),Z7798,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4670 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1280 121),(R (R Z5661 u60 60) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2290 u100 100),Z7003,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3413⟩,⟨⟨(R Z598 u92 92),(R (R Z4839 u12 12) u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1743,Z6065,Z1743,Z1743⟩,⟨(R u121 Z2544 121),Z7298,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3760⟩,⟨⟨Z803,Z5231,Z803,Z803⟩,⟨(R Z1945 u46 46),Z6789,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2755,Z7580,Z2755,Z2755⟩,(R Z4074 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4476 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1112,(R (R Z5413 u26 26) u60 60),Z1112,Z1112⟩,⟨(R Z2183 u122 122),Z6893,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3029 57),Z7835,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4724 u60 60),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1470,(R (R Z5700 u60 60) u100 100),Z1470,Z1470⟩,⟨(R (R u109 Z2346 109) u125 125),Z7073,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3525⟩,⟨⟨(R Z677 u46 46),(R Z4859 u12 12),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1805,Z6445,Z1805,Z1805⟩,⟨(R (R u114 Z2612 114) u122 122),Z7350,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3826⟩,⟨⟨(R u65 Z854 65),(R (R Z5257 u100 100) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1972,Z6810,Z1972,Z1972⟩,⟨(R u62 Z2792 62),Z7607,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4240,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u114 Z899 114),(R Z5275 u60 60),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1977,Z6815,Z1977,Z1977⟩,⟨(R u126 (R u114 Z2809 114) 126),Z7614,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨Z269,(R Z4488 u100 100),Z269,Z269⟩,⟨(R Z1123 u94 94),(R (R Z5509 u32 32) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2189,Z6898,Z2189,Z2189⟩,(R u57 (R u27 Z3034 27) 57)⟩,⟨⟨Z470,(R (R Z4738 u12 12) u32 32),Z470,Z470⟩,⟨Z1487,(R (R Z5705 u60 60) u100 100),Z1487,Z1487⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7098,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3575⟩,⟨⟨Z693,(R (R Z4874 u12 12) u60 60),Z693,Z693⟩,⟨Z1817,Z6675,Z1817,Z1817⟩,⟨Z2632,Z7380,Z2632,Z2632⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4286 u26 26),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z974 20),(R (R Z5347 u26 26) u32 32),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u71 Z2021 71),Z6835,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2857,Z7659,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z324 71),Z4540,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5596 u32 32) u60 60) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2230,Z6929,Z2230,Z2230⟩,(R u62 Z3190 62)⟩,⟨⟨Z491,(R Z4781 u12 12),Z491,Z491⟩,⟨(R (R Z1602 u91 91) u127 127),Z5783,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u109 Z2440 109),Z7213,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3653⟩,⟨⟨(R u7 Z725 7),(R Z4945 u26 26),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1834,Z6735,Z1834,Z1834⟩,⟨Z2657,Z7494,Z2657,Z2657⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4403,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1032,(R Z5368 u26 26),Z1032,Z1032⟩,⟨(R Z2077 u100 100),Z6862,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2908,Z7729,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z340 7),Z4611,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1229 u84 84),(R Z5635 u32 32),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2269,Z6969,Z2269,Z2269⟩,Z3355⟩,⟨⟨Z577,(R (R Z4814 u12 12) u100 100),Z577,Z577⟩,⟨(R u65 Z1694 65),(R Z5869 u60 60),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2501 u128 128),Z7264,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3710⟩,⟨⟨Z787,(R Z5052 u60 60),Z787,Z787⟩,⟨(R u109 Z1908 109),Z6765,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2697,Z7553,Z2697,Z2697⟩,(R Z4016 u12 12)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4452 u32 32),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1082,(R (R Z5389 u26 26) u127 127),Z1082,Z1082⟩,⟨Z2136,Z6880,Z2136,Z2136⟩,⟨(R u57 Z2943 57),Z7810,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4699,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5671 u100 100) u127 127),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u109 Z2325 109),Z7021,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3446⟩,⟨⟨(R u109 Z635 109),(R (R Z4846 u12 12) u100 100),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u114 Z1757 114),Z6093,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u114 Z2589 114),Z7321,(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3784⟩,⟨⟨Z809,(R Z5240 u32 32),Z809,Z809⟩,⟨Z1951,Z6798,Z1951,Z1951⟩,⟨(R Z2766 u125 125),Z7585,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4260 u26 26),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u114 Z910 114),(R Z5310 u60 60),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R u7 Z1987 7),Z6820,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u114 Z2816 114) 126),Z7621,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨Z293,(R Z4500 u100 100),Z293,Z293⟩,⟨(R Z1128 u94 94),(R (R Z5519 u32 32) u60 60),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2210,Z6909,Z2210,Z2210⟩,(R (R Z3069 u91 91) u127 127)⟩,⟨⟨Z478,(R Z4742 u12 12),Z478,Z478⟩,⟨(R (R Z1497 u94 94) u125 125),Z5734,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2391 126),Z7119,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3594⟩,⟨⟨(R Z703 u94 94),(R Z4898 u12 12),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1822,Z6717,Z1822,Z1822⟩,⟨Z2640,Z7409,Z2640,Z2640⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4299 u26 26),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 (R u20 Z979 20) 28),(R (R (R Z5351 u26 26) u32 32) u127 127),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨Z2030,Z6849,Z2030,Z2030⟩,⟨(R Z2873 u127 127),Z7701,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4562,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R (R Z5606 u32 32) u60 60),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2235,Z6937,Z2235,Z2235⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4786 u12 12) u26 26) u32 32),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1640,Z5798,Z1640,Z1640⟩,⟨Z2472,Z7223,Z2472,Z2472⟩,Z3670⟩,⟨⟨(R u71 Z740 71),(R (R Z4951 u26 26) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1838,Z6746,Z1838,Z1838⟩,⟨Z2661,Z7498,Z2661,Z2661⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4416 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,(R Z5373 u26 26),Z1054,Z1054⟩,⟨(R Z2082 u100 100),Z6866,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2917,Z7772,Z2917,Z2917⟩⟩,⟨⟨(R u7 Z344 7),Z4654,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1233 u84 84),(R (R Z5646 u32 32) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2275,Z6976,Z2275,Z2275⟩,Z3375⟩,⟨⟨Z585,(R (R Z4829 u12 12) u32 32),Z585,Z585⟩,⟨(R u65 Z1701 65),Z5977,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2506 u128 128),Z7275,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3718⟩,⟨⟨Z795,(R Z5197 u26 26),Z795,Z795⟩,⟨Z1920,Z6774,Z1920,Z1920⟩,⟨Z2735,Z7566,Z2735,Z2735⟩,(R Z4036 u12 12)⟩⟩,⟨⟨⟨Z194,(R (R Z4462 u32 32) u60 60),Z194,Z194⟩,⟨Z1100,(R (R Z5401 u26 26) u60 60),Z1100,Z1100⟩,⟨Z2160,Z6885,Z2160,Z2160⟩,⟨(R u121 Z2957 121),Z7821,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4704 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 (R u27 Z1347 27) 28),(R (R Z5679 u100 100) u127 127),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R u109 Z2332 109),Z7055,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3455⟩,⟨⟨Z653,(R Z4850 u12 12),Z653,Z653⟩,⟨Z1773,Z6257,Z1773,Z1773⟩,⟨(R u114 Z2599 114),Z7328,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3801⟩,⟨⟨(R u65 Z840 65),(R Z5248 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1955,Z6802,Z1955,Z1955⟩,⟨(R Z2771 u125 125),Z7598,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4116 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4267 u26 26) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 (R u20 Z926 20) 27),(R Z5335 u26 26),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨(R u7 Z1996 7),Z6825,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2827,Z7626,Z2827,Z2827⟩⟩,⟨⟨Z297,(R (R Z4508 u60 60) u100 100),Z297,Z297⟩,⟨(R u7 Z1139 7),(R (R Z5531 u100 100) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2219,Z6919,Z2219,Z2219⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨Z482,(R (R Z4750 u12 12) u127 127),Z482,Z482⟩,⟨(R u62 Z1510 62),(R Z5749 u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2407,Z7175,Z2407,Z2407⟩,Z3632⟩,⟨⟨(R u7 Z710 7),(R Z4921 u26 26),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1826,Z6723,Z1826,Z1826⟩,⟨Z2645,Z7421,Z2645,Z2645⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4306 u26 26) u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 (R u20 Z984 20) 28),(R (R Z5356 u26 26) u100 100),(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨Z2047,Z6854,Z2047,Z2047⟩,⟨(R Z2877 u127 127),Z7707,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4578,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R Z5614 u32 32),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2239,Z6946,Z2239,Z2239⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z540 u91 91),(R (R Z4790 u12 12) u26 26),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5812 u60 60),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7229,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3675⟩,⟨⟨(R u71 Z748 71),(R (R Z4979 u32 32) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1893 u45 45),Z6756,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2665,Z7518,Z2665,Z2665⟩,(R (R Z3986 u12 12) u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4431 u32 32),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1070,(R Z5379 u26 26),Z1070,Z1070⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6870,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R Z2926 u128 128),Z7787,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u71 Z364 71),Z4662,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1270 121),(R (R (R Z5652 u32 32) u60 60) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2284,Z6988,Z2284,Z2284⟩,Z3385⟩,⟨⟨(R Z595 u92 92),(R (R (R Z4836 u12 12) u32 32) u60 60),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1712,Z6051,Z1712,Z1712⟩,⟨(R u121 (R u114 Z2538 114) 121),Z7293,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3756⟩,⟨⟨Z799,(R (R Z5206 u26 26) u60 60),Z799,Z799⟩,⟨Z1928,Z6785,Z1928,Z1928⟩,⟨Z2744,Z7576,Z2744,Z2744⟩,(R (R Z4048 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4467 u32 32) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R (R Z5410 u26 26) u60 60),Z1105,Z1105⟩,⟨Z2175,Z6889,Z2175,Z2175⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7828,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4716 u60 60),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R (R Z5692 u100 100) u127 127),Z1447,Z1447⟩,⟨(R (R u109 Z2342 109) u125 125),Z7064,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3471⟩,⟨⟨Z666,(R Z4856 u12 12),Z666,Z666⟩,⟨Z1791,Z6431,Z1791,Z1791⟩,⟨(R (R u114 Z2608 114) u122 122),Z7338,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3809⟩,⟨⟨(R u65 Z849 65),(R Z5254 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1966,Z6806,Z1966,Z1966⟩,⟨(R u62 Z2781 62),Z7603,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4206 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4275 u26 26),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5341 u26 26) u32 32),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u71 Z2013 71),Z6831,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2848,Z7630,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z319 71),Z4520,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R (R Z5589 u32 32) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2223,Z6924,Z2223,Z2223⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z486,(R Z4773 u12 12),Z486,Z486⟩,⟨Z1581,(R Z5759 u60 60),Z1581,Z1581⟩,⟨(R u109 Z2429 109),Z7193,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3645⟩,⟨⟨(R u7 Z719 7),(R Z4938 u26 26),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1830,Z6729,Z1830,Z1830⟩,⟨Z2649,Z7489,Z2649,Z2649⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4311 u26 26) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 (R u20 Z988 20) 28),(R (R (R Z5361 u26 26) u60 60) u100 100),(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨Z2059,Z6858,Z2059,Z2059⟩,⟨(R Z2899 u64 64),Z7717,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4602,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1217,(R Z5622 u32 32),Z1217,Z1217⟩,⟨Z2243,Z6963,Z2243,Z2243⟩,Z3335⟩,⟨⟨(R Z545 u91 91),(R (R Z4796 u12 12) u26 26),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u1 Z1666 1),(R (R Z5852 u60 60) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2491,Z7258,Z2491,Z2491⟩,Z3691⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z4990 u32 32) u127 127),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1900,Z6761,Z1900,Z1900⟩,⟨(R u20 Z2676 20),Z7535,(R u20 Z2676 20),(R u20 Z2676 20)⟩,(R (R Z3998 u12 12) u32 32)⟩⟩,⟨⟨⟨Z141,(R Z4442 u32 32),Z141,Z141⟩,⟨Z1075,(R Z5385 u26 26),Z1075,Z1075⟩,⟨(R u121 Z2123 121),Z6876,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2933 57),Z7799,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4671 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1282 u91 91),(R (R Z5662 u100 100) u127 127),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2292 u100 100),Z7008,(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3415⟩,⟨⟨Z599,(R (R Z4840 u12 12) u100 100),Z599,Z599⟩,⟨(R u114 Z1744 114),Z6067,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u121 Z2547 121),Z7299,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3761⟩,⟨⟨Z804,(R Z5233 u60 60),Z804,Z804⟩,⟨(R Z1946 u46 46),Z6791,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2757,Z7581,Z2757,Z2757⟩,(R Z4076 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4478 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R (R Z5414 u26 26) u127 127),Z1114,Z1114⟩,⟨(R Z2185 u122 122),Z6894,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z3030 57),Z7844,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z440,(R Z4726 u127 127),Z440,Z440⟩,⟨Z1472,(R (R Z5701 u100 100) u127 127),Z1472,Z1472⟩,⟨(R (R u109 Z2347 109) u125 125),Z7074,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3527⟩,⟨⟨Z679,(R Z4861 u12 12),Z679,Z679⟩,⟨(R Z1813 u100 100),Z6513,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2613,Z7351,Z2613,Z2613⟩,Z3827⟩,⟨⟨(R u65 Z856 65),Z5264,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1973,Z6811,Z1973,Z1973⟩,⟨(R u126 Z2800 126),Z7608,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4220⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26212 ok26212)
