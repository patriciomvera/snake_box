import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s21341 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1144042960695672890) (lf 155659) (lf 155659)) (lf 1499191) (lf 140202699612367) (lf 3342673)) (node (node (lf 117658348617879) (lf 123159932829786) (lf 117658348617879) (lf 117658348617879)) (lf 5033746499) (lf 62129453998121) (lf 3416479)) (node (node (lf 14966841503) (lf 720660604922314760) (lf 14966841503) (lf 14966841503)) (lf 5302214727) (lf 16175194321) (lf 1144042958682406940)) (node (node (lf 102816082665643) (lf 8191327255104513048646) (lf 102816082665643) (lf 102816082665643)) (lf 119311441748167) (lf 3293449) (lf 1144016572013559860))) (node (node (node (lf 221195) (lf 15033172040) (lf 221195) (lf 221195)) (lf 450585) (lf 123710025113761) (lf 3490139)) (node (node (lf 14496768150) (lf 8855491123045232099428) (lf 14496768150) (lf 14496768150)) (lf 15436792007) (lf 131407411962027) (lf 102264782405656)) (node (node (lf 1008894837687255184) (lf 104457765552140) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1712209) (lf 111830139851395718072385586) (lf 117659019165736)) (node (lf 1433647) (lf 53332287348761) (lf 3375389) (lf 8412670159695316156468))) (node (node (node (lf 1433745) (lf 1144037464345411660) (lf 1433745) (lf 1433745)) (lf 855786745484361882) (lf 1892455) (lf 3539301)) (node (node (lf 18143888236557) (lf 792721503199559712) (lf 18143888236557) (lf 18143888236557)) (lf 57729796874249) (lf 1957999) (lf 6641602571436743295004)) (node (node (lf 88858040197222780681601030) (lf 720658405899026452) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1080978823360118928) (lf 17114783959) (lf 1144013272941756460)) (node (lf 12819226795) (lf 104576584825608357357961242) (lf 3391789) (lf 126455917625396))) (node (node (node (lf 14027202705) (lf 125358553464916) (lf 14027202705) (lf 14027202705)) (lf 140200551866551) (lf 131407143297191) (lf 3408241)) (node (node (lf 6375612447) (lf 972886379418288198) (lf 6375612447) (lf 6375612447)) (lf 1679437) (lf 140203773485231) (lf 7822338307344378200092)) (node (node (lf 2751782921) (lf 7969786166841337839658) (lf 2751782921) (lf 2751782921)) (lf 102762974726246480931749908) (lf 17114587327) (lf 123156845821996)) (node (lf 797232803100295312) (lf 6510321749) (lf 3350935) (lf 125356540198966)))) (node (node (node (node (lf 548883) (lf 1008918473160097864) (lf 548883) (lf 548883)) (lf 34638307581975) (lf 9371954918371161129118) (lf 3473749)) (node (node (lf 18143619768329) (lf 128657491050586) (lf 18143619768329) (lf 18143619768329)) (lf 55531042054213) (lf 132506789404841) (lf 3539325)) (node (node (lf 6509830173) (lf 127550328700936) (lf 6509830173) (lf 6509830173)) (lf 7449731143) (lf 132506789224625) (lf 94569274638376)) (node (lf 102266259734699) (lf 119311441649815) (lf 3244301) (lf 1008905279020531764))) (node (node (node (lf 9887652997286160605194) (lf 139653681070152) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 1531963) (lf 6913040483) (lf 3318163)) (node (node (lf 50031738740763) (lf 17047519332) (lf 50031738740763) (lf 50031738740763)) (lf 57729259987013) (lf 130857655943338) (lf 8412670144302153367576)) (node (node (lf 12148121769) (lf 114354578161676) (lf 12148121769) (lf 12148121769)) (lf 62128917192781) (lf 1859795) (lf 126455112319016)) (node (lf 7449485359) (lf 48933972287513) (lf 3490077) (lf 1144030865664933940))) (node (node (node (lf 1695919) (lf 8855473095452583051340) (lf 1695919) (lf 1695919)) (lf 4094124061) (lf 61029808365607) (lf 3309929)) (node (node (lf 85837127663781805736280076) (lf 855780694075883568) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1663051) (lf 13503521126143398363182) (lf 7822230220953321111580)) (node (node (lf 88859811120685952352403462) (lf 891800691847462932) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1728595) (lf 16577650871) (lf 11543314476)) (node (lf 16040583343) (lf 122610245066907) (lf 3178801) (lf 131953475846196))) (node (node (node (lf 29139004497941) (lf 1144042962440503380) (lf 29139004497941) (lf 29139004497941)) (lf 140200551833759) (lf 8781695141208057757862) (lf 3506545)) (node (node (lf 4228112407) (lf 1044953868658344024) (lf 4228112407) (lf 4228112407)) (lf 100344827939109294114947140) (lf 9372026984762097385646) (lf 8265096193911231774748)) (node (node (lf 57727649128457) (lf 7969885249331675054128) (lf 57727649128457) (lf 57727649128457)) (lf 1745106) (lf 1148553160883421374) (lf 126455380754476)) (node (lf 1080961229026295952) (lf 6241820701) (lf 3547567) (lf 131953610063926)))) (node (node (node (node (lf 319495) (lf 1026937269984591944) (lf 319495) (lf 319495)) (lf 1107989974220161190) (lf 53332690018385) (lf 3408215)) (node (node (lf 1677893641) (lf 125359358771296) (lf 1677893641) (lf 1677893641)) (lf 98530627489893313900199942) (lf 131957033566376) (lf 85772107743256)) (node (node (lf 88521223381137) (lf 1044949469739221000) (lf 88521223381137) (lf 88521223381137)) (lf 14966989007) (lf 958547) (lf 102265856147496)) (node (lf 128655344124075) (lf 9076798002144061571270) (lf 3293455) (lf 8043699249423435006004))) (node (node (node (lf 385041) (lf 116561923440716) (lf 385041) (lf 385041)) (lf 94905178115550791936065562) (lf 15772459235) (lf 3473761)) (node (node (lf 120407194837147) (lf 131957099724906) (lf 120407194837147) (lf 120407194837147)) (lf 48933166964745) (lf 7315742797) (lf 123155503644696)) (node (node (lf 1876137) (lf 130849265844236) (lf 1876137) (lf 1876137)) (lf 101553901283135817486237712) (lf 958565) (lf 6862999537914772619308)) (node (lf 4228243495) (lf 123709622509721) (lf 3211559) (lf 119858847760436))) (node (node (node (lf 2214731789) (lf 131955086458956) (lf 2214731789) (lf 2214731789)) (lf 4094074925) (lf 128108608643271) (lf 3457387)) (node (node (lf 10738704538) (lf 972874284790382640) (lf 10738704538) (lf 10738704538)) (lf 120410416455883) (lf 132507192090831) (lf 98966515908636)) (node (node (lf 100067236446375) (lf 7305631313796454940698) (lf 100067236446375) (lf 100067236446375)) (lf 14430150867) (lf 1007677) (lf 8855355984270085161004)) (node (lf 7583703085) (lf 122060489244826) (lf 3522869) (lf 963870381587365942))) (node (node (node (lf 1237015) (lf 123159664394326) (lf 1237015) (lf 1237015)) (lf 516145) (lf 1908841) (lf 3506547)) (node (node (lf 10805829783) (lf 1071978764957499486) (lf 10805829783) (lf 10805829783)) (lf 13960323274) (lf 62129856716849) (lf 8265123215508996046876)) (node (node (lf 128104984289447) (lf 936857579513495620) (lf 128104984289447) (lf 128104984289447)) (lf 52232775720983) (lf 17047617760) (lf 131952938975276)) (node (lf 3959857203) (lf 12913153249393756454942) (lf 3342663) (lf 8412670162993851039802)))) (node (node (node (node (lf 9740205152083120300038) (lf 14362001480) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 9076653868811560468630) (lf 12986944728738600452128) (lf 3359067)) (node (node (lf 119307817394327) (lf 1144042963245809760) (lf 119307817394327) (lf 119307817394327)) (lf 98531217821735768159698950) (lf 109412288176133265261609002) (lf 810731500642664472)) (node (node (lf 725166411895472272) (lf 87963077869580) (lf 725166411895472272) (lf 725166411895472272)) (lf 16040714443) (lf 1007667) (lf 112161460944936)) (node (lf 11068532865973856059404) (lf 1777753) (lf 3277079) (lf 112162266251316))) (node (node (node (lf 647199) (lf 1144034165810479180) (lf 647199) (lf 647199)) (lf 104466155454634) (lf 13134604257418583777378) (lf 3391845)) (node (node (lf 119857371906203) (lf 8254554124) (lf 119857371906203) (lf 119857371906203)) (lf 48933166948361) (lf 7584194605) (lf 131951596797976)) (node (node (lf 1876149) (lf 891800691847462924) (lf 1876149) (lf 1876149)) (lf 123709085556881) (lf 7986798679) (lf 8264952087519248678956)) (node (lf 11879702695) (lf 123159866671256) (lf 3326247) (lf 8634103146174271488052))) (node (node (node (lf 5436088337) (lf 8634058127770183745620) (lf 5436088337) (lf 5436088337)) (lf 4228341815) (lf 128108608413863) (lf 3285391)) (node (node (lf 1302559) (lf 972881981371777086) (lf 1302559) (lf 1302559)) (lf 119860593524939) (lf 140203773485287) (lf 102265050841116)) (node (node (lf 1384489) (lf 8560054950105794822176) (lf 1384489) (lf 1384489)) (lf 48933972254741) (lf 14020074998952721350716) (lf 116559775957036)) (node (lf 132503030849709) (lf 6510321755) (lf 3506491) (lf 116560447045686))) (node (node (node (lf 84023517546408279781031942) (lf 128657222615126) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 499745) (lf 62129454243881) (lf 3187075)) (node (node (lf 12819095707) (lf 84664140333064) (lf 12819095707) (lf 12819095707)) (lf 5436465227) (lf 13577312605488510795824) (lf 125354795368476)) (node (node (lf 58827831877675) (lf 1044949469739221060) (lf 58827831877675) (lf 58827831877675)) (lf 52232641372183) (lf 3383707) (lf 7822257255745224917044)) (node (lf 12550856883) (lf 123710025195727) (lf 3457357) (lf 123157785346106))))) (node (node (node (node (node (lf 286731) (lf 131953878499386) (lf 286731) (lf 286731)) (lf 4228309031) (lf 9371954918371161194702) (lf 3375445)) (node (node (lf 117659959279767) (lf 1144037465284935770) (lf 117659959279767) (lf 117659959279767)) (lf 5570617411) (lf 108807456308923179341512744) (lf 3441021)) (node (node (lf 8191210140627843104918) (lf 108856349327368) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 6375989323) (lf 132507191877809) (lf 131951865233436)) (node (node (lf 129204361732267) (lf 8560262136579375169606) (lf 129204361732267) (lf 129204361732267)) (lf 122610110881991) (lf 3326217) (lf 918833285130944564))) (node (node (node (lf 352267) (lf 15301640264) (lf 352267) (lf 352267)) (lf 434217) (lf 123709622460577) (lf 3162463)) (node (node (lf 14496825497) (lf 128658162139236) (lf 14496825497) (lf 14496825497)) (lf 126458200178887) (lf 131407411765419) (lf 963853888912949272)) (node (node (lf 2886000675) (lf 4563566604) (lf 2886000675) (lf 2886000675)) (lf 62127843434569) (lf 2023651) (lf 119858042454056)) (node (lf 3288719403) (lf 48934106505241) (lf 3391773) (lf 8634031088580233429044))) (node (node (node (lf 1695889) (lf 8634103159368411021388) (lf 1695889) (lf 1695889)) (lf 499771) (lf 61029942616135) (lf 3359079)) (node (node (lf 15944730714125) (lf 792721503602212896) (lf 15944730714125) (lf 15944730714125)) (lf 57730333745161) (lf 62129856929895) (lf 6862963500321660567580)) (node (node (lf 88859811084653856798556166) (lf 84666958954516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8855446076609906966672) (lf 17114783927) (lf 100067101294636)) (node (lf 16040452267) (lf 104576584825608357357895706) (lf 3457325) (lf 8855491096656953032756))) (node (node (node (lf 114361021759633) (lf 1144039663905570900) (lf 114361021759633) (lf 114361021759633)) (lf 140200551866543) (lf 135805189808295) (lf 3441009)) (node (node (lf 2080595991) (lf 999907976779907142) (lf 2080595991) (lf 2080595991)) (lf 44535388921925) (lf 140203773452495) (lf 8265060165114212745244)) (node (node (lf 57727112241161) (lf 7674755355251759988778) (lf 57727112241161) (lf 57727112241161)) (lf 102762974726248130400518164) (lf 140204310388959) (lf 8634103141776224976940)) (node (lf 1080961229026328744) (lf 6510321741) (lf 3375425) (lf 126456051843126)))) (node (node (node (node (lf 548899) (lf 1080976068271767624) (lf 548899) (lf 548899)) (lf 105015642841255) (lf 9371954918370892693662) (lf 3490133)) (node (node (lf 2214797335) (lf 1144042962843156570) (lf 2214797335) (lf 2214797335)) (lf 55531042086981) (lf 131957033582820) (lf 3383707)) (node (node (lf 6509830169) (lf 936857579513495560) (lf 6509830169) (lf 6509830169)) (lf 7449862223) (lf 1085498367650955440) (lf 98967321215016)) (node (lf 128654538801323) (lf 122609976631495) (lf 3162383) (lf 1053941275965325364))) (node (node (node (lf 9887797112474236461066) (lf 16107044936) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 34638576050203) (lf 7181475939) (lf 3375457)) (node (node (lf 85231410240267290920763402) (lf 128658296356966) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 40136939708425) (lf 129207784521898) (lf 116558433779736)) (node (node (lf 1417385) (lf 118753161543692) (lf 1417385) (lf 1417385)) (lf 62128917192777) (lf 1859763) (lf 128654135607336)) (node (lf 3154468903) (lf 53332287234073) (lf 3522845) (lf 117659824472116))) (node (node (node (lf 113261375897744) (lf 126457528238156) (lf 113261375897744) (lf 113261375897744)) (lf 499765) (lf 61029808136231) (lf 3359083)) (node (node (lf 85837127663780156267462668) (lf 936845487368699952) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 58829174317131) (lf 13503516619794991923246) (lf 8264952078723155656732)) (node (node (lf 100617059377319) (lf 936859778536783892) (lf 100617059377319) (lf 100617059377319)) (lf 5839167571) (lf 1007723) (lf 8265060173910305767468)) (node (lf 1450033) (lf 122610245001371) (lf 3309873) (lf 1144046258827952180))) (node (node (node (lf 46731190542357) (lf 131955623329876) (lf 46731190542357) (lf 46731190542357)) (lf 860289795624386718) (lf 9076843046387410583718) (lf 3359091)) (node (node (lf 6375596055) (lf 1044953869060997208) (lf 6375596055) (lf 6375596055)) (lf 100344827939109294114947084) (lf 1974385) (lf 8412670146501176623132)) (node (node (lf 7046766601) (lf 7969930285327948841008) (lf 7046766601) (lf 7046766601)) (lf 1769685) (lf 2089201) (lf 8855491092258906521644)) (node (lf 1080961228892078224) (lf 6241755165) (lf 3162439) (lf 17047142454)))) (node (node (node (node (lf 581639) (lf 14227767368) (lf 581639) (lf 581639)) (lf 1107989974220161174) (lf 53332689952801) (lf 3424599)) (node (node (lf 2214797321) (lf 1144039664710877280) (lf 2214797321) (lf 2214797321)) (lf 98531217785703672605851654) (lf 1925227) (lf 756688305114120216)) (node (node (lf 123705863938201) (lf 1044953867785797640) (lf 123705863938201) (lf 123705863938201)) (lf 16040730831) (lf 974947) (lf 963862685005971496)) (node (lf 1417261) (lf 9076798002144061571222) (lf 3326223) (lf 8265060178308352278580))) (node (node (node (lf 647185) (lf 117661435084876) (lf 647185) (lf 647185)) (lf 105015911276715) (lf 15772475619) (lf 3490145)) (node (node (lf 120409073885339) (lf 17047568490) (lf 120409073885339) (lf 120409073885339)) (lf 57729259986953) (lf 7315742765) (lf 125354526933016)) (node (node (lf 1482925) (lf 84666958954508) (lf 1482925) (lf 1482925)) (lf 101553901350691461298454544) (lf 958549) (lf 810742495758942252)) (node (lf 7449468967) (lf 123709622493337) (lf 3227943) (lf 8412724202890844700724))) (node (node (node (lf 2214731785) (lf 17047322700) (lf 2214731785) (lf 2214731785)) (lf 4094074909) (lf 128108608643239) (lf 3162479)) (node (node (lf 10738704538) (lf 999895882152001584) (lf 10738704538) (lf 10738704538)) (lf 129206509478091) (lf 132507192090799) (lf 100066027552796)) (node (node (lf 126455515512999) (lf 8560009910810986151962) (lf 126455515512999) (lf 126455515512999)) (lf 14698586323) (lf 893021) (lf 112161729380396)) (node (lf 7583703081) (lf 122060489179290) (lf 3359035) (lf 12214403126))) (node (node (node (lf 84022336846697872777953286) (lf 125358687682646) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 516129) (lf 62129454243941) (lf 3539315)) (node (node (lf 12819112095) (lf 1342275592) (lf 12819112095) (lf 12819112095)) (lf 1679562) (lf 62129454063665) (lf 119857237147676)) (node (node (lf 15637815465) (lf 972886377069330500) (lf 15637815465) (lf 15637815465)) (lf 48934106488855) (lf 3187075) (lf 17047060524)) (node (lf 3959873587) (lf 12913153249393488019486) (lf 3408201) (lf 116560715481146)))) (node (node (node (node (lf 9740205152083657170950) (lf 1008926169741606984) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 450613) (lf 12986944727638820388896) (lf 3391835)) (node (node (lf 10738671766) (lf 131956428636256) (lf 10738671766) (lf 10738671766)) (lf 127008023109831) (lf 109412288176133265261412394) (lf 8412526029114077249560)) (node (node (lf 1008894837821505688) (lf 91262015406092) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 14966972615) (lf 811091) (lf 8265096200508301541416)) (node (lf 11068532865974057410572) (lf 53332287348821) (lf 3293463) (lf 1144026467618357300))) (node (node (node (lf 647215) (lf 8412724216084984234060) (lf 647215) (lf 647215)) (lf 104466155454618) (lf 13134604257418382426180) (lf 3424613)) (node (node (lf 119859250970779) (lf 87969184874508) (lf 119859250970779) (lf 119859250970779)) (lf 57729259970569) (lf 7315693645) (lf 17046896664)) (node (node (lf 125356406571176) (lf 936836688792256524) (lf 125356406571176) (lf 125356406571176)) (lf 132505178579089) (lf 7986798647) (lf 8633886968994110799916)) (node (lf 12819243183) (lf 1794139) (lf 3195179) (lf 8855464075059188760628))) (node (node (node (lf 5436219409) (lf 119860995244116) (lf 5436219409) (lf 5436219409)) (lf 11732412989545260630046) (lf 131407143526567) (lf 3309935)) (node (node (lf 2214846491) (lf 114357464334404) (lf 2214846491) (lf 2214846491)) (lf 128656686547147) (lf 131407411994831) (lf 1008892084880998428)) (node (node (lf 3288670247) (lf 1044923081460056096) (lf 3288670247) (lf 3288670247)) (lf 51132995510293) (lf 17114783983) (lf 117659287601196)) (node (lf 132503030849705) (lf 6241869909) (lf 3522875) (lf 117659958689846))) (node (node (node (lf 100615985504407) (lf 131955757547606) (lf 100615985504407) (lf 100615985504407)) (lf 401441) (lf 62129454227529) (lf 3219847)) (node (node (lf 14966579355) (lf 87963077869576) (lf 14966579355) (lf 14966579355)) (lf 5436465223) (lf 13577312604388730732592) (lf 1144039660147474460)) (node (node (lf 90067113590792198824411146) (lf 1044953867785797700) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 103367511432038939215151174) (lf 3178761) (lf 8633913994989921583156)) (node (lf 1482805) (lf 140202833862871) (lf 3490125) (lf 125356808634426))))) (node (node (node (node (node (lf 548875) (lf 17047175226) (lf 548875) (lf 548875)) (lf 4228309015) (lf 8265145767599913156766) (lf 3391829)) (node (node (lf 1253401) (lf 125358956118106) (lf 1253401) (lf 1253401)) (lf 46734412161093) (lf 13282160193960348811304) (lf 3473789)) (node (node (lf 1318945) (lf 114354578554888) (lf 1318945) (lf 1318945)) (lf 7449731147) (lf 16175145169) (lf 17046929436)) (node (node (lf 129205167038635) (lf 8781623065464292442182) (lf 129205167038635) (lf 129205167038635)) (lf 122610110881943) (lf 3178765) (lf 954862082686779444))) (node (node (node (lf 614411) (lf 15435874376) (lf 614411) (lf 614411)) (lf 434201) (lf 15101206689) (lf 3211615)) (node (node (lf 1269787) (lf 131956697071716) (lf 1269787) (lf 1269787)) (lf 44535120453701) (lf 130857656139978) (lf 10201137176)) (node (node (lf 3422871587) (lf 108856348934156) (lf 3422871587) (lf 3422871587)) (lf 53331750395977) (lf 2023635) (lf 123156577386536)) (node (lf 3288719399) (lf 53332287332425) (lf 3440925) (lf 8855392017465150701620))) (node (node (node (lf 1433759) (lf 8855464088253328293964) (lf 1433759) (lf 1433759)) (lf 4094124085) (lf 61029942616103) (lf 3424615)) (node (node (lf 18143888187405) (lf 1044923082735419424) (lf 18143888187405) (lf 18143888187405)) (lf 99135754527527676485877828) (lf 110620845065368920025317422) (lf 8855211860285916020764)) (node (node (lf 88859811120682653817520134) (lf 891797393312530452) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1080987069898670224) (lf 16577781975) (lf 102266124582956)) (node (lf 12819226791) (lf 104576584816600607743361050) (lf 3506477) (lf 128654940913716))) (node (node (node (lf 1543675923) (lf 126458065109076) (lf 1543675923) (lf 1543675923)) (lf 140200551866527) (lf 9076870068535266394310) (lf 3457393)) (node (node (lf 4228112411) (lf 972891876976427088) (lf 4228112411) (lf 4228112411)) (lf 42336231399437) (lf 140203773452463) (lf 112160655638556)) (node (node (lf 3288670217) (lf 8560262121186212380714) (lf 3288670217) (lf 3288670217)) (lf 14497259730) (lf 140204310257855) (lf 8855464070661142249516)) (node (lf 8855234388183685070992) (lf 6510321693) (lf 3408193) (lf 128655075131446)))) (node (node (node (node (lf 73735) (lf 13690830920) (lf 73735) (lf 73735)) (lf 105015642742935) (lf 9371950412022486253726) (lf 3539285)) (node (node (lf 1677910025) (lf 131956025983066) (lf 1677910025) (lf 1677910025)) (lf 1630279) (lf 1080992019110461608) (lf 139649251344395)) (node (node (lf 87046200935750735069642768) (lf 972886377069330440) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 14027448523) (lf 974965) (lf 100066832859176)) (node (lf 1053944579064430763) (lf 118211661586583) (lf 3244303) (lf 12080185396))) (node (node (node (lf 9887797121270329483274) (lf 2080840) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 94905178124558541550665770) (lf 7181492323) (lf 3408225)) (node (node (lf 85232590957989897410068490) (lf 131956831289446) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 57729796874311) (lf 7584194667) (lf 117657945423896)) (node (node (lf 15369347241) (lf 122052099080204) (lf 15369347241) (lf 15369347241)) (lf 62127843385361) (lf 1728691) (lf 131952670539816)) (node (lf 4228243499) (lf 103971162662587912732344344) (lf 3277089) (lf 8265123228703135580212))) (node (node (node (lf 1187857) (lf 128656551526476) (lf 1187857) (lf 1187857)) (lf 499757) (lf 108203214782563847118798918) (lf 3391851)) (node (node (lf 85837127663781805736230924) (lf 936845487771353136) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 58829979623499) (lf 132507192090855) (lf 8412526031313100505116)) (node (node (lf 127005875314855) (lf 1044953867785797652) (lf 127005875314855) (lf 127005875314855)) (lf 6107603027) (lf 1007707) (lf 8412634126500250615852)) (node (lf 3288703017) (lf 120410684874907) (lf 3375413) (lf 17047126068))) (node (node (node (lf 46732801155093) (lf 17047388244) (lf 46732801155093) (lf 46732801155093)) (lf 1144019321196232862) (lf 9076870068535266164902) (lf 3424627)) (node (node (lf 6375858207) (lf 1071975466825269336) (lf 6375858207) (lf 6375858207)) (lf 100344827939109294114897932) (lf 62129856913489) (lf 116558702215196)) (node (node (lf 11879653543) (lf 8560226095687728234544) (lf 11879653543) (lf 11879653543)) (lf 1761367) (lf 2089185) (lf 128654404042796)) (node (lf 1466419) (lf 1826911) (lf 3227975) (lf 12482838586)))) (node (node (node (node (lf 9740061028098951421958) (lf 1008923970718318664) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 1107986125593821334) (lf 12986944728738600517712) (lf 3490135)) (node (node (lf 48930482233353) (lf 126458870415456) (lf 48930482233353) (lf 48930482233353)) (lf 98531217821732469624815622) (lf 61030076604459) (lf 92369177608216)) (node (node (lf 123705863938193) (lf 82464848642060) (lf 123705863938193) (lf 123705863938193)) (lf 13893198023) (lf 1007715) (lf 1080956277062434856)) (node (lf 33538393350187) (lf 9076770979996205891734) (lf 3162391) (lf 8633995059783214399540))) (node (node (node (lf 253963) (lf 8265123241897275113548) (lf 253963) (lf 253963)) (lf 105015911211163) (lf 1876069) (lf 3514795)) (node (node (lf 120409073901723) (lf 17047617648) (lf 120409073901723) (lf 120409073901723)) (lf 57729796874309) (lf 7584194661) (lf 126454038577176)) (node (node (lf 15369412781) (lf 891797393312530444) (lf 15369412781) (lf 15369412781)) (lf 123709085573325) (lf 958517) (lf 7527082324569524437036)) (node (lf 7449600047) (lf 123159866687700) (lf 3260711) (lf 8634085131775761973300))) (node (node (node (lf 3288473609) (lf 117661971955796) (lf 3288473609) (lf 3288473609)) (lf 4094009373) (lf 131407277777095) (lf 3244399)) (node (node (lf 1286298) (lf 1044931878425788464) (lf 1286298) (lf 1286298)) (lf 129207314784459) (lf 140203907735783) (lf 837755297430192156)) (node (node (lf 126456052383911) (lf 7674638252865355120666) (lf 126456052383911) (lf 126456052383911)) (lf 14698602707) (lf 892989) (lf 1144026467081486380)) (node (lf 91882494582086001678942224) (lf 120410617757850) (lf 3391803) (lf 112162400469046))) (node (node (node (lf 84023517438318590189256710) (lf 1144039664039788630) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4228259873) (lf 57731273498697) (lf 3252619)) (node (node (lf 14966595743) (lf 84664140267528) (lf 14966595743) (lf 14966595743)) (lf 1704141) (lf 13577312605488510992464) (lf 123155772080156)) (node (node (lf 127555161366694) (lf 1044943972181000260) (lf 127555161366694) (lf 127555161366694)) (lf 52232641470535) (lf 3318163) (lf 100067638165556)) (node (lf 12282405043) (lf 12913148743045081579550) (lf 3490121) (lf 117660227125306)))) (node (node (node (node (lf 79791760605869320014209030) (lf 14630469704) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 3691421721) (lf 123710025179345) (lf 3440987)) (node (node (lf 118757994471574) (lf 17047486560) (lf 118757994471574) (lf 118757994471574)) (lf 14362984647) (lf 109412288167125515646877738) (lf 98966247473176)) (node (node (lf 1008894837821505680) (lf 93461307097100) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 16040714439) (lf 811059) (lf 8412670153098246389800)) (node (lf 11879686315) (lf 48934106603593) (lf 3326231) (lf 8043735278220454035508))) (node (node (node (lf 81605370723245044590002182) (lf 8634085144969901506636) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 104466155389082) (lf 13134604257418583777348) (lf 3457381)) (node (node (lf 1286173) (lf 96764875374604) (lf 1286173) (lf 1286173)) (lf 57730333810761) (lf 7315693613) (lf 8633832917002489233436)) (node (node (lf 1368103) (lf 792724797103849484) (lf 1368103) (lf 1368103)) (lf 132506252353681) (lf 7986667575) (lf 8855247897879028072492)) (node (lf 16040468655) (lf 52232909840411) (lf 3309867) (lf 125356405981236))) (node (node (node (lf 11879587985) (lf 123159530176596) (lf 11879587985) (lf 11879587985)) (lf 105015911309487) (lf 127008828350631) (lf 3342703)) (node (node (lf 2214846487) (lf 118755510911044) (lf 2214846487) (lf 2214846487)) (lf 128657491853515) (lf 131407411994799) (lf 1053928081825792028)) (node (node (lf 26940786663433) (lf 7969885243834116915238) (lf 26940786663433) (lf 26940786663433)) (lf 102762974726248130400632900) (lf 17114718431) (lf 119858310889516)) (node (lf 97318390276241) (lf 6241869901) (lf 3244351) (lf 119858981978166))) (node (node (node (lf 118209782161559) (lf 17047404630) (lf 118209782161559) (lf 118209782161559)) (lf 1441185969645944864) (lf 62129454227497) (lf 3375485)) (node (node (lf 12819095703) (lf 118753161543688) (lf 12819095703) (lf 12819095703)) (lf 6376005711) (lf 16175194345) (lf 126454307012636)) (node (node (lf 90068884478223274941366282) (lf 7969930297422576746566) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 103366625961301253300994070) (lf 3227913) (lf 8855274923874838855732)) (node (lf 11363716799950764785684) (lf 122610245099727) (lf 3178833) (lf 126456320278586))))) (node (node (node (node (node (lf 286739) (lf 954875276826345544) (lf 286739) (lf 286739)) (lf 3691307031) (lf 9371954918371161194654) (lf 3424597)) (node (node (lf 1677910037) (lf 126458467762266) (lf 1677910037) (lf 1677910037)) (lf 55530505183301) (lf 128108608659625) (lf 3506557)) (node (node (lf 2214830105) (lf 118753161936904) (lf 2214830105) (lf 2214830105)) (lf 6375989319) (lf 16175145137) (lf 6641602578033813061672)) (node (node (lf 129205167055019) (lf 8560262142076933308496) (lf 129205167055019) (lf 129205167055019)) (lf 135804250415303) (lf 3195149) (lf 963869282075738164))) (node (node (node (lf 42334217805837) (lf 15704342600) (lf 42334217805837) (lf 42334217805837)) (lf 335897) (lf 1859683) (lf 3277151)) (node (node (lf 50031738724379) (lf 1144046262049177700) (lf 50031738724379) (lf 50031738724379)) (lf 48933166964805) (lf 130857656139946) (lf 112160387203096)) (node (node (lf 6644097059) (lf 111055640625164) (lf 6644097059) (lf 6644097059)) (lf 62127843418185) (lf 2023603) (lf 125355600674856)) (node (lf 4228259887) (lf 53332287332377) (lf 3473693) (lf 116560312827956))) (node (node (node (lf 1695903) (lf 125358016593996) (lf 1695903) (lf 1695903)) (lf 4094124077) (lf 57731273252903) (lf 3457383)) (node (node (lf 85837127663781805736280084) (lf 999890384593862694) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 99135754527527676485861384) (lf 13503521126143666798638) (lf 94568469331996)) (node (node (lf 88859811120685952419553286) (lf 87965493886996) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 1080987069898653840) (lf 16577781943) (lf 1026915279751938092)) (node (lf 16040452263) (lf 122610245066955) (lf 3522861) (lf 1144042960293019700))) (node (node (node (lf 1812127763) (lf 128657088397396) (lf 1812127763) (lf 1812127763)) (lf 140200551833775) (lf 9076870068535266394278) (lf 3482023)) (node (node (lf 6375596059) (lf 1044949471014486096) (lf 6375596059) (lf 6375596059)) (lf 44535388872717) (lf 8855513644349823500462) (lf 8043735265026314502172)) (node (node (lf 7046832169) (lf 1044931877553078320) (lf 7046832169) (lf 7046832169)) (lf 14497259730) (lf 140203773386943) (lf 125355869110316)) (node (lf 1080961229026328720) (lf 6241820749) (lf 3522881) (lf 1144042960427237430)))) (node (node (node (node (lf 188423) (lf 1008922871206674504) (lf 188423) (lf 188423)) (lf 855784546461073558) (lf 1843297) (lf 3359063)) (node (node (lf 48929945346057) (lf 17047437402) (lf 48929945346057) (lf 48929945346057)) (lf 56630687899719) (lf 131957033582760) (lf 8412417942723020161048)) (node (node (lf 88521357631641) (lf 1044943972181000200) (lf 88521357631641) (lf 88521357631641)) (lf 14027448519) (lf 958563) (lf 8633913988392851816488)) (node (lf 128655344107691) (lf 122609976533143) (lf 3260687) (lf 7822338320538517733428))) (node (node (node (lf 253969) (lf 8265096220299510841420) (lf 253969) (lf 253969)) (lf 94905178124558541550665754) (lf 15504023779) (lf 3440993)) (node (node (lf 102815008792731) (lf 17047535718) (lf 102815008792731) (lf 102815008792731)) (lf 44535120453641) (lf 7315742821) (lf 119856968712216)) (node (node (lf 1482921) (lf 127550328307724) (lf 1482921) (lf 1482921)) (lf 101553310987325458780586000) (lf 135255098540210) (lf 17047027752)) (node (lf 7449468971) (lf 119311441764505) (lf 3162407) (lf 8634058110177997701172))) (node (node (node (lf 1140957193) (lf 1144042961903632460) (lf 1140957193) (lf 1140957193)) (lf 499741) (lf 108203214782563847118798886) (lf 3441003)) (node (node (lf 10738704538) (lf 972874284387729456) (lf 10738704538) (lf 10738704538)) (lf 99740291233317385855918090) (lf 140203907735787) (lf 8633886960198017777692)) (node (node (lf 127005875364007) (lf 720660607338283034) (lf 127005875364007) (lf 127005875364007)) (lf 6107619411) (lf 1007675) (lf 8633995055385167888428)) (node (lf 62125695672361) (lf 122060489244874) (lf 3424565) (lf 102266795671606))) (node (node (node (lf 46732801187861) (lf 119861129461846) (lf 46732801187861) (lf 46732801187861)) (lf 1144019320927797406) (lf 9076870067985174806694) (lf 3473779)) (node (node (lf 10805829787) (lf 1044957167595880542) (lf 10805829787) (lf 10805829787)) (lf 13960323274) (lf 62129856913457) (lf 8265105201110486532124)) (node (node (lf 15637749927) (lf 8560262124484747264048) (lf 15637749927) (lf 15637749927)) (lf 52232775721031) (lf 1974497) (lf 1144042959756148780)) (node (lf 3691421747) (lf 53332690034775) (lf 3293511) (lf 112162668904506)))) (node (node (node (node (lf 9740205143287027277830) (lf 1053959967663112264) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 1107989974220062870) (lf 12986944728738600517664) (lf 3277145)) (node (node (lf 5972893705) (lf 128657893703776) (lf 5972893705) (lf 5972893705)) (lf 98531217821735768226848774) (lf 109412288176133265261609034) (lf 94568200896536)) (node (node (lf 123705863905425) (lf 84664140333068) (lf 123705863905425) (lf 123705863905425)) (lf 14966972619) (lf 1007699) (lf 11274879016)) (node (lf 11068532865974057410602) (lf 9076798001593970114710) (lf 3227927) (lf 8855355988668131672116))) (node (node (node (lf 385055) (lf 119860458373196) (lf 385055) (lf 385055)) (lf 102816351084699) (lf 107598678076773038304280644) (lf 3375461)) (node (node (lf 102265185861787) (lf 7851900940) (lf 102265185861787) (lf 102265185861787)) (lf 44535120437257) (lf 7584194637) (lf 128653061865496)) (node (node (lf 1876141) (lf 87965493886988) (lf 1876141) (lf 1876141)) (lf 132506252353741) (lf 2023543) (lf 8043591158634331406380)) (node (lf 11879702699) (lf 123159866687640) (lf 3309863) (lf 123157382692916))) (node (node (node (lf 5435957257) (lf 8265123246295321624660) (lf 5435957257) (lf 5435957257)) (lf 1564735) (lf 131407277777063) (lf 3260783)) (node (node (lf 1310877) (lf 1044931878828441648) (lf 1310877) (lf 1310877)) (lf 129207314800843) (lf 132507192058031) (lf 7822257242551085383708)) (node (node (lf 126456052433063) (lf 7674701303260138422298) (lf 126456052433063) (lf 126456052433063)) (lf 46734814781461) (lf 761917) (lf 8634031084182186917932)) (node (lf 97318524526761) (lf 999919527894007962) (lf 3473723) (lf 8265096208204882935862))) (node (node (node (lf 84023517546408279848181766) (lf 126458199326806) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 499761) (lf 62129454243913) (lf 3449251)) (node (node (lf 10671579287) (lf 87963077804040) (lf 10671579287) (lf 10671579287)) (lf 1695823) (lf 13577312605488510992432) (lf 8634103132980131954716)) (node (node (lf 1400875) (lf 972891874627551300) (lf 1400875) (lf 1400875)) (lf 65427317907527) (lf 3482023) (lf 837768491569725492)) (node (lf 12550840499) (lf 123710025195735) (lf 3195211) (lf 119859250413626)))) (node (node (node (node (lf 106507) (lf 1053965465221333064) (lf 106507) (lf 106507)) (lf 450601) (lf 123710025179297) (lf 3473755)) (node (node (lf 118757994471574) (lf 126459138850916) (lf 118757994471574) (lf 118757994471574)) (lf 15436726471) (lf 131407411962059) (lf 100065759117336)) (node (node (lf 1008894837821472912) (lf 96760244633612) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 16040845519) (lf 679987) (lf 116559507521576)) (node (lf 11812577450) (lf 53332287348809) (lf 3162395) (lf 8265096207105371308084))) (node (node (node (lf 1302673) (lf 123158993305676) (lf 1302673) (lf 1302673)) (lf 102816283967642) (lf 15571132642) (lf 3506533)) (node (node (lf 18143888236565) (lf 96765278027788) (lf 18143888236565) (lf 18143888236565)) (lf 48933703852041) (lf 7315497005) (lf 92369446043676)) (node (node (lf 56628540153895) (lf 1044943972181000204) (lf 56628540153895) (lf 56628540153895)) (lf 1080987069898670284) (lf 17114783975) (lf 98967589650476)) (node (lf 11745452199) (lf 104576584825608357357961290) (lf 3375405) (lf 1144039661758087220))) (node (node (node (lf 14027071633) (lf 1144037464882282580) (lf 14027071633) (lf 14027071633)) (lf 105015911309471) (lf 135805726941351) (lf 3375473)) (node (node (lf 4228128799) (lf 127551604064324) (lf 4228128799) (lf 4228128799)) (lf 128657491869899) (lf 140203773485263) (lf 10469572636)) (node (node (lf 57727649128487) (lf 8560262118987189125158) (lf 57727649128487) (lf 57727649128487)) (lf 102762974726248130400632852) (lf 17114718399) (lf 8634085127377715462188)) (node (lf 132503030833297) (lf 6241869853) (lf 3277119) (lf 123157516910646))) (node (node (node (lf 100066162573463) (lf 8634085152666482901082) (lf 100066162573463) (lf 100066162573463)) (lf 4765294659) (lf 57731139051561) (lf 3391869)) (node (node (lf 14966579351) (lf 972859988789870600) (lf 14966579351) (lf 14966579351)) (lf 7449747535) (lf 132507192074417) (lf 8855491083462813499420)) (node (node (lf 90068884532267569981440010) (lf 8560226107782356140102) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 103367511432038939215151126) (lf 3260681) (lf 102266661453876)) (node (lf 1482930) (lf 140202699612375) (lf 3244369) (lf 128655343566906))))))
set_option maxRecDepth 524288 in
private def p21341 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x292a52ac2071401294e0f8822c94a30e0c14e4a4f8af60062526c2bf0039292e0e484e8947f08041354a378afa0062519c31d053d28be13f8292945b179c2ac4a27863a012a512c567039209ba507c9c10875282e30a8670940700544fd8a0093fb07242af826e93e71a143198414933317ec342421781122802107c20f0a4e085a4c7ca0f0525263618589fc8d8b00444f9468b8022280a2b9c0130ae516ce00885b282f7008c0bd468985fa2892343c30b07e91a060d88a368cff0c0c505467981ba28ba33bc0dd144d00b617d8a32803f007c0164019801a006200ac00d0029006e006801a802f003400b401d801a007224dc54b093512762a5849c8933152c24c44978a96125a1e1c54d07850efe2a683be887714c421d40ab804202aa0a0c011028105f6011817c815b0084056429580260a52149c013052500a600f80288523004c148429980260a6214bc013052d05160088144829300440a441438022050a0a3c011028d01e6007807880eb003c03a4077801e01da039c00f00e50b3e01282ce8057007c015466d8652263a0fec53503f90d8e299836286c314cc1b0435f8a660d7a0bfc02302fd08b62a7822c878b15341e243c18a9a0f02335c54d133108c62a78230845f153c117435d8a660d72333c24f0d891976126898c887b14c421e44378a6210da21cc5310871196e33b866c8c8b19dc32246138cee184a31dc6770c75194e340867e8b831a042e045a38d02168a31ac679145917a633c86528bcf17a42f345db8bd2176a2e8c5e90ba1171e2f485c68b5717a42d546338c6a18ca310c6350c41185631a86148c1718d430545fb8c6a17ea2fac6350be916a631a85a88ca3199c32846478cce191a2fcc6670bf118f6333863c8cb31a2c335464b8d16192a321c68b0c8517862f0865c8c03178430046298c52196a324c6290c91189e32c86268c2f196430b45ad8cb216b22acc6890ab11a1634385588cff19fc2ac467d8cfa1562341c6850ab119ce34185588a4319cc29046718ce21482337c66f0a4119ae33585209457004451f4a0180ce003c5004a1b8a9a286a4dbc05f136d27c62b5840a8b87199c2e1442388460d1233ac15d00aa28aa2eec2070b6d16ce0d880e5045627c412d85b30cea17722cfc6790b3d163e0f88245134900f62c7803c94930184523c30f009529160308a438622012a520c5eb0af5280e501803c947f06ac4f8467b80c228f22fbc67b0bed28f60db804a83bf077c0254597807a165c03a458b807a162c33c857b002d28ee0dc804a946f03940108a36947308242db4a3780ce08245094a35881e0fca518c2f9001a0a045184a33801a28c615782928b27164c01e4a2f801a022403a4a11801a2842516c58b007927ce4f98142945702342db4a298a1207a2513c08900a605740d285b6944b104c19949fd807e011426484eb03d116de0068a250c5216dc0a0800713f9289600685810029280e50181468bbf19642ef4a238a120792510c19303c116f631485bc943f03fc1c280808be317842f84a1d89fe07a22c4c57d0b1105ee115817a94370f641a783ef0781175634085d4943306e40a8461b8d02186a2c8c5910079181634086048ba7052c10845798af2174a50bc3130095285633a85b28afb19d42be4a13801e00f42cb8078941b1a2c2e945878cf6161a2e4c5c903a926962908559134a19aa4fbc52113ee18da2ddc67b0b75280e50185b28b5f004450645738ae616ba2c6c58d0079284601e858b0ae715cc2bd80188bdb19d42f64a0f8b6e18a42f74a0d8246050a505c28106f20a62504c00f00aa0594503c08d13dd2816186804a8b97172c01e45978b2e280e33a858c8b97163c4e380728aeb15d42e545958cf216524f7c015007a27bc2bd49f993f216ba500c0e300e527fe33c85ae8bd719e42f545998b3219642da49fd80e600544fdc59513f319e42bd49f78d1619aa4fac5750b6d1936340864c93e716dc01e85750b2127c609181408b9300f42e489ef8cf2162a4f6c1c502a1199627b85778aee19924f5c32105dd27a603e821493cf14e4147837a93c707d40ff45e38ab210644f1867e8af315e42f149e58c0a278e340862c93c30d441d7836693bf07dc0ff49dd873e0a3c4c2466d8cda14822d2c5a50c0f19dc30349db8c061866345861893b30dec301860f8d16183a4ebc18b0479173e33b85ce93ab070c0c549d3838206224e8c1bf03150d1e16a82ee867f0cfc0218346939f14cc1ce834b06b9273611d823f0382062a4e5c31505bd272614f85450539271e32c8598938b12d44e1c531087a27062ac863b0cee1a0a4dfc315053d26f618a829c93770c7c02549b98a4614a41c94623913a150443841218cf2188a08dc121007e046a4dbc421136b0c441a249b3808a04724d8c05d03cd26be18a82d8823303d408c4407861e0a7a201c407008e100a4d6c30f053926ae1ee854d059a12c44d4c3bf134f156430c89a58d1619f20c6c1c3031918e634086389347065c2ac85c30cce1a124d0c52d0a4a053410a499f8a5a149407b80f9042526762a683dd059a0f124cdc461132526661ec83c08d8b093436249978972074427d49958a9e07cc12c82430459264e0df815693230f642a683ef069e0efa4c4c39f064a26224c7c4b707c60ba24c6c1d10972065a4c5c327065620fa4c4c28f0589) (ReplayFast.packedGroup 6 0xfa40664a7181fe29c2599c057166517760b085dc95cf00445734ae585fa2b9233ac1a50ce92cee1908b64920b0acc4824973967625ca585c3db161502b607380ac95d70c24575441f81ea107a511c061144529d60748a7482f706b40bd468980b21a22343c0ed0d0d19fe009867e96a303ec5a94ad7895e2b5a56dc47315b52b460e38ad0944b04045124abf87c22afa00fc04f003d114e2298b50971712844ea4b89837e06225c3c489053d2e1622585729707146c1e24b8187a214b411f4b7f8386012a528c31b14a12df6194841496f702cc5ab4b7983f208425bbc58b000a29f25bac4b5086d0f261e4814496e702242364b7193f6005a5b7c1f704752db60b68a1889cf0c640e184a309cd15ce1e4857296d70c7c080856708111bae09186ea91ff15041aa83ff072123f61ff8abc8daf090c36b409184a6095439f4087812223fc04388fc96d314e44574b5d88f62d725b3c47b08ee227a5b2c2af12e12d8e38b847910492d8611f819d13992d7e4118b5d89021c9a5adc47308f620925acc4b5087a2c6427b45998b3201da5abc35307a12d5622a8a3296a70c5c1e5840894c30174530811e96a305c40dc8152969f12ec21b4b4d849607bc4d24b2d88962cb25a5c3db069a0d725a4c6050c5a106a567cacf083525d61008ac480eb0de403a497192e20adc15d897e92e325c41608974968f152410c4b45887e14a41b44905855a24125a1c2090ced2d060bc8994967f01540ae81a513dd2cf62bd801492e72cf44b982c312e92cf615c82bb13052cee15582b3056225ea597c1230d8916be0d585ae961302cc597412787b62c22092c127024a1962482c2a91209254621584af087124e62948523072924d6214843688db06c451c446988da148c23449019202254406189389203031405f893491f7165403948f986a20da247bc2d50949165e071859691eb23d447d88f3018223e247ac8f511ee030c48048f5818a02fc47a4b39897a10f21e4c00b0791259e23f828903a6259a59bc4b5162529fe1a5835c928309fc53f409181260244046894080f305242cc8078966b02cc0684a0b8a72282c4f3460f8696279c20a860f0c552cce2bf82af002d2cc60d286c48bbb02342ee45738ae6050a597c1f904750a9e13f82a705212cb60d98142946f28dc2ff4b2b88b22bb2594c4db08661192056c3bd0159096e07681b504b5164600780eb0b2126be1e589ae8dd706ac0a446cd85a20ff2354c227044a1c2a34dc6830ca2125a30fc6510c3d1a3e34d86a90d1e01b437546a980d201bc354469b8d361b3403587a0964f12fc1744b258a9214ba591c42b086d2c8603e8549072f0d541e789bf072d2c7e0798acc963b12d41f083a508f60a2455743578a360d5c21d4b1b85aa0bca336c2d305e116961f189990cd9033606685a506c12c6631d866294df29bc00c4b17864e13d258ac32913e52c4e56784168ce319c4588c60b06b92c3e2158438961b0b341df4b0b874e2c261a6835e960f0d4c1ea4b058d0615dc27a46658cca1a0a581c6830c7a10da580c65109312a5e54b849895e3153c1238af095ff1a0c2bb84f895fb12dc3424a99953219ca55acab506b92bee31c86530a2a10e257cc1bf02a52bde4fd807295eb06e40b6815295e70c6c14f4af1896605e433e8a0d04592bbe01181a30b212bb60b78152883f107c205434380c20d0a575c44b052d165e033859695d32af416f4ae7836203b42c6408f811e01da572c41107e52b8e07c8235016d2b8602e80f500952b7e18e82a295bb06dc0ce818895b712d45604ad986aa2a6a56bc42b087529f653e829095ab24ac047891495a7017c4944ad188c2055a055c0e300ce02aa567c6330d092b360e0804a9597129c4e5406580ca019c48b4597801e165a564c30908860a4a563c0f7010529a61c18a68958b03e411a81c104d5169e11a89d28197169c06541eb82ee08e20f1c1eb0082078a561c7c90e1611f43de46d7849e1b5a560c42908712afe1a5839b06bd2af61aa83d08b47168c3164abb8c76193a55cc1d1065611ec55bc6830aee13ea55ac60b0d092ace1ec841695630d4c1b34aaf8c0a18e421b851b06b92ab605980d495570d4c1b4449b8cfa192c24d4aa98d06194424e4aa785aa0f52552c54900fa084a551c43109492a8616a83ce953f16a43424a9d8c5a105254dc0b307a12a66303835e952f192c33e4a9581ae0bd408283210835077e1a983ce83b307640ef4a8587b62a12549c2d505a2139a548c185094d2a3e33e81f1141a08c2546c18504712a2e0fb8238951307c411845658aca08ea064c10901910cf6188833d00952a1e215849c950b0d341e245a78bf2169a53bc5410ad119be00885ef0bda27d42c680030285191e323866e87930a4c1c5ca410031045618d80ef071629dc1e4811508092a0e07a805f14852a0621984a494ff0aac1498a7d9482005a1fec3fd14f70d541e74a7981ee02da53bc3c90171288e0b98a2294eb08140394a7381d208240394a7180fe020c1c280a2857b0af42424a6f93f2050a536c35106c929ae32d861d077d28a60308a2894d30c6c1514a6781fa012a532c5830c020cca531c431087d29862b781e894bf0eec05649bb820226ea268c4d1009529762bb866e94b7110414f4a4b863e292a52cc201028d26ee0e489ba94af13c42634a4b8ace)) (q (ReplayFast.packedGroup 6 0xf8c37446e387ca0fac41746c987ce0f841f486e28d332d943d340879076219c556883b0dda152c0438aad10761a6436487a70a6a20c42588559174e15bc42e4ba78bce07e45b2483b8ad620ea5cec21b0fbd2e462b786f4907715bc5c8883b025a2d4e5a987b6972322cc556840f10762e440968aa90da12e4634c80870a9614cc12787cd00de214c25885590ba2179c0f681fc8bcf179c084824f173a08e241dc087155a2e4444b85330a9620ec44886f5107e093c5d2483b896212bc41d4b91916614cc34c8087155a152c5d38b910da21be4372824b17492e465d3854b0a66093c0848b910ab201bc2f385ab1746029411e8b9d833e095c5ce4ba7896212bc4234b918a9614cc3de8b910f322e96341828b174318f456b4b9d839609f25ccc3a510492e5610d87d48d3304dc34c47a184461c6234cc56b0f420b240bb8698971b0c9456747a1859205dc55687a097070c5416d47a18f7a1e845d287c4970315ac4364b6584361f625a9c2230e492d2610d86d29587086c3ee4abb8e16087c3ba4aa984461afa54ec54b085612bc0ecc9c10871021e04382d1170202d40ec469b8a9610ac257869a83b307640cf4a9595561fc2547c24b0f412a2623d88268eef092c1218776950f0e641b24a2d8a621ef24edc61b1539259e111872c92b715b43e648a784461cba44cc2250d75224e08980d690eb089435b435786c60d5c1ae4087810e1fc2434c4af150d218e087804a902f15ac3e64801814a03523f8c2f5061a0b7a30fc2610c3d1e2e33985cf03f9187e2a185688a230d84287c60b0c7d12763c5850f0a22127430f83c48f1719f43c5861917051f9e29f846e8f8711c421f47bb84261ed607b80b88f67173c28e81fc8ef7086c3f4477980be0d1237fc289104d0e461cc83908df7029411d46f7885211cc25a8b028dbb0cac56746d784be084a365c1b10bb91af61a68a8513b60d7234cc5351166092c3da462b84361f6a212c2230e550cde30c862a810f021c19b80d7084a0bd219bc337155a0b440c880410bb11a3e1228a888bb30d1417a45a38496126e516827c866f05dc1648aad01aa0cdc09b812b10ce126c29a85a3048a1b722d1c5350d1e1fc224dc77904862e9a19bcaad02ee0b2405281370ad60bd419b849b0b46092c2998b950ff62a242ec863311221af454a45a39002225c1228a890b461a6454a449b8f8e1bdc121877e810f021c24d86cb02ee0b2436b86ff0df6219a37fc177059204dc3bd46fb826e14d437f46cf851e113224dc0870d960b24367849b0f6604dc0bb86fa8f672d940bb82c9026e1bde29986f689371b2c1e8852502ee0b243d9856b026e092c2998b950a96193c24d85590982176c2b4825714a61fea3d9c6cb16ca0b240bb81370f651ee62568ba08f6714cc5ca87bc8f4b0a244e746cf810e0f4436586cf11651c061cd806f02122d2455f46cf8a4a2ea42b481c103211b2e1e8852d06922af40bb823b0d961b3c2b687b28df7092c29a87b48d9f05dc12587bb0a6a0b2437d8869026e1b3a37dc7b90f760b2438081370a6a2e543d287c30fce01bc37d47e78a962afc453860b095a1a123e1cb9510e91c0644c870100de04243e1835f0c0a18b420d87cb86420bd23e1c3a50736205a3ddc24b04c20b243dd81370a6a2e543dfc21b0fc11eee10d87e48f7315ac3d9c24b0a6a0b2409b87b511651b2e0bb87a10f020b243e28b950d951e8612786d08d9704dc3de408782ee0294043856f0ada1ecc53c8ae30d9614d412587a1116a12b454788048f432e7c3d046cb96ca1e045a982c902ee1f1c36587ca8f670b443d947b5972a22a23d9cb9906720bd23d0c21b041e1f9a3c0c5330f4d1b2e25685590f16176c28e82310f01021e043813702ee0b243d086cb0a6a226412587a486770cec17a47a5972a224a365c17705921ecc36587b50a62093c5ca47a182ee0b242b587a5112e092c3d047a58f661b2c3da87c30a6210ac127878a8f43224429a8b94810f021c5ce478b8a962aa238ec109159d1bfe5ca88608def2e543df45a3941a18aa043c13705ea0b440bb82c9010e2e6419d812b0b46219c36485350dbb2e5438e46cf972a218a2d1c7a10f4a1e8c3e18785085611ec24e8427957610e2043c2f50642029416881770592021c213834500c204ac2d1464f895a22922d1c64f04961af42998b950b461be235ec533074a1a3c411464f84961a64248864f0b461bdc37f89670d791a661d288268d1f092c5ca464f8b461b72213c2d106762e62043c235046e0bd419083cd05a205dc1648b9900be0cec09585710f862e342488ac30d9e109c2a08543076a2b1c4a6809f010e25ec34782890d31109e2978569084e130424e864f0c9a18ec330843909ea1eea367c6cf0f721e2c084828912b51c76111871c9753070c0c846c98496093c3644ba78f421e8c5d2c53117292e8e08480c697430cac55b45a380de042420d85a3018d2e7e0df8190973b064402280b697370e941cd8818810f0e9c0434b99830202d4025477b8f421b243bc87a30ef614c4257842b04922aa25cac54b095e2e525cbc245151d2e562158aa8951f153c5474b93916212d44514b918f7a12bc3e2477b8a9e152c3bd4b8f87361eaa24dc54b09352e361d2878c96cb1b44124877e96a7152c3e347c38f861ee425687ba8f8712d425787c2819b) (q (ReplayFast.packedGroup 6 0x1d061a682cd074a1cf6142832506ba0ba42fc86088e77186c41a8ac317ba2e5439d821b17e11cee5d182850d5f086c3e9410b901e1d2c41f8821112e0a142b5810a8c37021c5b24365810e21b441a889d171a1d7c29a8bdd06ca207441b83a5064a2b3c1e1c10501ad0d96429882d074a0a145d14091973602440438beb0f020f0c5e88bbd014a15ac43f83ed06ca20f43d88bbf0e6a1ebc1a6866b0c3618843168685082a1e0c39e43658f1e1e143ce87a306ca1e7a1e1c08701222e6c35787810e822efc39a87af03f21a1431087b107861e6a39ac82f0e6a1cea3cdca850f360b343e3483d977e1e4c3c487ad0e961ea6142873917451abe04387a881232e6c043883d10be2f345ee853501222f445de80a504961a1431086330d5e21fc1f6866b106e207419283a5082919ae1a6866a90ff275430f46af907e2fb4440899d112d0246043883d179a2f7429a81f90496227444589d1139a217c34286210c1607e4052823510fe20dc40e8325050a02444e786af10de01f45a3488b97ba14d442f86850c4207e411f80a5111e21fe5428853059a22ca41ec85f179a2f7442d88670eb220c412882cd093b21b45e8849d1779203e2a6854b10fd201e40383e3101d1d7e2a5888a8e971d7c25884b30e951d7e41e84bf0ebd2fd61ff8ad890b3092c126873e874f0e9c5f343a98a9a152c42c43a7874e0ea44104bf3839e065a5f8c7df074a1f4a5f7c3e107b622025f6c881069a21725f5c78d0f6e0e943d34be98f1a08943524abb957620e610d883897cf1ac435283a50d552f96111869497372ab43f8484186962ad23cac84117361e5235ec3db0d792106420885c97c70f6442d4bdf80be0bd2420c821073a21c23cac855073e204a3c1c32906561e0a1e1c0a513990d9616683250785021e4ef8aab0f2a021c1b28bdf17b61e542b580870fe221043db4be1885a130c24c48418f221f143d8878d0f921e6442087aa8f5f15342a587ae97bf2784593c69d04421dd2399c24d0e650f0e1ec8415066e0f0a58ac4770f811d0612687408e0f0934383473d849a1cf24ebc3b706d51e56043873793be1f3239ac4bf0f29186e30d8653049a1cec39a899d0e6d1e461f183d90f2126ae5e88219015e02024ccc0430809042e0858880810f2aac0438368909f086c112869e8edf0cac4cb4087810e1fc41a8834906ca1dbc29a824b0436213a42fc54d0a962222427c7dd0fb61f543f283ef1355210619582cd13b520e6111870c8fe31fc4179436583f209845e88239015e062c13081f90472086402481c30c3e20e4202838506c91dbe1b480870ede2e7241cc351107108660fc82610a86210410c48398a5a273411c80fb03160124202476f8a5a1494130885e8d7707e430f82610a8608e45c5852e843b19f430c899c810f021c1a98b7b01660f5418b89d7081627844e681f9043a1aea3aac3e31629042e29a8bcd113620fc3b08821059a09441938999164d021e043810b05e61dbc25884b30ea91dbe3b784bf109d042e44e8bdf1072223c5ed810a971b09443b9421d843a1faa085c54d0a6a092c42988b30cfa0b3430c899110fa278435d810b171a20b25efc08705e5276e1f789db132102461d580908ed71dac25984ad0ee12f765ee84b109661d4a5eec76d097e21325edc39906d51276052817709392f66235846708130c7414e4087810e0c5c5a8840913af011408089d6810f07ec0434bd783f2217a5eac257020a09f2445c54d11152f4e08280d097a307e4130823a977b07e41308238974715345de48a183f209842a1885e85d70ca401382ea810f021c2b8476b916212e43b6476396722c644cb461d86f6184c30e46e98dd212e425a87628dd3228425e876a85bb0f945d14087810e1ba416e4bcf844a1aba5e6cbcd07ba0f6441f4bcd91020f8c41b485f90be08e25e5c88507b22242379c6f311020f7c37a46f387b20f9437948838f260f743d6484193a208e239cc24d0e7120e642083d907c620e2420c84107ba220a5e4c52b04712f1e01380c8810f2aac0434a9584361d0a42bc7b707ca1b42374ca95010d1b9637486e507c61bd2374c3eb07ca20fa043c56b010d1b9e37383d907be1ba2373c85707ca1b9a043c86d0ad6021a5e2c4bd0ca52c46588863e97870d345e0c34b10dd1b06127824d0d811bc61f486f0977f0f6c1f38790810f021c4594bbb85162ad25d7c3a505120d72378c3db07c21bc2043c56f0a96021c5d787cd1776214c416888f113a12c414283a504962ef61a68ab49777021c3f8474f829a1d3a5dcc2510ce618ec56b8bb7851220b25dac25115392ece12686849763088c391483587b60f9c1f08834975f0f6c1f0888290d305dc43440878ad6021a5d6c1ef0a7619625d5c321159d021e043886c8123042c5674087810e2ea40488704975302cc1e8852d139902462b78090907707e42a3821481231f340438091113a1dcc41d83a5105920ee084806f11660fa4299854b0966156434285ab0c16031c41d835e956b14cc55a4ba786aa2e462a4807d0725217e4e88b78908712c42998ba490770d2405283d08dc312bc370482f896612c439a474f8a8e2de2371c6e3097a12ec3a746e38ec612fc42146e1896612c43a640878ad6021c55686e10dc60f9437646e38dc215bc42f46e1810e0f841f48aad17211b2636486e30dc2) (ReplayFast.packedGroup 6 0x22b2328c1bb04dd14f614586fa8433086404381f903ee15b4359449d88561e421d4c4c30d9d0866043849d07521b8435d86ff04321db4444834d0d76217c427853c84331bfc1d4849d010e1aec42780870d761b8410c86510ea61ebc40642198432267441b46ff893a0ea404386e10eb220c443386bb109e152c298824d10260a1c43f46bb87ee2b621d4c09106b61ea443683a90eda222412683db0dfe2e8a1d4c0870ade024443686bb069a0ea23afc2250f4d1276048875f0dc20f5443687a9109e127419a83d510a6194429e876c893b086424e475f81221d7a321c6430cf91d7e3af88b290d320bc0cd475f810e21f4436834b0ade0ea63b9824d07aa0d6c29888b503a21ea444783db0ebe194c31085e50752029443483c48f5f09343d7484f909e0f6c1ee8830909f216c1f388368f2727dc56d46fb8512203229ec867109a09345dd449d90de1e4c41b43a984762f540684335869a0d3c42a419588e6130c0ca410b86720cd402540918ada021e29e80871122021c29e88a3010e14f445480870a7a277c3de809103f21efa048c53d010e1d9c4ef83a9179622143de8091093a21cc4f0810b109d12762a582510a6a12cc33e86191436127437d43a9810e14f41d487bc914311ec3c648418a5a0da229ec53d0a5a0da4048483d913611ec410421d8a960f7410e480f8a522f6229ec53d101e2e74450889c901f14f40ff87b68f3720f450d410b93c2042a29ec0910f3627840ff880f0a9214f45eb8261113114f629e87cc901f02443cd89e103fe1e8e4278b268f371e6c3d181ff01aa0294407824b07b215341ad85310cfa186450d88a110f9203e1ec85310f8a1cfc3d5875f0c42286c0528bd10f991e8e3cd81ff101e20041ec83bb0a62086c3d1480f87b215341ad85310e7e09343e6856b0f922ae43c6479b8f36273405988a1111d1e6e0ff879b0f522b0a3cdc7a90f611aee3d4888e8d6f2f3c3d84219849a1d72085c21913560d4453683850d75024604880871152024444e80910ee6042c4ef835b01220f8429883d50f9a2ee445946b38f9a086c3f546978a9227a21adc4bd095e1db2085c86d01230d6c0438861010e1d9c4ef87bd04a2228c259854b11220f8429986850c1618841d4888502161acc3df809117a21e6c439449d84c21efa1d4c0b317a21efa1adc35b17ea0ea4407854110ba22045f68bef0d2e225c21584af0ec214c435b87b70ec210ac2578531173a2f4424e8bbc8d6f2dbc545849d814a05dc126875f0cfa188432583c1093a126234bc3a904c2277c2e6cb9d0f6d0ea61ad83a913be0f845fa853110be173439f876d0eba12bc12586730c0e042c34b809115291736420835b17ea217c1d489df07c214c425e89a7049a19cc31d86070d6e1734421810b04362b5c14487d301221a92421c56b0f911ade3e2810b04361adc04887e48b9b14c45fa885f097a09341f086830b860d34421865d02ee2ef43ab84bd0a62093434286210b9a21a426083bf07da29da4d3cbf513be15045eb87389083277c1308841152a1cfa420c35b0752277c1308bf504ae21042b5888b8ef61f22420c85f097a0f84298824d03a2194c2f283c304f91d5e5ca87988e732b0c3d846e98d0619ae2e1865c832b12f42988a9d032a222c330449d87da13042b443a986b62fd41d487570eb2219c42d89df0f4e09441ec821b0fb2127416482cd05e620c229ec26117ad0d6e4ef866b0e72217444b88710f6e0d6c45087de86b70d2c21584af0a9614c40f7853d06b62d32335c0870dd221044ef8aad0cd6269c1cd821b11421f6a4d3c66b114214c41f0824b1586086c42f87db0f460fbc0528bd3162519ae42f83e10a621cfc3d587b1171e1f14126875f07de1884589866b020a20f2374c56b0dd12676298854b17491d5e25e84af0ead21064ef853110aa1d6443387a7097a09342a5899d014a02cc420885a933b2f445b2488b8c722c3a3d1c7e50e861f6c3d187dc910714c443fcba10d05210e2a588428b9b12bc2a5853110d21a6a1adc42b0a9614c41a586590c6e173456b835b03f91ce612587388cb707bc29e865a907b029406845f58bea18fa213c329159d065621584f7032a109c41e48698592093429885590b8e197424a89eb0cc91ba637484ad096612bc3b2473b83a209f439d865c90830f644d38a1a907b10ac24c48358a962704591482f8b8e19023e3cb1909f51ebe1448ba28f5b1a0c2158b008f5302cc4e6444f885a14ec261813f089d1e8e50d86210ebd1e7623a8ac08f37029450d473381662c1a35ec24b0e651946166828b16961af430480a50ca221a411f4793851621023c8c53d13491b8e2988bb48dc31b84371478f8a622a72193c50f08790ba619382e88f13071c0a847858a7a0dfa3afc54b09662eca3a5c3ab10251cf616482f2810f04e404343438686018402481e68e77095c0bb8a8a8e6b0b244f5466583a2093457f465f83a21992321c6190781186e0e884f6862f02cc18b45558c86197a18bc1f91399021e5cd8317010d0f562a588b2862f02cc5d489cd0a5a0b6e1ea831705b50d962a58652821701b4585409180fa0862043cb9b01221cd40438beb02161e443cc878d0f4e1ec43e2834d059a1cf2085c73517d61e4c44187890f3e1ea43d6409181222e6c1b2861b106a042c39d855504a21d743b687530e92)))) (q (q (ReplayFast.packedGroup 6 0x57c5f34c43806600ec17b82b1061224c402581c3037a247448f812302ba05044fcc9f9003931061398918943f026450f4c3f810a025c50f892a987b020c48a4c3b946a246261cc057003130de02d84f3066530d615788f2984b0abc612411982d6006a056c07b042502ae4de892481172e7c1148235122e01940568a01015624b4042808b017a046448c4b2f80462cba59ec14713fe2cf2619c15d11e530c64798c2f80b606cc0ae8bd9855e2e121e5c3cb139529be2228bd90ceb000c537415f88c2115448d892f034a057c6158a83125223cc1608c2d0cea249a616c02505f2284233ac8f308c2246c4de838f0cea2452615c1c9185309c44904a39922a2b5451c4c2788860ab4612c1a909e20bec5ee8293170e17ba5eec27f12452b9648f81a909e20bec0ac805b055e2b944978bdd1847160400c4bdd88862e1e31484c895cb06a402d8159055e2e140b7891a946b09ec48f494b84f6246232bc1b505fe0a7414f836d071e0e24220892d125603b42648ae50c4e195a353c4ed09de24a448f81bb14910e1e1b6838f170e24b41a2830b01da28d21c0c2ff00ae05942788a6500390b9e35382250f310b961c383810a5d0b8e171894b05ca24a2171c2e705c6249a51bc057146e0b8c5ee4bd98366058c508471d849e1c72266c4cd17b1308611f80f904712426297823309551b5612782430da912c615782a512110876258821c983f07c44d2442787c6109a60ec3290835306e34285a9018d126e121849a8d3714c434d45bf8a4e14ac2324499832e05e424c85be92e328344ca494588e20acc4b849019202251238ec3e50e39302629f843318111bb61a4836888df10bc232846f090e2fc21fcc6ed07c21bd2168c2d107f20f3a2c4c46f137a129200fc589003d3066237848a9523130454849f793ee10da60bca4100352c0e2148b02982b01bc36f4835895e20d20edc47b102501b6376806d0da105d60ed814b02e908c60f88179046115162488544982710cc2534c1188661364253482f82f22544417865c981f0e0c4de4c0d84c21d3a605c2570459065e1238196981313642324ae1863e2b823e3c4b502ca1f1c21e4c078a7e13642334c0586aa0b621d4c4770751300e2a4807d072930061d9836a93b329fc1a589d8961b0d3c5864bff80fa0282273c4ff09cd2ff60e18b8c97f706c40a34b8586122e124a7c30f054524de1438b4e926714cc1f48652818b031406180bf126d031649980c5129d25164928949018225125b1cb630e2e1c9c23d872c96c72d8c415847f88fe22925b1c48116c52fe60b4801c929b0ac4159894c8e8f12e425a874697ef07cc1174bf1837e05425f6c1b903d12f9e18a82a297cb19bc14986c5800a002c3624ab387de2aca5eec2f90661191e1f28b12889b191c2264bd98866119a5ebc2490ca51686215863d087103260f983e50492032412c85a1141a08ba53dc3ff14f51eb629887ac97ab1f8c10d87c08303061c0c0808697a703bc02f8a04979f116414f4bc585f60dcc1534bc186020a041484bbf8862129a5dec3290bc52eee26784a68c0b18142f94bb980aa006254dc4331521169625b85a48acb149c29280b30aca2a6a5dac2c909492df61f18b7c9767029c50d4ba983e209141174ba5855625e21b1c3e906c52e8e2958523042919662a781f10cb12cde2678aa293572a440c28bc88de311844d542dd849e0b7233ac2070ce91b9e37886e68d83092c3604a2d8a6a28b24c6c1b513192cb62988b368b97003c2e5498f8896263c5964ba1856e005a5cdc57f002929f60448b33055e271c33c800914f9165e0108596972f14c45e24afb8a622bea5cac63908792e3602f8a1696ef0ecc1b34b6f849a074413e4ae1837a2b824b9c10907ca105a483c4a7171211ba154c973120e0aa44894b4d8a8e05345ec480987b62e8a403c80707c20f9c4044b478a8e11aa59fc35301752c9e07780ba964b07e434b47a18f421e62591cbb10f61065e0bc81968e63090c39849db87b2276a587c21f0e852c2e585885d07c620c2585c3e107ce20fa583c3e10835078602481e0960306dc0de84a695ff03dc04041e18086078256cc0f700fd2b0e142882094a7091452949cd939a1cfa0bec49502f92ae61b4852d03fd2a7610a821101fa02023c0c5350f012a2e1bc8596921b0f84578433583ea2c92154c2a91219043e19a8bc110b5040e057825f021e01ec08149eb897e066a4f4c2230e2d1266325849893ab088c39049d1808200fc13649cd8efe05e43e249c18e921d841d287589357071c0a9474b80222cfa3a0c3e3064a106a1d3c3a717ce1d2c42e40d189621d02058c0b1021e0342453c8a70f99269e06b80d5021e02ea4cec07d041d232e29a8b9691432fac10d889997e21f6237fc82d10da0e9444e46a980262dda34fc6ff0d522f9234ac69f043e088434a469f8d3e089c386487f8e3e088c3d348638222218a427c0f304d91ebe5b1882a8f23232c55b476d8f92074c385421984a2270a048c0870ade08641cc836b01210c5e144882a8123024445980910ee61db404887910a6221b418b888f0f9a0f6c5da87a9916a11ec416479183f207fa3b6c9df01221aca37dc289106915162a284668433086437d836a8dff1aa434e46fb8432021c04889df07661b82212c4250f891b8644c87cc8d9f22843e446bb88ea) (ReplayFast.packedGroup 6 0x19c48d857b0afa1654573892101fa03e448a8a55122d0646033891b02c60b7c2388047008a26fc4de89c90882248c15d80190af627fc2d7891d042e272c57480b50321085e21984a308cd051e033891b02c6051c15d8922828f085c498803305be24b41838925028e293a16fc0671236036407f810101ea245440a8920842f00cc01d8067123603641858c33125a03fc0808a391241051e4ff859f0b2a00ec033891b042e11042d78143028e247400382df122a082449080f302022464496867906060db462342df81b2011c02280f701fe245c4968303124e128c0c882df0452297a10bc5950066019c48d80d90d26248410b892d01fe03d448a881596e62462349c0f301fa03e40808919122a0194496867906060db45f38926842f0c0c32b406780ce085c48c80f1188623ca10bc8f30126019e10b859500ce248462080f1102a0432047c05511e5019e10b8595011e019c07e8075122a24945708ad1126101d606c80fd01f2040448a806500ea24b210bc57b11e6019c10b816f125d085e033821702da247a10bc08f00ce011c022805517f20b0c159892b124a055c230829d12620e245708914811f019c0a688f302da05bc48f892f00aa023c2bd8bf90582085a047c06711e605b448f8201011d0dc600a801b00ae085e1598929080e2492086c0f101de24545008916811f165461480f301fa03e448c82171229019e03380f1123203f4086406797fa019a03bc45902a5019e48a807701b201144798c4500ce014c598892b06e2023c4e3857f003a0b0c158892f16562492033c91901e6248407a892d01de245c03b804502a605443498441040224c4500830b036a166c033862900aa2632598c8f300ee0224598869312612cc64798c33011201dc5fe805301b22cc400a800115ed2cc6622800d00ee03640298bfd140627bc48b81b501f224821b8c92b06e2313203bc15900ee23cc61e815911e6023403b459d861224c203bc045189624bc5768c4b125e23cc220845708b224c4492830900ee2454078891900a625044914077989624bc22b893108b2249418488f3170e313449283790882036410080770b3a17c41418b30989705ac4794693808a054c22b892f0de2249462588f305661a4a625c04502a201ec48a8c4b06f23136496810101ea043448c4c4b808a054403d8915125e080406c8077138e15fc47982b300353116049891901e2310e0468914987b24540788093123130ce184830b060a24944968c0f124d26364c6891e96630de414b4ae1966203cc48c8ae1182f02244794b3191e602344798921036a043448c80ef01ea245c496830b02da019c02a891e95c30404496830b01f2245c010804711e6014c5988a8b15c224925fec201170f01140a84217842e245a599c275124107960ce81e480cf019c01080d9040a172a598c1af036a06a448e8921123e2db412f8adc95c3165c1b6829c899306cc17b84c89483110c1598c17052d0686220815680632904490803b006206840308a3b14920c4c18689251262249c221828111e62db40d6c20d122a02340d64a41834e06d448f893100c20c4c51d4a358566058c22383c8943b2464509c20d021927e648a899b841a30a240ac20512291bfe0de8a1c8caf26fc493405b926213c417f805b08820684024836d0cae245400780e900f2246c0df891d170e2bba03cc0e9001e082403c858d14262854003814880f3000400180788ddf008c0918c3316611bae498830906160c14492892d124e0e0c4958c130706272c53683f707fe1bfa33dc915041a248230bc20d01051026030892905f60bf417f8925125a24c41c784088b5b0214044807f122915761b6837918790fce2f58595075a08041068915011a01da1d6c99b132624942208457052e0dde159892e86eb0e3c49642f98bba246a0a2c0070285049615783c90243110422384e909fe24ba086c27312410336090892d019a0dbc4958099123203841ba837713fe02ac1008085001a01341398921041a246c0b0801d0afe160c2d68601021a18d40018140821b03840268043007e22dc45c81a50cf606cc49484130d1204341978279096e0fac329867d0cc2049427b84470289048649680cd06de24ac04c8919055e0be2066c92d015603344968121081e045c48c80e107e5033606682838556248a066c07d015617ac066891905060be6494806114690a0e2098814819b02140828ad30222017408b8099055e247c495841106de1bbc59982a70522185c13b8283019a0eb20d6c2b302d60a4c520801c829f008c0d6858c815701ec042820105ee23cc2ae892b188a02ac4928309188624c448d81c7009502ae03e82f7054601f42ae80a302be24a449588f3006601ec042820105f224c4182830b124e24b40558a83029e246a17cc44117fa118422a891d123624bc3758161058627e20afc03300720bec17c82fd05fe2494493892d12622f9c570815f123d157617b807d0aba24a417d8c49853a24922aec2f700fa01ec14e8925060e0c244968931083a157420540ab80fa312c49680ab064201ec0428201189224846208a1f15a6310c4954c4b860e02aa33dc1a50356247c33d891c989301f403d82f7060e0c2449689310ace26ec205841d188b01f462280a2988f26f44934c45806600e4569805d05f60be417e82ff123e2494493892d1262)) (q (ReplayFast.packedGroup 6 0x54c0ac81c711e606fe16081be838f03ac076867a837f00940d482f7142103d657a8a6912560afc18d800d007a247c151838f122a2b5415d857d01ea0f3402540f580ae07140df81c71242247449880e9004603d222ac16b125e115c57a441d94e224b21e6c91f0732010404b815704e2248410680a10d490dce01e836d06e6185c48a436f8afa01d2199c20100fd0b8e04782df986e0ccc49784f105bd0a4e49784551261096e48a80e91471019e033832104b62b4c61d425b923e0c4c01e8c2b0095036606c891c80cf00f404e403380a62464047891f00ae24a4019804d007a00bc0338a49148a24c4492892d035a05ac52041ad807a0db41b78081013224aa08ccc43011e247c02b8929007a00bc524892501ee0acc2f88583023100be479808f123e06f40dc81b71262246c48e844502c616bc2dc85f1005e24945ee833c805f23cc047891f0372246c0b181bd126211140db891d0b5e27fc2bd85b50c4e177c0dd892100a624640178047010a02640d6892a808f00f4040807f06da0e3c100892d04b61a1c2d9822907760e52017c915011e247c0dc891b02c606f449884450376248402b8929005e0234023836d135906b6161801a81ef00f402680571252023c48f8067126229240258925061a0cf4140892680ef06e40a8820d122a023403b892502a6110401e827f055603dc498800f12820a4c02b85f11252160c00d8a2902d624ba07bc441007a115c49780f7013a24a207bc05705f606b203bc1b902a2083448a820b02a6080401e86f100ee0404498892f001e1a9c4798a49011a05ac4948057058203dc5018583122e180419882e112460b8c18a83cd05b1022e045841d1239022e2cf8595060a130416484a3123e05c45f88af904020834540845f122a013404544a3838a023c576845f838a17ac012803d08821164492801305020a6431a829306da185c48a867f01ba24b448c8c35150624a220ec305092a17a420e8441099510760e28aec872b02ec48b433d85662b2204ec06100cd019601e8065037a2912032c919123e2ccc48c88f30946246c17b803d08da01c42b3833d08162dac0328b51124e0c0449283831256027455883a680cb00f417b856708160db4044803300ca19e44e3857f02ca005219ec91911e6022403882f7007a1074085833d12560274525846108be115c492894d06020dcc3518927180a0e52251c033007200ec2ee446d838e072448d8b431241118e046801c883f0c7c2b3841e88bb19bc362829888a7058448d43f192422b3448e437189d613c45258930865f015c51b8331124e0b844d742e5846a247215dc08f17f22f3c497427382c619d4345421782c223ca0c8c16311e505f62038928829f298448c414795a6018461d410188ba118c29740ff846a245a07dc411057e207c2b68828805b11140d98163028616e42f084c8801f0bfc184892914922492004c0e9001e015c2bd85eb0002002431a81b1034e246c48f88f3005a2bd207cc27300ba2462016c44108c200b449240f780ae005c15782c1057e2494497892b08a6116417282a081eb0bfc0da858c80230044011805702c2080c5158a1515ce053c49680df01d2246448a8a1f187e293449540d9836e051a03ac15d1771019e0de8a1680ab06bc0be4047841216645fd403d91e6036402a892900ae00f449280671236011c15f82c1125624bc14f829d14a2110422a836d071224b4498891500ea31140d980790b2e248407c891681df2d5449740d980aa24a406c82fd1899036647980ef12320154494805700ce246c06c80210002245c07b80f9122a24840448b7114e5036602a892900ae019c48d80d901ea24bc0b18a110362248407e80f9042e245448b801d0af6165452a40f5807a249402380f51262115414f40f580aa24a402b80671236004406c8c450366162a078c389122903be02a892900ae019c48d80d901e203cc47989150d96248202bc05711e501660b08572807b015449480ef122a03c448c805905f603dc48b802101b2019c48d801101fa24840d886350bfa03fc496841311e60abc19782e1007a189c02383f107760ef416c892681df015449482fb00ce246c06c80ef1232016407a8379125a040407d8921122e01940d882090042305c2e540f580aa24a4077891905f6016453e88f281df015449482fb00ce246c07780f501e623cc48b892d1242015c1bc868080ab01544794075860e0dc4492405580ce246c02a892101fa03e410b8915122e01d44e38a5480eb01d449780551242040449680f901e6246402982bb124a0dc448b802100ce246c00880d9032200f21b8c30b05bf2d54498419180ce246c02281ab034a064215dc055124203e448b802101e624640298101125a03f448a821700ea24bc033891b01b20114183874b1516247c0d581471239015602a891501e23102086c275123101566228067123608240d880d900aa043448c80530bb90156033891b0b3627d40b080671236082403a892f01b201142368a2b00aa064648e891f028f0674511407580ce246c0b1807500a6246407880f3122a24841048c45021a166c4e389f50afe0dc42208bfa80eb051c033891b02c603640c88925088e0acc5f281b11242085c03a89fb003906466228190842f03cc07e8919011224520c8c191124e019c48d816305be24b40a38015004a) (q (ReplayFast.packedGroup 6 0xe24495830f11e60574006806713de2e6c3468627070d019e04b88f280b3004c492830f00ae23cc008801912360574047803d159a24744d689bf088216bc377892313fe15ec03a82b912560e24607891501d624b202bc013124a019c02b8931060a195a02bc03d002624940338931060a249c17b80110032246c0d2808f11e6057402b805904b6248456686eb1379019e033892d0022006448d81a5011e23cc0ae805700b2096c4dd892080cf004400c891b034a023c479815d00ae016412d8921007a0bf41858303125224c449381c91409016602b891505ee004c492801111e600f4619893100b224b417e83031252249c50289bf08da135c211891880b3004c528892480af004c492803d00b2015c04040598026249401e80ab0106015e1c7892d05fa0c2c019892880ab02640404047889600ca009c8f30506004c49480110032246c0d288f302ba023c5c2803380ce24c2009c28d0022006448d88f302ba00f46178013126200cc5bf891c8067006448d88f3002205740d282fb011e0abc2b98447125e11046178931051a004c01989210392011c02a8a6712290156075892d09fa292a023c0191236008c17d88f3055e00440d2815d011e2842019c0191236048c47982af0022006448d81a502ba00cc0a089ff0af601d2019c0190406246a00dc5ed0359006600c81c5124209c40084019802223cc01e8019125228144938033124a059400d4033803224a401e8a4680370064494803d0036290c496401b803224a400888f3007a006c15982b1125e019c49589310066071c07080eb1232245404c807e806706a41408301004a023c479800d007a16342f680470cfe0a6448a899b0ab9006e1808025003224a4008808f11e6006c4978067126206a40198a10808f1104576403391e600f40e380ed01d6248448a808b00fe15ec042801c8037004404788f3007a012c1898931088613bc61186490909006600881cb11e600f400c892f02d20b04025801b057624946138931063e0c640ab892d124e27e41bc8bc10be2160c016401b91e624bc160801109e605a4190808f039600f4019892508c20c6c18a829b1262142c49689270e2a0534041801b037d00ce22082f711e60b0400884f3011e00f46138931063e0c644968927146217b42f885ff0b0630dc3448bf9081e2464042811e80330044595892515da110422b8931184a23ca008c91f003224bc01980111236116457a401b81d62452008c8f302c2015c494891f003623cc01e8059123a16bc2d889ff0b7615ec023804b037a06ec498892105fe0042023c123008e247c0198049062a0c7449389311442015202cc04700ae24a448f803311e600f451e80e7062a13ac4918927056e28da023c91f0032011a02bc91f003224bc0b9803d003224bc019830f1476246c51e891d024614240338931003607a40f181bb0326248402b85b10b6a16ec313805502f6249c48b89bd06da26fc498845118262b2c1e583bb0d0e24b202bc05711e500ce00c892f0066142402c891b02e22fb202cc92511e6248c1558925003224bc019892304fe019c49882170612263c09180d880af05842d74033924a24a417d88f3055e015c019801b007a28ec48d809d01e2016448e40f1836e06740f3405983560162073c1b703c90276019803d1476246c4948925003224bc47984ff126206cc0b088f300ae2f62019c019008e0124019892e808f05cc497402d855e30e200dc019125e05cc00d891b0882006449786ff1262112c492817d003224bc01681b70067141c0f440318b5a2462017c2bf0822299461c402d80ae006449786ff1262006c48d844b124a11044df8927060a00940d988f3123a048c24a829f05422bcc0f0892d032612a402a80fb0b7a24ac2c880f08037110457a4019803211041c58019007a11142238931124a06f4513401991e605ac00c893108e223cc01e80330036246c23481b3005a28f4025891d005e06ec01185af124216d450a89ff0bbe189c2bd8031003a0214023891515aa03a41048c3304e500c647982c3125629446198ae71259006e0198019126200f451d82f7013a24940738929061a0c440188927125a006c5b64053810a01fa00dc8f305020cf42f88583004a0acc0dc803d029a071c508801b00a602140a740e791e60acc49181ad0be2160c61c409d862a249c47981b9007a292449482c109da28dc49140338716006449888f3007a06cc016804b005e0a7c4928309013900b60d988f3007a012417b8033013a2494524831b062a24a4496892709da0b04616802d01ce03b409189171242247411a8adc813b0acc2b9403391e600f408c80f7006617bc04289f514b201fa00cc8f3007a02740de89290096015c17b831d06320c7c4928927125a28c401285ef0bda27d400c816315ea246c57385af04de248448e84df15ba08d41198b6082c723cc0b1838b95ea246a00cc03d013a24a44798319124e0c744928a310be2160c2f789f50bda009418f892d05ee0b0402b81bd09c609bc48d8455003109be479803d15ce28d4490820104dd0dd61ba8914854b02dc48b41ad85f60a945174013924a246c0d2801300ae0bdc618893106320c7c493892d004a30d40d686350af6006447941ad81c203ac48c8915035a23cc1c58bc0879b038448c42bb923e0c54493831b125a0c74498808f02ae) (ReplayFast.packedGroup 6 0x54448d400b80220134479803d00ea00545698030800f2484491800700020804001891501d2004402688f30016247c030805d1252246415b808915ee005a005c0070002000c48a80e90022002c569810c80170804001891511e6002c2ca808d00e5002e479857b02ca01d2003c003122a03a447980251412247a002c0050c6a16342e5857b142a001c00b8149055e110403c4005802201844948003122a0134479800100e6271c491857f1741000e00888f3000a017448c809300a6002c4ff8011000a01844948019009a010c02088f3002608042a4802d1236011c0ac81dd145600bc48e81f9000606cc0d8893112422e2c130852f024a0e344924003805a246c00589ff002608040238159145624740088005005e00642a4805300ba246402688f3001a0504001863516f2036c07f4047805a246c4798161008d014e00884090009011e009802f003201f44ef869e805f00b448d800b13fe004c1008a2b123a2b74002402d80260044002805d1439004e009802d1235004e01e807f0022001402e80190026002c2f58011000a017448c8061125200641b6804d11e60abc17d8aeb17820a5c49889270882111c49784e7123a06ac35480e1083900b65b680048027028c1c4892480170044002805d123201844948019009a23cc01e857b0016246c009892b07122494157802d143216b40ac801c805b0044002805d1232002c509891a8027004447980050af6017448c80611252013404a8ba11245002e2bd88f302c20044002805d123201844948019009a23cc005892b0712249415780930039002e15f80950039001600c8005124a0e2449588f300260afc0058928802700640028925071e24b41c4892b11e6247c009891b002201341b785ff001624a417e841105bd002e48f801100be252a002c91f0026246c0d288f302ba00641b6802d0af617ac4ff802f000a011c0a1800b05290016002892b00320db4016857b0bd624a417d82a712450016017802d0af627fc2f5891f0026246c0d288f302ba00641b68011007a0e144968307000a0a44023800b00c6050404c8332805f00b42bd891f0026246c0d2801906da23cc15782b1125224ac0238385000a24b2016c8f3123e004c48d815d00320db4008804d005a24b41c2892b0562019c00e402d834a23cc0ae8011060e00bc0708919005a2b4a017c011009a23cc22e8047005a24a2009c91f002600f44cd807e8027247c00c8011009a0104479807d00a624941c4838f12560544496815715a2056422c8931125e0c2c277802f0025014e00c807d010a0044026804111e6014c2bd815102b205bc1bb801c80a717ac00c807d123e0db44798053125a0c1c02a81a9034624c41d6891c80ab004402081a1000b0c1c2f58011009a23cc006829705320abc0028ad3079a18d2029c01906da00440208a7115a630d40ab82fb08820a5a00cc03d0106014c48f80191336246a00cc053123e0064492803d01060204055808504020044026804311e6003409e815d034a01542258047126224a403182af022e044400e836f0af627fc06681410816000c2b385430b1a24845bc80e505490156029891f034a23cc0ae803d0106020404282010022013459e40538032249401e8083010202ac042820100220134479806112520abc0128921041a246c0b0801d0af627fc06683c90022010c020844b1262159c090402581f2004200cc01100860a72009cad301450046479803d0022004c49280531252009400c831b063a24b449880e101d6246448a805b00ae015449582bf08220e0202bc0250026249400c831b125a03ac02b891480b70094009892500320c6c49680eb122a23cc01e8085012e02041c4892a803300640098c48803323cc0088019123605740298929007a016c4908acd123a022c22085af13fe15ec03a89228117004c03cc29f1249015e029892900ae004c4928019123600444798389071e24ac49682bf08220dbc2ff82e280b70094009892501d203b41ba402580f22474029892900262494008803d004a0a7c566804b053a24840e1805a804b004400c891b034a023c479800d00ae004c4928315124e00942c985e102ba014c494831d126213c42e48193009201e448e84c70926062a03cc0531252015c00989250022006448d81a511e60574047800d165e2bbc2208629137e28cc4938931092a295a03ac2b71871014e02b8013124a004400c891b034a23cc0ae808f007a0c3c029804b0386247403a8079165d01d60298013124a0c3c01e804b039201d2029c013124a0c3c52d805280b3037448c405380b2249c4988013124a0c3c01e805300ea2b3448e84950032246c091805700220694479815d0b5e16c42dc85bb0bee17840bf84c5045213ac1a082e1059e0eec054839480a7016449380250026249418780570022006448d81a511e60574047803d01162cbc02983f08117004c49280798882101a029c0570022006448d81a511e60574047800d007a1a2c100820913de014c48a407592420c3c01e80e901da037c48a892d12320e3c4db842113e101660098925137e110400c8013124a0044498805912420c3c02b891b034a23cc0ae808f137a27241b68079122a0e241c7892b125a15a40768075125e0b0c537407580b224840098925137a015c008808f0032246c0d2836d00f224541c7892d01da))))) (q (q (q (ReplayFast.packedGroup 6 0x1ef20a0c35507fe23f42a08a79072504f644d81090e0504961cb838514f22af2091c56b0fd1048616689da82030d3c30e8100823f12e430d409784a6025a08cc3e1175d045615684b0821b12cc0cb410187ba2c32048c4350121001e030800681ff10cc60340fb849a1cea07cc5330ce103de29a85a281eb0f9417540f189721992077c24d178d03b61f4870081d714d432d40d187b60342074c9bd135a0bc2073c54f0935039620a8735077d038e12b84c114ed037e1f18c1c81bb17d44c440db8852005c239850f0061036633e8a0d17ed00e625b8038819b14cc54c40c78f6a08ea061c54317a207e413087ba81570f7c05386428153093c33940a189722fca04ec06f06c5025e03783e9018d025626c8a80812714c42998810811f12ac25281c309d1023623c844e811707c412281fc811307140ab4083814e2fda040c3ff174d01fe1ff8b2080f30ffc03bc355154101d61f083a505120d5a039c0110a522a9a033c1790d1d005e1cd801680cb10a429c852080b70f641cf83ef13e5016625786fa80af152c3dc4055849a090c36140538a9e2f5a026c0f3023a0104135401d82f20072023c417066e0efa01ec259132a15e413e4005800a2d9c01e88a480871f4c10d878c807b10d45b386ba807721a421c4039865213d201bc351169900d603d81f90dad00ce26984d080630a2c5a7402f80fa0ec4050402d8ee21d841948752804b12d4239842909ea2c6421b402380c226d2010c1f1095e094c11881790332030c0fe401d895a2f8200cc4c1177d005e1a5828b07ce0d72009c1850955004616a84aa801f0fe41f483e510b900365f78be310b9002e29585230421002625c84c3085a1262003c1bd0a06079a002c82316b620aa001c2d3150100060008201001a246c5b6800b1875000600580010022000c48f8063035200ca001c00d123623cc001892102da001a001c01100c224a40028003122a23cc00589190112000401d8037009a06d449880150af6002447d400d801600040d881ab12422474006891701ae2b8a006c003122a081c008800511e6002c48c8089009a280a002c8f308a6000447980051242069c0da891f08aa24c2005c0010022017448f81a5034e246c49080050002004402e891f034e24840d1891d035224c40d2891b007600dc001891511e6002c492800d0af60fcc1b6837306f224ac20f892c801b004456988f300ba247c0058925055e000c48a804d08c5002e00081a71242068c48e81a91262069448d803b006e000c48a8011009a010c4798461054602341b6801507e615ea000c003122a004402688f3000200e4005800d002e2b4a005c01d123e23cc0ae800b12350036000801d0022018c00689271232003c4928003122a23cc009891b003215ec2ca89ff137a26fc1b68441028a19e2006c003122a0c14181800c80332464001891511e60224008804d0029004e00e891f00320004007892515a2004c498400b8016000200ec0010072000c48a8011009a23cc0308929002f005c17c40198002003c492803900062454008804d11e6080400c891b003a0bfc498802100ba246404485b7032203ba010c0010402006448d801d05fa24b4190800f124a00e4001891500220134479891f00c605740af85b707062b5200ec003122a0044479892915a6018448c8677123d00660088017028e24a200bc00f124a23cc17e82ff125a24c423080f48027004417f8ad31295003e001891500220bec184830712522b4c006c93100ca24b2005c011008223cc0ac81530016247c0b4892f1656115c2ce892480170044020803d00c2003c494893105f61184492400582b2002c479400191e60014006891b00020564005c165123e001e03b89228003000c48a88f3011a000c48a800700b2001c00e857b0bd6000c48a80eb125a0014006891b0002002c009820b002e24940088ad30006245402088f312460adc0d6827f178a1104148892b02a60db4572841f1261005e0088ad300062454075892d01c6245c47980f5022a0402009c01115a60414003801d0b0618042c086490aea000c48a80eb000a003448d80010016247c026804111e622dc45c89ed02ae05bc220892f09e60b042418c37057a075419884bd04ee0f8c5894007800a001c000c003122a0044026804111e600f40118021006a000448e8917002a08d42bd8595147e01ca006c8f300062454046800d123e085c0028003122a004402088f3007a004c00b80e301d6037448b892d12322b4c00e857b0b0627fc3008019124a30bc4988a250ace08041368a2b05c900660088003122a037448c8ad301d624b40718917042e0014479801912460cbc27984f105260dc200cc0110006245406e891915a603ac49688f3057e006200ec0110006245406e891915a603ac496804d11e6007461a82bf124a0066528892a802f085c003c0070021004e0018915002201344798023004200d448e891712ea16da006c003122a004402688f300ba246406e85dc8017000c48a801100ba246406e8007809a23cc00689ee800b000c48a8011009a010c479800d124203a4005891f00c2017449489190112001c48d82090009001e005891f000e2db2005c0070026000c48a892101d223cc0068011009a281c00389210006245447980011246004c005857b0b2a023453a401380220104479815902ba) (ReplayFast.packedGroup 6 0x179c0c28129104e071c3c7409780361b7c12784b50d0a16a449985e50152181c2ac81090a821c7432383ed04fa0a7c3c682a7012e049c05288fd10390a7e2e38109049e12d400d81f701f61d242f3818502ee1eb4413427d898213c42b4825704f9026614b801717ea15b404c83db07c2206a04cc8230ada005c04c82971056208414f83a713be0aee5f5821b0fa60ac60fc826115490a7e00b84b501260b3a04cc56d052e005c5fa809300360cfc41182c51056203404c8821103a0ca415f82b10576085c2d28825059a209c400829e8577092c126878d02522702158c33f01322084415880d06520afc404824b049a1e340948748852f208c40c82b10ada0aec10a8795002e024c00d834b0dbe093c54c82a7052d0aee2b6882305b20ac415d42d987c2208215dc56d0576005c4118795012620ac41082cf85b20b3c3c642d98036092c16c42cf803604cc3a4824d172e15642f285c7078603ea15dc3b50f2a0aea162c4bb096a202a15dc33f1056203404c82bb10410506125878c802f15ac00b41258a8204940a0422f814a23f210ac3e907c21b6a040c4290a721e4a00bc7ed042a024c4118017105612d4409801b048615b441083e10ca618b404083ed07fe1e545898973020a035c36f4081896a204c41083e10586020440983e105861f4c2a18243003619f43258a0d0ce6181c167881906aa01e447e83cf104e0294164842b092e13042b48257045e147c162835e859f006c40983e10ce6181c55f82cf05b3035c17a810517550b1613382c5059f0a9c4f1878c858b035c17a82f317a60352161c243003619f450681f3028e2654052817711fa0f4403988190692127441342c185aa025215fc491038e25e200bc813104615b400b882a857b2ad4339851b0c7610ea00bc7ed0486201c10a8093003612d43398607101a026441085a5002e0b2453d881881030e643ca83a70102226215dc32912ed08562b58214851b10cc483422d8cfa1a1430c863301c90856409881d0fda08b4049801b07b6208c15d81c9038e001425782430d06170c41582bd0fa608541598748842b05341ed8243003615642e886850c2a14fc238834d02521b3c15f817d08d215b41468821044a1a9434b821510321e5403883ef06f90afe27184e501162fa4153886301ad0af60f9825915e21d2410d81290f190aee11687ed10460f6c121878f104d0ae625a85a0856705e432e422d903a208c11682b1896a20aa116c3db01261fb400d822d08e2071c0028c0901fe10cc04a84d9159605340bb82430ab2176c4ca87d2845b0f6c1a6809310461fb400d82b10a86090c34185590c7a176c15988250866025426c84a7059205dc14183ed0ad2095c116851d08710ace00d83db0fda090c341863d15810ac61ed801b0562090c2ac85db0fa626540bb8c1110490ac61ed834d003610a43e981f30a76090c4d242af829a03fa156c52b03fd0a7e26c84330cfa18645da8a848527090c10b4197830a2f240094007971a001c461401b905a152c413856b003610c40cb8293053e14fc26c8aa3177e0acc1ff83c7137a14bc0fc846e853f006c14cc431087e06d6098848e8133204c29e8822803715b4157819700360e641d3879506aa15041ff88fd010223fc1e78315053e13646088ac50ad1006e0cb809907fe15ac157856d076a065c2a582b1088210cc26c88f711da0cfc46e88e505fe0a6446c81b51502132c4de86550036238204cc2ad0ad615b4157819701320ace29f84d9053215a204cc00509160ac447783b50772150403c839716420cfc04c88e7118a104c2e642b1800a122c47542af9556065a156c9df05250a9e60a8812854b0ebc55842a389b22a6a14dc97313ca2afa14cc29304c21abc14bc9df0f190a5657d8660832f153440e417f832e05fa00cc17700310a4e2a787ec85232c9c06b42838a9a26a2110c6a504421f4a140c42d075109fe1a580cc8493123c21f40ab849202aa139c28908521e94137c50f16e909b61dd82d884d7130c3e2425b8486051a11ac4ad098613d2119c43309b21f9a118c42908e610da10bc5310ded08361a980b8841710045ab42098312129a103c11512222e944bf42038a56149c23587890b7d05be0b78c188403129425581c30311045659d8115121d079625b8b1683c315ac45341d5900611ec3f641c991462a2445841c7838e20ac23f872c838f2d745af847d0e2d06fe4f4878c817708e405d41b9839a074c3b841b78a6214cc43041b38fb6087c39041a9835210120d8c7e1043e1c9a0d6c7e904b2200a0d5c6bf043e1b4a0d4c56d0819069e3f4821f0e59045e39681d10e11018e08b8062834b1ae411287c88347153c40241a1830a067a027c04f137106761aa8392833320b41ce887c832f20841d086a483230b741f28a9e8317093c60d417f8d5a20641d5887082fb149c295846682f705ec42384bf0ecd05ee25e84bb0ea505c61ad87670966228a0b6c39d139e18141624169896e19f20b2c475085224da0b1c39f069e0fbc505416188520a2407c415f814e051a029c531096a014a0aec5311069055e195878c82a712d40544151865213ea0a7c2c9012901b6195871c809f2bcc49c4015809e0052035c47b0e0501a60a7806d00d601a43d3414f8d561a44037869c82931dfc11286a0828f09645fb41458212191a0a1c7270446)) (q (ReplayFast.packedGroup 6 0x4bc34a438588f60a9a01ec6f9114a1d9c18e88910ff61f8408481d100790d461a880fe86e30cac02d42ff89720cca17bcb93095e193a11fc4ad098608fa004c1710ce60bdc31d82ff0ff6227c3b388a303a200220d6c8030ee206b444d890d116102b62a180ac82bf0bec34185590c7a176c0af406585f622b443d880310d622943f48083069601920afc08302be0dc41c340838e06200c0d687e9010622321b8cadb070a0dc21c3c15f070e2b0437c438782be2b041c2c7fb0fc20a7c442438397860d821c0c85510ca0a3c409437d8ffa1fd43f787fb10061fe406d87f282bf1ff437e888702be1f8a18ec31d11450de643b886507362252064c8470ff61be43f08891110a1d9c01380c886ef12ac25284e103110dd60d489710cf90dce23a889480cb07cc2ed806486e31bf423986f886df153c2a587fe86db05e401e43638a46156c25241a9849e090c36c40458312274c022804909c206a42b4435f897e12e4428435b8066129a133c54304ce174a18fc51303b1023e18f808e86a32e24608407382ee01ca1a0c3290e390cf629f84d915020a364de828c866f15344474335904e2034166881c80630a2c28880308667093432f433184861fca197c93310ce1d643f98b410fb10b961728771096a1d9a193c36714da14944074319849a0c62185c30b08790c763fd81790ecd0c1e18380528637223c1ed886c8633090c3a2431587c22272161c86705861fca188c32b112d0c3e23982b88193029c064430d896a22d2184c4b509762142183c30706122182185cad703910c261428289108d0c1e143828910610b6e4c582da860b12dc25a8846860712f4180c42903b314c40ec41e7808a00fc0f342ff92a22b6c45542fd887a2b04145884885f715342a787f685f3199c17bc8b10f1e2292023c34f008d0b5e16b83fc85df0ca455b42eb85d612e425b84b50e990bae1758765097e2112175c4bb097a1d42172c4b9097a2292171c89d111e0fbc43e415b92be056c4b742ab8ece11ec3b8425593162144192889a818b123c53140c184aa009c4f54001920223d415580c500020b8c060894285c7251c155894885bf0bbc4df81de85b720ac406832910410b164de8adf154505fe162817e856f077c02942a992f6244c15482b7129e261a16cc533084d081e21684c30899077e0ef8206859f0c6c14e42c5858a0eac1cf86ac858b1ac41d18870858705e43ac42bf864a214202cc53100b10aee14483270f490a9e29986830c7a0a2421b851b156905b6142816c812f15241d8807d012d0a7e053825a85230d3c115428186a60b6c5ab427d864a1e5a11ac32b0469097e29a8658846312d411842538a961f12072c3d901c908fe2a58a9680b7153402d403b897a00ea023c3d9008d05ae0b587c6807b090c01e40658a620192115c535175903d625f80f481df0f9407742278a720a02110c24b0e0d0856121824b0ef904061f78100841b083411f42118a9e152c387420f8496093439841f5885e10fa0efc945120a240c15a890a82fb0fa40be40ad84d202b20cec1090e8105f6129806f0199052e1f7824f0c8d051e0c484a880f701ec107414584ba097c025409383f2024c11d4055849e0152094c697133a20ec0be84d509ae213c04d4127849e051208dc2611611041e25b8426808301044d8409787ee0672029c0171059010e26d8b29062a2a0200bc56b012e046c0838053002e010c55880c28237277c083c0970daa014c00b801b104614c408387ed10561b7c25a856d10420f94342867d0c42283408d8043156220745d98bff1031046e558881d014e051c4f187d2820f208c2988097105608845f484b50a8607d43f686a50dbe041c113871702521d240e8856d023620841f280e704ae084c1088a7917120534002848b12b208ac4a94053904614c40298399012e005c00d86df049e049c1d783b313be010c415854304c212d45bc882110321e3408484270446203438b874f02960f9400d86850c662c4c55983ed103a187c54981de80a7005c02983af0ada025c36a83990036208c29886df0fda20ac4108819096a04241f284270c8e1c74329880d07da0fbc2f2881d06a60b0c55081df0fa6209c164854304fa1a6a029c56d012e1b541cc83b7042a2fa400b83510a82006c110882b066a07d44118531096a1fb43528821020e089c1f2871d0c8e1c5c02983ed02521794330874916de09f412b811f14ee084422d8004842b025c36f412587fe04920ebc1d703ba012a0fbc29d1811010602089b2837b14fc26c856883770a4406a4097905607dc3a38097002e06ec2b68215010e06f44f0801b104614c441087491032207412683d9069e0fbc33982830c760b2404a8adb10490856415801717b6085214bc3ef0bc508560fb8747002e025c0dd856d13c2006c4118531042a1af440688211032109c3aa810507de2cd440e421593be025a0fbc82b002e025c0dd856d13c22ab4411813317b6035c082801b1042207440c878d07b20fbc1258b2c837b0b5439941bb812e049e4ef8be881f700dc1b44097812e005c1b48353134e2fa204cc1e7037606f42b440979572005a01bc529006d005e2b580171025024e57f8212802f208c04c856d042a0a5c00b8093003620ac36f8821096a093c49985e5012e0e9c15d824f003620ac25a85590b8e04240fb80fb0e92) (q (ReplayFast.packedGroup 6 0xf04447411188ea20b2081c0fb0ed10246048818906d214b413381b917a20bd406b8bd305e502460c489e11556100c0dc809102060da4294857101ae0bd40888501031d06e655581ba831306e4555856b025e21645e689e1086a005c19f83690a5a099c0c4848b0542077a0c4c78f181a0bec0c489c318220a1c42641b38a6206cc58187c083732784097885915560b8c5e6833715f607644e186110a26146c214836906d60e640db8071934201c41bf887c836f2094143884a828f14c40a341b3897a086207dc48901f506c624484cc835b182c08c406386720774031404b80ca137426d810b0096075c031407b84d201ea0d4c27709f5069e168804a811f023c25241478ce61ecc0ec404980920b4c0a380c585a603120c8c48b05bd063e25384a5030200720c6c54f048a194a0b7c531097a268a0b4c42904bd059e214822a82c709e420d409f80fa1a5c552809f038a213a0afc54309b20534032415b82de12420aac4b70ea9052e2a68a6a827f14c44fb4139849e0642040c531010104ce2a68162824b153c149411788f609ca071c1e505d213045da40c78a8607e413082131556031a049c54304c2024a00fc3e3156d005600f8014818b0c4c17840b18372045a055c28513b1023623e8950810713645df403f807e2662004c9e3001101962198588809b0b541b1403d908e221416688a2803b0b4c025400993be00241c3801d009a00f4366856b0ada035c08885d8809b04cc032801d0ad604bc0c781390ada2aac0f18795076a12440e3804d0155019601e8b1b003900f600e812f00ca29ec1ff88fd0ad600f4041808d170607fc1018135092102366088ac5037900f600e806507fe29ec1c3856b13c215b40978083011a2e0c1b78319161607fc10184710079023660889d30379020e032801d0ad629ec2b6812f01062e0c19f848f056e02340ff4083803a002403283ff070e150405882d701ae044443180550ad2070415684a680cb04cc2b68083157204bc2b581e3031e01940558795018a069a026c96f11d2259416181d30099031619f82db03a625aa055c1e30e560e543848711022e0baa041c56d025e15ac55c813900ca0a343ca812f091a2d8c0f181b302aa056a032cab90ada0ed202ac4e109be012a026c8030fd207cc0d6403d834e0d7c026821f03a61f543ef803d0fb101361af87190e3e1c9408b803d8a660bba00ec009134e0e1a004c56b001204bc0d34009827204bc004801d007a0bdc1b781a90ada0b6405581b7001e01542ac85db009a087c3f0847d0f1d01363868083045e096a01ec43309b2151426c8bf11825007609781a7001200742b68065025e04d45b181a9007a0dbc17b81b10a62013402a4065824a1bca026c2b90d0500f6004801d007a15b40d4812f00f204d437981b10a6212d40af403d803a04bc01e813503a606a45b18305043e1f3c36987d50fc2153c1f58531156e0ca42b687de807b0074004812f0e1a1c6409a86bf07d61c442a781a90e4e14c40b48a0d024a00f200ec12f00ca15b400e87710fd2200c396813d116207341b6401d825e01942b6804d0ed62c3c1c9821f003a1f8a032c12f00ca069a055c12f13c21a52032c12f0ada013400480c500f22c3c0e782fb00ca1bcc09f86950356087c4f0838902121f8c3e787dd0a6611e41a680ab01ce0ccc1f680e2818b04bc2b6804d03c60314246838c827f12e4587404d83c61c24392870d0e221afc08b84b904b20f9408480e71182013446440c5825e0312004c1330011020e386803d0d7d01561c9872a807b0a7c39140098ad6020c004853f025e15b409f821107161dac097821106de003c0f1805502ce2c3c0e78393029600f4217818d08e212042338bf105f906360978211161e073c3b5836f001e078c02a8795076a233c55b832105ea0b6a0b3c21103c613040c6824909022c3c0b382fd8f2a0ed441387ed05d705e44b042498ed608441b7805503562c3c0e784f70cc2175419740838ad6020a0a5c42b08fa0762041caab0ada09243b5836f00aa1bcc0a58139007a14c433e8a0d0106005c1b78055161e11f429886830c7a073c55b89510621052e1b7812f0272052c029428d89220d42124c56b027f002426c853f06a204fc0978490827f0a3455140c9896a0762004c133001101961ba8724801307fc12480650ada15ac1b78055025e2d8c01e85311082003c00440658192015412481ff0a56149c097856b04022d8c16a8841008a129c0db84c10ada1b9c17d82e500ca0ccc1c740c98ada0154124812f0ad60324555813e819315b42b5824905d6015437280c90a62057a124c12f03fe15ac046c52b0491007623c81cf098613dc33086630c9a191400e808d0f9d0b66388821f0f9d04fe5b181b702aa0bac364837d0a9e1a0c31e81b3027e21ac17e88a483671c7c39687190e4a1ca439380db0e4104fe0e982d90356078c09f81b3043e0e6c3ec42d986be078c0e981ab043e04fc3e787d90faa04242a782d8872b1c94390839b0e3d0dd610f87de842308443958709001e12cc1ba413f8ec21f7c44a813f107d052e39187250e4e1afc390839f0a6204240a54393843e1f921c7cb0f0e110dd6395871f0e1a1c440bc853306e90e3619f82db03a625b424087ae8717087c3f4413f827e009c49e43898fb2087c38f435f86be1d4c25b8770870f) (ReplayFast.packedGroup 6 0xfa4449870480cb000443682890346019418689c280cb0f9c2a9800d005e151c0a6806509820a240008b950cc2154c45a831b10a613d4190834680a712d41c24037867e0ed401b400d825e0034012c12b10b10036006856b025600340298073004a0c545db807d085214c403d801b0e9212f4507407b80fa227423a8429025e039403d407d8a622254412876905120e9425e802a80e701f40a684890251014e21a807300a60092039c12b00020034012856b00e501ee1f0810302c610da039c07b00fe22743ca83e100e6023c00d8749097a0442047c0e508ea05d2039c769097a01ca03fc547029a06c203dc795086a05c41ea8315022100960008b81001b0004012800d025e030c14481408093092c3e64011816e08d2006c011004a0004006404588e610a4064400d886a01ec0228053096a10d40028865085221b403f82b1001a0bec0ec4045886a001424580530f2a0ed415488128023053401280450002023c03e899d0d2e2c945d181ed025601ec12b8531086a274c0088289002e20843f6874913a20f84578882700921762008c4b50a62217440987590fe60cac23d81d10a9e2adc417800d0022219a047c025008a000421a807b011e014e1448052811f0574298881310ba215425a832b00b6216c23d89970cc218e44a88b1b10cd01ee18b886a809f01f40278b91180626fc0474025800204bc01280b9018601ec12587b680f704bc12580910f1901ce298837900570af428a8517162210ea012c045000204bc21a81150056122c002802500e6225403d810d024a1fe4158889c821b003403f889c80f7225441083b50f2a05ec4384073896a0f8408c807b042e2e62012c4b50f4e21744098865065608c401287630c6e18e443684c30eb22834330886709f6008413887f31752049452980a500e60032015c115096a0114000814d030e062441e882100562c943fc854f021a0a9c1cc8bfe821b053403e8ba3164a2674006812b0ff21d844e98011105e225a015c8210056016444b815f113900ae3ca882108820b841f4800f005604ac3b0402b896a202444081d116721d8c5ac864106460cb42e3819b0cba00ac0d78aad0b0a1fe42f4810d0995062625a80010a620f8408c86830ce618f4303835707322ffc3ca41198a2a145c00d811908f609ba0c3c85d10260cac23d876302bb04ac3ac4115808a000409784350f92226c435882b07c20e9408a848b000a05744588187116a0ac403c8803037622343818b4b014e01bc30685ab05b9061e456889b105621ac1d283b510f605ee14782a1130505d61d283e1022224d40b1c517035a18fa08ac89b1056000443583a507c210d407d811102560b92088c531057903ee2a788b5181a200a061c24b0f4d02e612587c8816f155411340918aae0cac58e83a50c5a058a022c33f086a0004097830716160c2401980b7029a02440228b25042a0cc43bb80b904962faa05cc47b155e19840d44091876a1e544bb4045886a0004183833f0066236c58583090a6219cc30386830c7a01141cc89c3057a076c04840b7891600144bc40ad8f6e2e3c3d3407b8a621a0c339863d0c0e0244118807a81230d5c435407b86ae2192038c8df1385011619f8bff006f0c1c3ca803312ed0006600800080670b6c44d82bf105500860fc8261151900060958000803b1c141f2889c800300742b5801d086a0b9400b8021012204bc360853115561bcc000885f0d0618f401980050f1e1e7445540338122008400e8001086a2aac37989e105ca005c09786c10a620da401b847105f21e3c44b887906e22222000caab018627840af82a1086a001455586f305ca150c09786c115f619841b485290a5a02b405c848b000a0b9400b80450402064408a84a705a61de4260800109ea1c0a00ec02115561fc42b8802100e20da42928529006a0cec1ad8033030e007425240718ae200841b4852905ea14142808175041100860488071086a05ec09780210d821b9421a80170ad610d419f80050916044412a88e6804315ac606814d00f602dc0c482fb086a005c372817b025e1b0429886830ce619f42e185cf141a03ec23882ab08f6075415787030f9200840e440fb829a303403d80b7031210d400b817b025e1b0429880fb13c206ca07dc12f0d8230340a6807b016e062417d85310dca10d40bd86850c661a0c31e8017050e2f6c59c80fa836720cc428883f106e0b6c02d4189854a0a04105829d046504460818301036d01c621a817b012204bc0388aab13c21b943608531066e06240888300831320940c4889481f71b1c3b08753033a1d22038c6e5086a05ec09786c101f62aac171853115560cdc339861313c20da41b58349006e0e64238831f00e1040e29881b316061da207dc3af17fd02460958435012203ec2b582e481f70244072c4bd0ee502464f0812f086a024423888590206070407d801708ea2aac1b481b9006e15343b4887707de03920e0c12f10b22784555836908e214c421a8017006e11d40e08189910e212c43b832500b5040e0488435031207143a482ab08ea040a0e2c0fb025e21644f08aab05c60cdc07281b881f720f407d81c081cb14c41ec8b970cfa18b430c86ed06d60e6407241c186e620820dcc81d08f611d444680fb110d062609788590a622aac5e683370cfa1bb430c8aab179a278417180d5014a)))) (q (q (ReplayFast.packedGroup 6 0x2c2b688a702620004005856d115100c62a683ef02a900be1cd83ef0055008e39f84b90f91004e39684b90e11002e009800b037d004e098800b0002208a005c00b0046210c0058013004615ac0ac8966804700c4009c0230026002c2b5872c8047004c0058131004500ae1a6854d0459008e000856b1149004e39781310045002e005815916a6004c005815907c221fc005801315560f640ac8b228027002c0ac8b530056002c0ac802f002600c419587810902056427581e30162216443f8049156e0e9419f854b11a2109403c83b480630564453402f865600ac3c0800b0902056401780138972004a017c4eb0162216455b854d164500ae005802b02b22d4a015c00b09020564275832b00561a7c0f180b110b2004c25c8031091e012419f8aab13c212e427d86610b82011c0174049919a1e42023c0a102ee020c3f8403191ae235455b402f866e0b8c20188d3156d004e009873e8057056409d400b80162d4c005800102622242006c431004a129a005c00b001a0f640298034801b002c11084eb03c61a7c19580010e161c2405887270a6a12e4006802b05621c442a7802f156d00363858535065613ac390839f00b62ec4006833f12d62aac1da400d86561c2c29a8721073e229c02d8bb1001a00be238847703ea1ca2006c4eb001a015c46b84250582123a005c02f0015004623b8010805f0f84098800117962aac4304023800222a2005c02b065604c4005400d8656003455b400b8a8621642758001145a1ef4172876703a2008c606814d0ff6153c0f8855901e22adc2ed84c108e2119c07f800b063a302a011c4eb000a122c55b88e711ae01840118098805713ac2b8402582ee1972007c3ef008d00064f180010ada012a000c00f0096000421a856b038d00860e580e6801f00040f0800e8027088c384400f805e0004009800f0f921c2c010802b0f4e00943db402b80621edc3e489e102ae1eac01583d9155a1ec2015c7c9096a1edc000876d09f619a43198661005609e420d841907320fbc55887b080571f2425a85310ca600ac2b8403180021dfc121854f0eda1f243db84b50a62055c55b84fb07c60f6433087990f6218e458d895108490086007801300621dfc547885700021db43e487b70a6215c4010842500ae1e32018c00f0f6e2a3c42b80010eda1f2425a85310a9e00c2012cbeb0049003e009800f009200045a9824b009e0f645568bb0809f000402c8570809300045a9800f009e01244b38223049612d457d862d0e3e1c442a78147138a035c1ac828b020a1e843e58b06809f003c06a8369133e2cfa007c01300022d4c5478aa907ca013c00788a700b300843c78424801f00044b384b500b20004547800e809f00045a98967009e031c2b8404f80022aa4547804f00b3153c1118710809f00bc11180010e22013c029caab0e45013e1f28531096a1a1431080a7143627844ea404b8002229a024c3e110fd003e007814710fe088c03786be806b1c941f0871e804b00943c6403182ae2ada017c0010d3d00ae0108252804b0a2458e832b0be605ac1634013886a04ec000c12f004a0002006c27b0db90006000856d009500060978001001a018c01a802b00d600bc0098049006201640274031825e00040178063085210d4010856b05ca014c180854d0a2e1adc08d807900d200c4173406b8002024c025405997d211d402c402b809604bc00080350ad600aa032c28701ba0592031c0630d6900d647c803480c708943e04053834a01c423982250d6900d600089d6801b018c000812f006a0034000812f005706940098be9074e0524015854f00a61e9a031c56b0095003647c800c80970004024c12f0dc10036000812f006a0034024807f06de04bc000804f095e2fa42b5804a809f21d43e2404b802614c4339863b0c0e1f3411286b100ea1aaa024c001001a0edc244814d064d00360978001001a00d660686e0805f1d7c355400d825e00045f481a508f605fc25a800d00260524015854f054e1e9a015c22502921aac2a780528027004c112801b8f6e0f843d340138d620f84355400d80020edc2a3814d06ce14b454e4001801a0004097856d00910006006856d001a15bc0068013086a0014027802b000221b401a802f00c6006c0fc8185151a308412e8145021619b201ac86d06360fa43828113166900be21a830700c9004e006856f009e00ac3a7825d0a8e053401a800d005e00040978531086a21b4039801300c6012c17b83d5112619cc303806b0f1a1e943d5406b886a0bdc29883d50ce6181c00d806b00de2edc1b083830692069a00dc43505ee0f545db89c280270034184843500020c1c0a6886d00e614c400d847100fa1a0c31e830b0866004c4de8b468037270c00d82bb10f900ae006856f001a00bc000843505ca21b403d802a80fb006c23d80fa80572edc2988199005501ee000800d00e621b2035c06b0dbd01c63e484730f81013e006856f009e15b40064065886a0014245830900e1013e416806500f600340d18435000a0004097828900fa0ec404b831b13860bdc027852d013d01f614481a310fa0d2c5b4839d00fa273c02986030f92200c0b488ac80fb21f42a9828903460d2c5b487cd100a07c409f8429115d01ee000886c80cb00342b7800d0ada1ea44168001001a21b414481a3086a019417b89c300e7) (q (ReplayFast.packedGroup 6 0x54429f8093003600243c08543002e1f643ef87d500561f842b587e9025a1d0c0178515085a00343f2402f865212dc2a085430fb60d2c29b815701da1b4c2b287cf0a9e307a015c5410a861f6c29f809301b6048a00bc21b018500461428078801714fc049816f00361504291810f00160044311885510de20cc03a828501a20d7443c86090ad617e42bb887b096e11dc0714011801614fc049816f0036150c29b80110fb21f7c3ee87d507de011c3e94011801614fc049802f0022005c03c8065106d005e29f8093002210a421a802f018607bc004878100550046017800b0a82043c0b7801110b6218441883ef0a7e024c2a0853710260e040a389e702020b243098867166e18bc5be886a802300bc005853f0126006c0088079106e0c94147816d08ee15ac4464011805e030c0f7800b0a82043c29f809302de006c00487810a6e148c2a683ef006a211c008803d099e12941648147002d00f6452824b02a9004601e8011029500d6061802f07de07bc0058541021e14fc049816f003600243c08537006a00fc216884d104e02e4055403f87de04cc19a814a806b00bc29f809302de15041da82c5007e01e2017c0c300161504087853f012605bc00d8537006a220441f802f085210b444888970ad60ed41628821067e00cc092402f8a9a07bc56180f8802310a421688a28017002c03c8541018614fc049816f00121e042a18537002215ac017401190be043c00d8477002221c43ef8897051e07bc103401190be043c00887db10f207bc08c401186560044433804f111100be458889b0fd221ec446842d03de04ca005c53f012605bc2a0800b005e0ed4162856b10f62234415889b007f0a3c29183ef028e0b240ae8980805f002c2a080c30a7e024c00487810a8600bc44d87e910f6229444681ef085204cc415402f805e150408780c30a7e024c0b7801b0a8614dc29184cf17760ed400b84a513260b245f38117051e0374470895d130a1f7c01f8890822f1f6c437887303de15340b040dd851e051c4ee88e112ba22143ee803f88920a240f780f8805f030c29f809300121e042a18541006a21543ec885b10c207bc214802b8266005a005c541018614fc049816f00121e042a1800b006a21543ec885b03de00ac43084290266204a015c03510aa216c1f784eb076a204c1c082c50656260401f897c80171504004807d09d6030c29f809302de006c0048781022e05d4005888511220b943b383ef04a200aa005c17500121e0400d816f0a7e024c2a083b5058a05cc0048859001601e43ae8477051e0cac25c81d102f5002e1f7802f001603720b9c53f0a82054416283b502ea024c0b78761104211dc147898303a205cc4b441758012032400d853f0126045c0a88175025a22120bac53f012605bc00d83ef001601e208bc11700f1030e29f809302de006c00487810a821edc3d587a70ad6027c06187bd00e212d406d879902ea1cfc0ca87c5009a1ec442c802e82eb14fc049854100121eac3de80db0f32150c3ba81750f96002429f80930a4605fc318841b020a035c08486d082ff12d42bb830f09ea2a443e240c382a204b42b58009013e150429f809302de006c3c085230e7e008c42c817f04a6030c3e182fe82ff07443d587b70126006c3c083b5058a1e3423b828f065605ee4708ab682eb1dfc0f9854f06960202034c0690fc9015e3ed87e50da60d2c02b4171801203220b7c5410f2905ae25b8bbc82d315341ef865282cb15b40644159825e002439740f381e61942078c0090105026e04d8062801b0f8c19484b9049a03c434184c10b860032085c0790f0609f202dc21f02b2042c02d41638012223a0afc56d0f6d05762b184a482af002410785650d810546004806a829b1e6436880270e7d031616980c5094905262568364828f0fbc4c8834f0a720a3c1cf861c828b11dc03c4143825e027a0a0c56b013d04662168a5d0231043608687bc827f002409dc12d00d504a62a68290824b0a3c4be411f800607da08dc0010da5019623a8064823311dc11a4115800206aa089c0010d6504460008b9c821b00043df410b800220e2001c4db0005040e000873881ff000445040fb896e0542073c3e315f9007e25b801e81cb0b242d240dd897204dc3a4401f8652007a00cc65d0032047a064c0010b99028604f81fb025e028439640c791361c74381408b811600043e740c384d61f2205cc827051e21e205bc07f0ee902c610d80010fc9029e00087568143087c02dc00100b61dd2042c08500c501a658d87dc80c701a4031409f8002222a030c56d003500d600087d70436087c3cf812f0e35006e00080610436006c097821f00690266216823e812f12dc1a0409380022f5400488ae81230fbc1ec868516261884082879a811f14d40c64069825e01a2041c0010d3101fe369806f0fb101f6000862b0f5501c603887bc80f70ad403cc0790f1a0004357407980021f4c097821f0e2d01d603a87870002086c3e84075800204bc389821f0fa101ce000856b0d6501ae0008aba80d3000434a406380021e8a030c7d907c21f7a02dc0090fd5016612684b913450126128816e807f00fc4da400193c60002005c32b0c1d000600081370015000602480010285015e256817c80a7090c125877e809f0fbc307404b8a9a0a5a024c12b0015011e14780aa8017) (ReplayFast.packedGroup 6 0x16602a80db00aa07bc08d804991f203c425c856d03f61b0402c854d009203fc0be405983f612e406488f901e201bc29a801d02d6046405c80ed014a0b2402c80a700ee02c42a5878a80b3009c06580f48027016c009405580ca23e43d386d102b21e0400383ed0f9a0fec08c87b70a9a05cc093404f83f6027a021c73f0ada0542020c7a707ce05645f58011156900e60a38858806f2a3c368800707da01c2006c5350002027c064811b0436036c084800d016a074445d8041117d00d604f84b7014d00be0088180805b03241f7807c805704bc0914023800600043f5821b0e6d000e06a81470ad6000c172835f0ada021c17a802b0ada021c21880c50ad600ba001c1470ad615b400480230f02006c2a6808700720b24001852b095605dc0218035046e00b4005852d12120bcc01b854d00121e0400d86530c5a15ac19f8033159e10541de895504ea255a01bc17301e100b62b584a509c226c40674003828e15b4043804300720b24011800300360004016823b0abe1534049856b00122a8c01b80ae805b00e416482f3005900d644d80590ec100b60a380010012008c3c0856d0036000c0248043009e05dc00580870b4e15343428621014a0f041f68569098200d425081470ad615b400480230f02006c21f847100aa00b2006c7430fd200343ef404f80720b240a3856d010e12a42af82388087051c00488588073051c0048859007100be0178344807300240118781009215b400d854d0d0a188440083c4806f0114445402d8ee200b458240358a9a1a0c2bb867d012615ac00480af0072059c3a186e90fd1000e0a38023006e0124004856d010e21642b5803505ca1e0400d854d0d0618f404a82c91822002c001804280930d34078400380061534342862105060f141f680a5037a034c02782f480870b94057826d008611c4183843c806f051c2b680870ad600d404a8023016605b405c8036806b051c2b680870296298a011c001028e15b4043856b0012008c608853f012a136401a846f11f226f201ac1470202153442c80af006a1cfc04f87b707b22e5c330805f02c2265a01ac0af02ee040401a81110a9a0f6402481d10ef500d60a380da8047051c01180db004615b4000856b011200d4057400d801a1f52044c093028e040400488590ad612f447c808907b20442044c4290a6a1534022867d0fd204a443d402391f20024000856d0f6e15ac01181470126216404387ab02ba09942b089fd011204341ec834f07de060c55182c917ce0a0c47188f10896231a0c1c3d90a9a024c2b58009013e0114057415d828e15b4004856b10b21edc3d5815d108208ea0aec023014a02cc2a683d91436188434280351459035605980d4828f051c0ae80730ae106060b9880882bb224c03140ef818609fa06ec05b0e5e04bc08940b58e86009c3ea40579136264443d400792b6016c06e87b70da2060c0b1810903021dfc077815d0e7e15342a587cd0f8a15ac02b816d013e02d407681d10a5212ac25281c3000e0bc2077c6d10f6e058c39f86c1003a05643cc814d01de16ac2ac87cd0ad6027c0e8818883071edc0b1873f014a060c2a6854b0f9a1f142b5809f03a2015c3cc814d03130ca40c3c047117d015e0b6805683071b4440b809f02bb05643db816102ba1c7206ec81701b906060b1873f02ff1f34114856b02a105ee2b687b70ad6027c1f68119015a2df203cc28f00f105d61cf807882e70e9403c405787a6015a0b7c3d700ad05b616a8056816b02d402b40b38166015a0b5c35500ad02462a6809080970f6402540d98a9e03620b1c1470f9901c6084816a80731e642b5809f00e200e40af4161865601e20aec0790f6e0e645f5839f14da1eaa0acc8170047027c0118153896a04dc05741518f6e055c0a9815082af006c1ec810082a305440ab82991459055e0c98023013e1dfc123854f0f6e194c3308079162a1dba0a9c151182205dc0c9835108e2027c3db80790ede19842e0865c82a3027c0c989cd0efe054c4ca815082a719ac2eb415180021dd2023c56b03ce0024368814d0212011c1a1893a8297121c0a84147825605420a1c06f028307ec0414133814a04e208dc21b0235007600e856d02661c141ef810082670004099814107d22d220a0cb650267016c099812f0da20fa43d341338d7e0fa438f412d9562015a00ec01d0012215c000821b01920f94369412582121b1a091c05b0e21047606d873e82330ffc02b407380ca01ca08bc05b0e3d043e10d87ce821b2dec02b40b1816222ca036c06d00f102c600480b10f89042e25c80da82070d4c02b405983a2016203bc07700ad0406555805681f30b24076c3cf00ad038e5ab805681bb050c39640db80022a5206bc1fb0ada044a068c1fb0225030e1ce807881770e640ce8078815f02bc45440b991fa015a057c009021902ae2988152811b22d404688b280eb2544452406580b6056202fc47b00f1015e0b1810280ab0bfc04f404f80be2c7a026c2050f09011e02e811c807f060c580819e807b042c3db4035836a2d12017cbdf01a500ae05780b305ea035c1798bdf17a601540c08263031e14ac05d400b8ada002a00bc0090281002e00b800b005601341dd80c302de006c00487810a861f6403481230a7e024c216854b0a82150c3ed834b0a6e12b402b85650b1e1f3a015c00b0186))) (q (ReplayFast.packedGroup 6 0x742a586730856004c075801702ea000400cc56b0fd201b436940178012008c547801d0ad614c444d87df0446006c39240138dda001a008c00d000e008c0c2801106d10036003800d00260ecc057856b05ca000c011873d000e040c298801d00122a3c1a488f9005a0a0a009c36b000d00462968c21041900361b4800780e6028400380d10022006400e8007023614d400684930002000c10d80690a9a02a42e7824b0ab201fc039808b03fa07b40098185003e179c0884013801a124c0008003000e086c034801900fe004c008801d03f615341a6824b019a0094061807c80270504003c0490032001c368812f0229001e032824f0a66003400880270f9a000c00b800702d2004a003c0190a66058c02a87ab06961cfc00383ed0bca18445b78001004202da013c5330032001c1f680550f56256c3db80ad0535003600c801d002202c42a580dd00122a3c00687a700aa1eac07780dd01620064004800d0da22a3c3d3878102c601543d5834b0e7e001c1f6801d029218442f28001016e005c5b780218186013200bc0090212057a006c0dd0012020c06e801900121e04058854b002200341a5834d0ada005c08d807d022204cc05c40178032005a006c019002e003200dc26103f202c4606809303d60262006c0dd00120044058854b0032007454780cd0ada003200cc00100460064039801b01ae15c200cc01b00e61dec00d853503f600e400880210a9e018434185c3004e006c00880610162086c00c81771002232a00cc54f03f600e429a86830b86194c3308c110126011405781370e86051400c4027804e02bc09b821b05661d0a013c01b00c207ec01c805f0f1d0086087801b8036008c015877e80370194010895b003500863ba825900721e042a780110cfa036450680a5132a05dc01380d3033e041401040278e7e05fc2b680dc802f01bc08d401181ba004400b401f8ada00fa009c16d05e500460a9810b09d605640978012801b002407f4003801a00ec00480030452014c00b807711f200443d5810102ea0ca4018812107de0d3c4ed850d01622df4164862f012a184c049807906f5004601d840f0ad60cfc00b807706520f8c00688f90012000c11480530a9e00d429a808f01ce19843108011003e13e4238814500be130404980af0a7e10bc2328467137a2a8c0588b9f004e04ec166899112c605e43ad402791f226f408182cf01d9004600480030452014c01d854f00ee14d400688f9002e01f40ba827b020d003600480030452014c01a854f0076103c3c0801b0d0a18cc00b800d0f321e9c020802f00220d240bd80f90b49003600180090f0200d411480530076103c00d80170ad600cc00680b1014e020c2a7867d141a19cc30386830bf200bc0b98011020e055404e85a505da29fc55a80e100a20fb416482cb07ea0d24312816f0b0e02940338028801b002405380090f0200ec00b80030452014c2a7800d0862020c09d801101ca0dda006c03b081e15ac019833f0012000c11480530a9e1e0400b80af060e017c4bc85a5029e122a005c54f03e20202001c0090ada032400b800b011a00d4004800300461b0400e803d0d06170c01b807701b6046c013800c807b02340118003001214d401e86d0806f15ac004809f006e1e6201ec40f017a15ac00485350e7e027c0a6803d03a2011c45e403b80120592006c1d10335002e00480890ada008c001856b0012002c39f809f029a1edc01e81d1030d002e2b680090192008c08d800301b6005c03b800b015e009c2a580b10a2a15440e880c1007617145ad85fb029e03d2005c54b016215b401180030ad600240064003800602c4005804b000223e4004801700fa00240b18147049614d401a801d0a962d24342862104361f5402782cd132215b4088404f801215b4064813900e202941f680e28097002c05888f9028e00240b1824b003a14d42a580350ad61a14310863300ee15b4027804b00f9013e47c8703113602ec09682cd00ad012e0a3800902c6092c01a801d0a9614d434280770ada18840258101059a0d3c4c8821d017e1bd2025c1470012058c1258035003a152c29a86850c6601dc2b680c90652037c025805c801700040a3800902c6092c29a8035003a02c42a5809b0ada1a14305800b0ad601dc0b880591706013c5b28abf1692086c3f487db012e05ac08c8390809f051c004804f02c501662a581470ada05c40048163049614d400e86850c1616a402c8143023501660a3800902c62d9455f821b0da61f6c16e816b0232016204dc56d006a01dc0b8800902c6092c017808280ef00240534003811a15b400182a3027e02bc00b8b5b00ed023600480898efe021e000810e80ef02bc00481630496007401a856b013e029c06481a103960a5407d40358ad6002401a405d82062a1a02cc0a502dd00fe000803f00b20684079865101fa026a01fc059030a065c4d5823d093e068401f805d01362b1c56c85710762028a01fc1a1007e04ac0f44059828e01dc05783d500b218ec089812f011a1cba03bc1350225016600e88b501561c12027c21b016d0096011802480931e9c0978116804b0154012856b01a10096012804f00a90096000802501a20152012c05503f61b0429a801d11f215b402c80b70e861b4c3ef84b9009204240e8851903da062c34180f7014a170c12b80250481) (q (ReplayFast.packedGroup 3 0xc0a000c0130a7e001c001856b11f20004074800f0162047c21984d902b5003e2b68009001a014c0578531095e003c06481750121003e08080068003003400388f900020cf4058836f0ada0024064800d002e15ac172801d0012014c057853102ea003c02f81610dc60494567400f815e14c400e8009001a014c2b582e50d0618f4441807500f6031a000c0030ad602bc2b68001096a0bdc44d813d012a05d4164800f02d900060578009001a15b429881630002044410d81750f9e153c00c40178ad60024021400d80c60034009c0090023001c47c807c801b00342b5801f004600240b1801101620bdc0578531151e) (ReplayFast.packedGroup 2 0x194000813100d5000606e856b0002122c002800b000e000c47c82a10126002402d808500fa01e40c982e1127e0054487400b801a005c043856b0012027c00680170002024c05780090ad600440028053023a153c003800b00c60d245bb811102ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21341 : (runProg 6 (evenMask 217) (s21341,get4 s21341 0) p21341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6693 := (m.poolC false [43, 51] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h32 h60 h63 h64 h66 h69 h82 h94 h96 h97 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s21341 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5583 u63 63),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1341,Z2441,Z3696⟩,⟨⟨(R (R Z541 u67 67) u73 73),(R (R Z5821 u60 60) u124 124),(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,(R u1 Z1672 1),Z2685,Z3875⟩,⟨⟨(R u71 Z751 71),(R Z6764 u68 68),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1990 7),(R u128 Z2912 128),(R Z5053 u63 63)⟩,⟨⟨Z1051,Z7827,Z1051,Z1051⟩,Z2217,Z3357,(R Z5339 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5691 u60 60) u100 100) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u32 (R u28 Z1400 28) 32),Z2489,Z3739⟩,⟨⟨(R (R (R Z596 u68 68) u74 74) u92 92),Z5857,(R (R (R Z596 u68 68) u74 74) u92 92),(R (R (R Z596 u68 68) u74 74) u92 92)⟩,(R (R (R Z1815 u67 67) u97 97) u100 100),Z2758,(R (R Z4824 u60 60) u124 124)⟩,⟨⟨(R Z810 u96 96),(R (R Z6892 u70 70) u74 74),(R Z810 u96 96),(R Z810 u96 96)⟩,Z2030,(R u57 Z2948 57),(R (R Z5163 u60 60) u124 124)⟩,⟨Z1129,Z2249,Z3451,Z5376⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5737 u63 63),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1499 u125 125),Z2613,Z3783⟩,⟨⟨Z654,Z6305,Z654,Z654⟩,Z1837,Z2825,Z4921⟩,⟨⟨Z938,(R Z7038 u74 74),Z938,Z938⟩,(R Z2079 u100 100),(R u121 Z3056 121),(R Z5207 u63 63)⟩,⟨(R u71 Z1169 71),Z2318,Z3528,(R (R Z5410 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 Z370 71),(R (R Z5777 u60 60) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1592,Z2658,Z3827⟩,⟨⟨(R u7 Z714 7),Z6639,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1924,Z2866,Z5002⟩,⟨⟨(R u28 Z978 28),Z7639,(R u28 Z978 28),(R u28 Z978 28)⟩,Z2161,(R u128 Z3247 128),(R (R Z5296 u60 60) u124 124)⟩,⟨(R Z1229 u96 96),(R u62 Z2360 62),Z3613,(R (R Z5497 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5656 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1358,Z2451,Z3712⟩,⟨⟨Z551,(R (R Z5833 u60 60) u124 124),Z551,Z551⟩,Z1726,Z2699,Z3879⟩,⟨⟨(R u32 Z774 32),(R (R Z6861 u68 68) u98 98),(R u32 Z774 32),(R u32 Z774 32)⟩,(R u7 Z1996 7),Z2923,(R (R Z5071 u60 60) u124 124)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2224,Z3375,(R Z5356 u100 100)⟩⟩,⟨⟨⟨(R Z268 u2 2),(R (R Z5704 u63 63) u100 100),(R Z268 u2 2),(R Z268 u2 2)⟩,Z1447,(R u57 Z2509 57),Z3756⟩,⟨⟨Z615,(R (R (R Z5862 u60 60) u63 63) u124 124),Z615,Z615⟩,Z1821,(R (R Z2769 u118 118) u125 125),Z4862⟩,⟨⟨(R u82 Z901 82),(R (R Z6896 u70 70) u74 74),(R u82 Z901 82),(R u82 Z901 82)⟩,Z2044,(R u121 Z2961 121),(R (R Z5185 u60 60) u124 124)⟩,⟨(R u7 Z1139 7),Z2257,Z3456,(R Z5381 u63 63)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5744,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u62 Z1510 62),Z2626,Z3799⟩,⟨⟨Z676,Z6497,Z676,Z676⟩,Z1871,(R Z2850 u63 63),Z4942⟩,⟨⟨Z943,(R Z7075 u74 74),Z943,Z943⟩,Z2083,(R u121 Z3060 121),(R (R (R Z5256 u60 60) u100 100) u124 124)⟩,⟨(R u71 Z1175 71),Z2334,Z3545,(R (R Z5415 u60 60) u124 124)⟩⟩,⟨⟨⟨Z452,(R Z5785 u63 63),Z452,Z452⟩,Z1598,Z2662,Z3831⟩,⟨⟨(R u7 Z722 7),Z6693,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1945,Z2876,Z5014⟩,⟨⟨Z989,Z7714,Z989,Z989⟩,(R (R (R (R Z2187 u74 74) u98 98) u110 110) u122 122),(R Z3263 u125 125),(R (R Z5305 u60 60) u124 124)⟩,⟨(R Z1233 u96 96),(R u62 Z2367 62),Z3620,(R (R Z5506 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5666 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1389 u92 92),Z2459,Z3718⟩,⟨⟨(R u28 Z560 28),(R (R Z5841 u60 60) u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,Z1787,(R (R Z2718 u100 100) u124 124),(R (R Z4749 u60 60) u124 124)⟩,⟨⟨Z795,(R Z6876 u68 68),Z795,Z795⟩,(R u71 Z2012 71),(R u57 Z2936 57),(R (R Z5113 u60 60) u124 124)⟩,⟨(R (R Z1075 u69 69) u81 81),Z2236,Z3388,Z5365⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5715 u60 60) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1472,(R u121 Z2538 121),Z3761⟩,⟨⟨Z629,(R (R Z5869 u60 60) u124 124),Z629,Z629⟩,Z1827,(R u62 Z2780 62),(R (R Z4887 u60 60) u124 124)⟩,⟨⟨(R u82 (R u66 Z906 66) 82),(R (R Z6900 u70 70) u74 74),(R u82 (R u66 Z906 66) 82),(R u82 (R u66 Z906 66) 82)⟩,Z2053,(R u62 (R u57 Z2970 57) 62),Z5194⟩,⟨(R u7 Z1146 7),Z2275,Z3500,(R (R Z5395 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5750 u60 60) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u62 Z1518 62),Z2642,Z3806⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z6519,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,Z1899,Z2854,(R (R Z4950 u60 60) u124 124)⟩,⟨⟨(R (R Z964 u67 67) u81 81),Z7300,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,(R u121 Z2112 121),(R u62 Z3183 62),Z5265⟩,⟨(R u32 Z1197 32),(R (R Z2344 u110 110) u125 125),Z3570,(R Z5445 u100 100)⟩⟩,⟨⟨⟨Z493,(R (R Z5800 u60 60) u124 124),Z493,Z493⟩,(R u32 (R u28 Z1611 28) 32),Z2666,Z3840⟩,⟨⟨(R u71 Z736 71),Z6705,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R (R Z1974 u70 70) u110 110) u118 118),Z2888,Z5029⟩,⟨⟨Z1003,(R Z7798 u98 98),Z1003,Z1003⟩,Z2196,(R u128 (R (R Z3315 u96 96) u124 124) 128),(R (R Z5310 u60 60) u124 124)⟩,⟨(R u57 Z1242 57),(R Z2425 u63 63),Z3651,Z5545⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),(R (R (R Z5678 u60 60) u100 100) u124 124),(R Z164 u2 2),(R Z164 u2 2)⟩,Z1393,(R Z2478 u64 64),Z3733⟩,⟨⟨Z579,(R Z5849 u63 63),Z579,Z579⟩,Z1791,Z2741,(R Z4787 u100 100)⟩,⟨⟨(R Z805 u96 96),(R (R Z6886 u70 70) u74 74),(R Z805 u96 96),(R Z805 u96 96)⟩,(R u71 Z2019 71),(R u57 Z2944 57),(R (R Z5146 u60 60) u124 124)⟩,⟨(R Z1101 u18 18),Z2242,Z3427,(R (R Z5371 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z5731 u63 63),(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1495 u94 94) u125 125),(R Z2582 u18 18),Z3776⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R (R Z6031 u70 70) u74 74),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1833,(R u62 Z2787 62),(R (R Z4901 u60 60) u124 124)⟩,⟨⟨(R u82 (R u66 Z910 66) 82),(R Z6939 u70 70),(R u82 (R u66 Z910 66) 82),(R u82 (R u66 Z910 66) 82)⟩,Z2071,(R u57 Z3032 57),Z5201⟩,⟨(R u71 Z1161 71),(R (R Z2294 u100 100) u124 124),Z3506,Z5404⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5764,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u32 Z1554 32),Z2649,Z3823⟩,⟨⟨Z705,Z6587,Z705,Z705⟩,(R (R Z1919 u69 69) u97 97),Z2862,(R (R Z4977 u60 60) u124 124)⟩,⟨⟨Z970,Z7432,Z970,Z970⟩,Z2151,(R (R u62 Z3194 62) u64 64),(R (R Z5275 u60 60) u124 124)⟩,⟨Z1212,(R u62 Z2351 62),Z3595,(R (R Z5471 u60 60) u124 124)⟩⟩,⟨⟨⟨Z519,(R (R Z5812 u60 60) u124 124),Z519,Z519⟩,(R u32 (R u28 Z1618 28) 32),Z2673,Z3866⟩,⟨⟨(R u71 Z745 71),(R (R Z6732 u68 68) u74 74),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1981 7),(R Z2902 u64 64),(R (R Z5045 u60 60) u124 124)⟩,⟨⟨Z1032,(R Z7810 u98 98),Z1032,Z1032⟩,Z2207,Z3341,Z5330⟩,⟨(R u121 Z1274 121),Z2429,Z3675,(R (R Z5570 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5584 u60 60) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u28 Z1346 28),Z2448,Z3707⟩,⟨⟨(R (R Z545 u67 67) u73 73),(R Z5822 u63 63),(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,(R u1 Z1674 1),Z2689,Z3876⟩,⟨⟨Z754,(R (R Z6856 u68 68) u98 98),Z754,Z754⟩,(R u7 Z1992 7),Z2914,(R (R Z5054 u60 60) u124 124)⟩,⟨⟨Z1053,Z7828,Z1053,Z1053⟩,Z2220,Z3359,(R Z5352 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5696 u60 60) u100 100) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u32 (R u28 Z1405 28) 32),Z2498,Z3750⟩,⟨⟨(R (R (R Z598 u68 68) u74 74) u92 92),(R (R Z5858 u60 60) u124 124),(R (R (R Z598 u68 68) u74 74) u92 92),(R (R (R Z598 u68 68) u74 74) u92 92)⟩,(R (R Z1817 u67 67) u97 97),Z2761,(R Z4840 u100 100)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z6893 u70 70) u74 74) u98 98),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2036,(R u121 Z2955 121),(R (R Z5170 u60 60) u124 124)⟩,⟨(R u7 Z1132 7),Z2251,Z3452,Z5378⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5739,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u62 (R u32 Z1504 32) 62),Z2619,Z3784⟩,⟨⟨Z657,Z6307,Z657,Z657⟩,Z1838,Z2826,Z4923⟩,⟨⟨Z940,(R (R Z7060 u74 74) u98 98),Z940,Z940⟩,Z2080,(R u121 Z3057 121),(R (R Z5220 u60 60) u124 124)⟩,⟨(R u71 Z1171 71),Z2319,Z3531,Z5412⟩⟩,⟨⟨⟨(R (R Z386 u68 68) u70 70),(R Z5778 u63 63),(R (R Z386 u68 68) u70 70),(R (R Z386 u68 68) u70 70)⟩,Z1594,Z2659,Z3828⟩,⟨⟨(R u7 Z716 7),Z6641,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1925,Z2868,Z5005⟩,⟨⟨Z980,Z7673,Z980,Z980⟩,Z2162,Z3254,Z5299⟩,⟨(R Z1230 u96 96),(R u62 Z2362 62),Z3614,(R (R Z5501 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5660 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1378,Z2452,Z3713⟩,⟨⟨(R u28 Z552 28),(R Z5834 u63 63),(R u28 Z552 28),(R u28 Z552 28)⟩,Z1729,(R (R Z2713 u100 100) u124 124),Z3881⟩,⟨⟨(R u32 Z777 32),(R Z6864 u68 68),(R u32 Z777 32),(R u32 Z777 32)⟩,(R u7 Z1997 7),(R Z2927 u118 118),(R (R Z5086 u60 60) u124 124)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2226,Z3382,(R Z5359 u100 100)⟩⟩,⟨⟨⟨(R Z269 u2 2),(R (R (R Z5705 u60 60) u100 100) u124 124),(R Z269 u2 2),(R Z269 u2 2)⟩,Z1461,(R u57 Z2512 57),Z3758⟩,⟨⟨Z620,(R (R Z5864 u60 60) u124 124),Z620,Z620⟩,Z1822,(R (R Z2770 u118 118) u125 125),(R (R Z4866 u60 60) u124 124)⟩,⟨⟨(R u82 (R u66 Z902 66) 82),(R (R Z6897 u70 70) u74 74),(R u82 (R u66 Z902 66) 82),(R u82 (R u66 Z902 66) 82)⟩,Z2047,(R u121 Z2962 121),(R (R Z5188 u60 60) u124 124)⟩,⟨(R u7 Z1141 7),Z2260,Z3458,(R (R Z5388 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5745 u60 60) u124 124),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u62 (R u32 Z1513 32) 62),Z2632,Z3801⟩,⟨⟨Z677,Z6513,Z677,Z677⟩,Z1874,(R Z2851 u63 63),Z4945⟩,⟨⟨Z948,(R Z7158 u74 74),Z948,Z948⟩,(R u57 Z2086 57),(R u62 (R u57 Z3129 57) 62),Z5261⟩,⟨Z1182,Z2336,Z3550,(R Z5416 u63 63)⟩⟩,⟨⟨⟨Z453,(R (R Z5786 u60 60) u124 124),Z453,Z453⟩,(R Z1600 u96 96),Z2663,Z3833⟩,⟨⟨(R u7 Z723 7),Z6695,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1948,Z2878,Z5015⟩,⟨⟨(R u28 Z990 28),Z7723,(R u28 Z990 28),(R u28 Z990 28)⟩,(R (R (R (R Z2188 u74 74) u98 98) u110 110) u122 122),(R u128 (R u126 Z3292 126) 128),Z5307⟩,⟨(R Z1234 u96 96),(R u62 Z2368 62),Z3642,(R (R (R Z5508 u60 60) u63 63) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5670 u60 60) u100 100) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1390 u92 92),Z2463,Z3719⟩,⟨⟨(R u28 Z563 28),(R Z5842 u63 63),(R u28 Z563 28),(R u28 Z563 28)⟩,Z1788,Z2719,(R Z4756 u100 100)⟩,⟨⟨Z797,(R Z6879 u68 68),Z797,Z797⟩,(R u71 Z2013 71),(R u57 Z2939 57),(R Z5129 u100 100)⟩,⟨Z1076,Z2238,Z3390,Z5366⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5723 u60 60) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1484,(R u121 Z2544 121),Z3762⟩,⟨⟨Z635,(R (R (R Z5871 u60 60) u63 63) u124 124),Z635,Z635⟩,Z1828,(R u62 Z2781 62),(R (R Z4892 u60 60) u124 124)⟩,⟨⟨(R u82 (R u66 Z907 66) 82),(R (R Z6924 u70 70) u98 98),(R u82 (R u66 Z907 66) 82),(R u82 (R u66 Z907 66) 82)⟩,Z2055,(R u62 (R u57 Z2971 57) 62),(R Z5196 u100 100)⟩,⟨(R u7 Z1148 7),Z2281,Z3501,Z5397⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R (R Z5752 u60 60) u63 63) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u62 Z1519 62),Z2643,Z3818⟩,⟨⟨(R (R (R Z702 u70 70) u94 94) u110 110),Z6521,(R (R (R Z702 u70 70) u94 94) u110 110),(R (R (R Z702 u70 70) u94 94) u110 110)⟩,Z1900,Z2855,(R (R Z4964 u60 60) u124 124)⟩,⟨⟨(R (R Z966 u67 67) u81 81),Z7305,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,(R u121 Z2115 121),(R u62 Z3191 62),(R (R Z5266 u60 60) u124 124)⟩,⟨(R u32 Z1200 32),(R (R Z2345 u110 110) u125 125),Z3589,(R (R (R Z5452 u60 60) u100 100) u124 124)⟩⟩,⟨⟨⟨Z514,(R (R Z5805 u60 60) u124 124),Z514,Z514⟩,(R u32 (R u28 Z1612 28) 32),Z2667,Z3841⟩,⟨⟨(R u71 Z739 71),(R (R (R Z6713 u68 68) u70 70) u74 74),(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R (R (R Z1975 u70 70) u98 98) u110 110) u118 118),Z2897,(R (R Z5034 u60 60) u124 124)⟩,⟨⟨(R u82 Z1009 82),(R Z7799 u98 98),(R u82 Z1009 82),(R u82 Z1009 82)⟩,Z2198,Z3318,(R (R (R Z5312 u60 60) u63 63) u124 124)⟩,⟨(R u57 Z1248 57),(R Z2426 u63 63),Z3653,(R (R Z5549 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),(R Z5680 u100 100),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u32 (R u28 Z1395 28) 32),(R Z2480 u64 64),Z3735⟩,⟨⟨(R (R (R Z593 u68 68) u74 74) u92 92),(R (R Z5850 u60 60) u124 124),(R (R (R Z593 u68 68) u74 74) u92 92),(R (R (R Z593 u68 68) u74 74) u92 92)⟩,Z1808,Z2743,Z4793⟩,⟨⟨(R Z807 u96 96),(R (R Z6888 u70 70) u74 74),(R Z807 u96 96),(R Z807 u96 96)⟩,(R u71 Z2021 71),(R u57 Z2945 57),Z5150⟩,⟨(R Z1102 u18 18),Z2243,Z3428,(R Z5372 u63 63)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5732,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1496 u94 94) u125 125),(R Z2585 u18 18),Z3778⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R Z6043 u70 70),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1834,(R u62 Z2789 62),(R (R (R Z4903 u60 60) u63 63) u124 124)⟩,⟨⟨(R u82 (R Z912 u81 81) 82),(R Z6941 u70 70),(R u82 (R Z912 u81 81) 82),(R u82 (R Z912 u81 81) 82)⟩,Z2072,(R u57 Z3033 57),Z5204⟩,⟨(R u71 Z1163 71),Z2295,Z3519,Z5405⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z5766 u60 60) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1579 u63 63),Z2652,Z3824⟩,⟨⟨(R u7 Z707 7),(R Z6611 u98 98),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1920 u69 69) u97 97),Z2863,(R Z4995 u100 100)⟩,⟨⟨(R u28 Z975 28),(R Z7466 u98 98),(R u28 Z975 28),(R u28 Z975 28)⟩,Z2154,(R u128 Z3242 128),(R (R Z5283 u60 60) u124 124)⟩,⟨Z1215,(R u62 Z2354 62),Z3596,(R (R Z5479 u60 60) u124 124)⟩⟩,⟨⟨⟨Z525,(R (R Z5814 u60 60) u124 124),Z525,Z525⟩,(R u32 (R u28 Z1623 28) 32),Z2678,Z3868⟩,⟨⟨(R u71 Z746 71),(R (R Z6733 u68 68) u74 74),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1984 7),(R Z2904 u64 64),(R Z5046 u63 63)⟩,⟨⟨Z1044,(R Z7813 u98 98),Z1044,Z1044⟩,Z2210,Z3351,Z5336⟩,⟨Z1288,Z2433,Z3677,(R (R Z5575 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5586 u60 60) u63 63) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u28 Z1347 28),Z2449,Z3708⟩,⟨⟨Z546,(R (R Z5826 u60 60) u124 124),Z546,Z546⟩,Z1723,(R Z2691 u60 60),Z3877⟩,⟨⟨Z758,(R (R Z6858 u68 68) u98 98),Z758,Z758⟩,(R u7 Z1993 7),(R u128 Z2921 128),(R (R (R Z5056 u60 60) u63 63) u124 124)⟩,⟨⟨Z1058,Z7829,Z1058,Z1058⟩,Z2222,Z3372,(R Z5353 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5700 u60 60) u100 100) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u32 (R u28 Z1406 28) 32),(R u128 Z2500 128),Z3752⟩,⟨⟨Z599,(R (R Z5860 u60 60) u124 124),Z599,Z599⟩,Z1819,(R (R Z2766 u118 118) u125 125),(R (R (R Z4847 u60 60) u100 100) u124 124)⟩,⟨⟨(R u1 Z825 1),(R (R Z6894 u70 70) u74 74),(R u1 Z825 1),(R u1 Z825 1)⟩,Z2041,(R u121 Z2956 121),(R (R Z5176 u60 60) u124 124)⟩,⟨(R u7 Z1135 7),Z2253,Z3454,Z5379⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5740,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u62 Z1507 62),Z2620,Z3787⟩,⟨⟨Z663,Z6343,Z663,Z663⟩,Z1839,Z2848,Z4934⟩,⟨⟨Z941,(R Z7061 u74 74),Z941,Z941⟩,(R Z2081 u100 100),(R u121 Z3058 121),(R (R Z5233 u60 60) u124 124)⟩,⟨(R u71 Z1172 71),Z2320,Z3533,(R (R Z5413 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R Z5781 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1595,Z2660,Z3829⟩,⟨⟨(R u7 Z719 7),Z6675,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1931,Z2869,(R (R Z5010 u60 60) u124 124)⟩,⟨⟨(R u28 Z987 28),Z7683,(R u28 Z987 28),(R u28 Z987 28)⟩,(R (R (R Z2183 u98 98) u110 110) u122 122),Z3256,Z5300⟩,⟨Z1231,(R u62 Z2364 62),Z3615,(R (R Z5504 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5661 u60 60) u100 100) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1384,Z2453,Z3715⟩,⟨⟨(R u28 Z554 28),(R (R Z5835 u60 60) u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,Z1765,(R Z2714 u124 124),(R Z4187 u63 63)⟩,⟨⟨Z780,(R Z6865 u68 68),Z780,Z780⟩,(R u71 Z2007 71),(R u57 Z2933 57),(R (R Z5100 u60 60) u124 124)⟩,⟨(R Z1073 u69 69),Z2230,Z3385,(R (R (R Z5361 u60 60) u100 100) u124 124)⟩⟩,⟨⟨⟨(R Z270 u2 2),(R (R (R (R Z5707 u60 60) u63 63) u100 100) u124 124),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1469,(R u57 Z2518 57),Z3759⟩,⟨⟨Z625,(R (R Z5866 u60 60) u124 124),Z625,Z625⟩,Z1824,(R u62 Z2774 62),(R (R Z4874 u60 60) u124 124)⟩,⟨⟨(R u82 Z903 82),(R (R Z6898 u70 70) u74 74),(R u82 Z903 82),(R u82 Z903 82)⟩,Z2049,(R u121 Z2963 121),(R (R Z5190 u60 60) u124 124)⟩,⟨(R u7 Z1143 7),Z2264,Z3472,Z5390⟩⟩,⟨⟨⟨Z334,(R (R Z5748 u60 60) u124 124),Z334,Z334⟩,(R u62 (R u32 Z1515 32) 62),Z2634,Z3803⟩,⟨⟨Z678,Z6515,Z678,Z678⟩,Z1879,Z2852,Z4946⟩,⟨⟨Z952,(R Z7168 u74 74),Z952,Z952⟩,(R u57 Z2089 57),(R u62 (R u57 Z3130 57) 62),Z5262⟩,⟨(R u32 Z1193 32),Z2339,Z3563,(R (R (R Z5417 u60 60) u63 63) u124 124)⟩⟩,⟨⟨⟨Z456,(R (R (R Z5788 u60 60) u63 63) u124 124),Z456,Z456⟩,(R Z1603 u96 96),Z2664,Z3837⟩,⟨⟨(R u7 Z725 7),Z6699,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1950,Z2884,(R (R Z5019 u60 60) u124 124)⟩,⟨⟨(R u82 Z997 82),Z7725,(R u82 Z997 82),(R u82 Z997 82)⟩,Z2189,(R u128 (R u126 Z3293 126) 128),(R (R Z5308 u60 60) u124 124)⟩,⟨Z1235,Z2401,Z3645,(R (R (R Z5530 u60 60) u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R Z162 u2 2),(R Z5673 u100 100),(R Z162 u2 2),(R Z162 u2 2)⟩,(R Z1391 u92 92),(R Z2475 u64 64),Z3722⟩,⟨⟨Z564,(R (R Z5845 u60 60) u124 124),Z564,Z564⟩,Z1789,Z2735,(R (R Z4766 u60 60) u124 124)⟩,⟨⟨Z799,(R (R Z6884 u70 70) u74 74),Z799,Z799⟩,(R u71 Z2016 71),(R u57 Z2942 57),(R Z5135 u100 100)⟩,⟨Z1078,Z2239,Z3422,Z5369⟩⟩,⟨⟨⟨(R u7 Z308 7),Z5725,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1487,Z2560,Z3763⟩,⟨⟨Z641,(R (R (R Z5872 u60 60) u63 63) u124 124),Z641,Z641⟩,Z1830,(R u62 Z2783 62),(R (R Z4896 u60 60) u124 124)⟩,⟨⟨(R u82 Z908 82),(R Z6925 u70 70),(R u82 Z908 82),(R u82 Z908 82)⟩,Z2058,(R u62 (R u57 Z2972 57) 62),Z5197⟩,⟨(R u7 Z1149 7),(R (R Z2289 u100 100) u124 124),Z3503,Z5399⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5759 u60 60) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u62 Z1520 62),Z2645,Z3821⟩,⟨⟨(R (R (R (R Z703 u70 70) u74 74) u94 94) u110 110),Z6525,(R (R (R (R Z703 u70 70) u74 74) u94 94) u110 110),(R (R (R (R Z703 u70 70) u74 74) u94 94) u110 110)⟩,Z1905,Z2856,(R Z4967 u100 100)⟩,⟨⟨(R (R Z967 u67 67) u81 81),Z7348,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,(R u121 Z2121 121),(R u62 Z3192 62),(R Z5267 u63 63)⟩,⟨Z1205,(R (R Z2346 u110 110) u125 125),Z3591,(R (R Z5462 u60 60) u124 124)⟩⟩,⟨⟨⟨Z515,(R Z5806 u63 63),Z515,Z515⟩,(R u32 Z1614 32),Z2669,Z3854⟩,⟨⟨(R u71 Z740 71),(R (R Z6715 u68 68) u70 70),(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R (R (R Z1976 u70 70) u98 98) u110 110) u118 118),(R Z2899 u64 64),(R (R Z5040 u60 60) u124 124)⟩,⟨⟨(R (R Z1021 u68 68) u92 92),(R Z7801 u98 98),(R (R Z1021 u68 68) u92 92),(R (R Z1021 u68 68) u92 92)⟩,Z2200,Z3326,(R (R Z5325 u60 60) u124 124)⟩,⟨(R u121 Z1265 121),(R Z2427 u63 63),Z3658,(R (R Z5557 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨Z166,(R (R (R Z5685 u60 60) u100 100) u124 124),Z166,Z166⟩,(R u28 Z1397 28),Z2485,Z3737⟩,⟨⟨(R (R Z594 u68 68) u74 74),(R (R (R Z5852 u60 60) u63 63) u124 124),(R (R Z594 u68 68) u74 74),(R (R Z594 u68 68) u74 74)⟩,(R (R (R Z1813 u67 67) u97 97) u100 100),Z2744,(R (R Z4797 u60 60) u124 124)⟩,⟨⟨(R Z808 u96 96),(R (R Z6889 u70 70) u74 74),(R Z808 u96 96),(R Z808 u96 96)⟩,(R u71 Z2022 71),(R u57 Z2946 57),Z5151⟩,⟨(R u82 Z1103 82),Z2244,Z3430,Z5374⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5734,(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R Z1497 u94 94) u125 125),(R Z2586 u18 18),Z3780⟩,⟨⟨Z652,(R Z6057 u70 70),Z652,Z652⟩,Z1835,(R u62 Z2790 62),Z4917⟩,⟨⟨Z917,(R Z6960 u70 70),Z917,Z917⟩,Z2076,(R u57 Z3034 57),Z5205⟩,⟨(R u71 Z1165 71),Z2310,Z3524,(R (R Z5406 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 Z368 71),(R (R Z5772 u60 60) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1590,Z2655,Z3825⟩,⟨⟨(R u7 Z710 7),(R Z6615 u98 98),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1922 u69 69) u97 97),Z2864,(R Z4998 u100 100)⟩,⟨⟨Z976,Z7614,Z976,Z976⟩,Z2157,(R u128 Z3245 128),(R (R Z5290 u60 60) u124 124)⟩,⟨Z1220,(R u62 Z2356 62),Z3609,(R (R Z5486 u60 60) u124 124)⟩⟩,⟨⟨⟨Z529,(R (R (R Z5816 u60 60) u63 63) u124 124),Z529,Z529⟩,(R (R u32 Z1630 32) u64 64),Z2679,Z3873⟩,⟨⟨(R u71 Z748 71),(R (R Z6744 u68 68) u74 74),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1986 7),(R u128 Z2909 128),(R (R Z5049 u60 60) u124 124)⟩,⟨⟨Z1046,Z7823,Z1046,Z1046⟩,Z2211,Z3353,Z5337⟩,⟨(R Z1313 u18 18),Z2438,Z3689,(R (R Z5579 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5653 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u28 Z1349 28),Z2450,Z3710⟩,⟨⟨(R u28 Z549 28),(R (R Z5830 u60 60) u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,Z1724,Z2696,Z3878⟩,⟨⟨(R u32 Z770 32),(R (R Z6859 u68 68) u98 98),(R u32 Z770 32),(R u32 Z770 32)⟩,(R u7 Z1995 7),(R u128 Z2922 128),Z5057⟩,⟨⟨Z1064,Z7844,Z1064,Z1064⟩,Z2223,Z3373,(R Z5354 u100 100)⟩⟩,⟨⟨⟨Z267,(R (R (R Z5703 u60 60) u100 100) u124 124),Z267,Z267⟩,(R u32 (R u28 Z1411 28) 32),Z2507,Z3754⟩,⟨⟨Z609,(R Z5861 u63 63),Z609,Z609⟩,Z1820,(R (R Z2767 u118 118) u125 125),(R (R Z4857 u60 60) u124 124)⟩,⟨⟨(R u1 Z827 1),(R (R Z6895 u70 70) u74 74),(R u1 Z827 1),(R u1 Z827 1)⟩,Z2042,(R u121 Z2957 121),(R (R Z5181 u60 60) u124 124)⟩,⟨(R u7 Z1137 7),Z2255,Z3455,(R (R Z5380 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5741 u60 60) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u62 Z1509 62),Z2623,Z3789⟩,⟨⟨Z675,Z6437,Z675,Z675⟩,Z1844,(R Z2849 u63 63),(R (R Z4935 u60 60) u124 124)⟩,⟨⟨Z942,(R (R Z7074 u74 74) u98 98),Z942,Z942⟩,(R Z2082 u100 100),(R u121 Z3059 121),(R Z5252 u100 100)⟩,⟨(R u71 Z1174 71),Z2332,Z3534,(R Z5414 u63 63)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z5784 u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1597,Z2661,Z3830⟩,⟨⟨(R u7 Z720 7),Z6683,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1937,Z2874,Z5013⟩,⟨⟨(R u28 Z988 28),(R Z7710 u98 98),(R u28 Z988 28),(R u28 Z988 28)⟩,(R (R (R Z2185 u74 74) u110 110) u122 122),Z3257,(R (R Z5301 u60 60) u124 124)⟩,⟨(R Z1232 u96 96),(R u62 Z2365 62),Z3619,(R Z5505 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5665 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1388 u92 92),Z2454,Z3716⟩,⟨⟨Z555,(R (R (R Z5837 u60 60) u63 63) u124 124),Z555,Z555⟩,Z1773,(R (R Z2717 u100 100) u124 124),Z4745⟩,⟨⟨Z785,(R Z6867 u68 68),Z785,Z785⟩,(R u71 Z2010 71),(R u57 Z2935 57),Z5111⟩,⟨(R (R Z1074 u69 69) u81 81),Z2233,Z3386,Z5363⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5710,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1470,(R u121 Z2535 121),Z3760⟩,⟨⟨Z628,(R (R (R Z5868 u60 60) u63 63) u124 124),Z628,Z628⟩,Z1825,(R u62 Z2777 62),(R (R Z4881 u60 60) u124 124)⟩,⟨⟨(R u82 (R u66 Z904 66) 82),(R (R Z6899 u70 70) u74 74),(R u82 (R u66 Z904 66) 82),(R u82 (R u66 Z904 66) 82)⟩,Z2052,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z5192 u60 60) u63 63) u124 124)⟩,⟨(R u7 Z1145 7),Z2272,Z3498,Z5393⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5749 u63 63),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u62 (R u32 Z1516 32) 62),Z2635,Z3805⟩,⟨⟨(R (R (R Z699 u70 70) u74 74) u94 94),Z6517,(R (R (R Z699 u70 70) u74 74) u94 94),(R (R (R Z699 u70 70) u74 74) u94 94)⟩,Z1895,Z2853,Z4948⟩,⟨⟨Z961,(R Z7299 u98 98),Z961,Z961⟩,(R u57 Z2095 57),(R u62 (R u57 Z3131 57) 62),Z5264⟩,⟨Z1195,(R (R Z2342 u110 110) u125 125),Z3566,(R (R Z5429 u60 60) u124 124)⟩⟩,⟨⟨⟨Z459,(R (R Z5794 u60 60) u124 124),Z459,Z459⟩,(R Z1604 u96 96),Z2665,Z3839⟩,⟨⟨(R u71 Z733 71),Z6703,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R (R Z1971 u98 98) u110 110) u118 118),Z2885,Z5022⟩,⟨⟨(R u82 Z1000 82),Z7728,(R u82 Z1000 82),(R u82 Z1000 82)⟩,Z2194,(R u128 (R u126 Z3304 126) 128),(R Z5309 u63 63)⟩,⟨(R u57 Z1239 57),Z2402,Z3649,(R (R Z5540 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R Z163 u2 2),(R Z5676 u100 100),(R Z163 u2 2),(R Z163 u2 2)⟩,(R Z1392 u92 92),(R Z2477 u64 64),Z3729⟩,⟨⟨(R u28 Z566 28),(R (R Z5848 u60 60) u124 124),(R u28 Z566 28),(R u28 Z566 28)⟩,Z1790,Z2740,(R (R Z4782 u60 60) u124 124)⟩,⟨⟨Z802,(R (R Z6885 u70 70) u74 74),Z802,Z802⟩,(R u71 Z2018 71),(R u57 Z2943 57),(R (R (R Z5136 u60 60) u100 100) u124 124)⟩,⟨(R Z1098 u18 18),Z2241,Z3425,Z5370⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5730 u60 60) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1490,Z2581,Z3775⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R (R Z6029 u70 70) u74 74),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1831,(R u62 Z2786 62),(R (R Z4899 u60 60) u124 124)⟩,⟨⟨(R u82 (R u66 Z909 66) 82),(R (R Z6938 u70 70) u98 98),(R u82 (R u66 Z909 66) 82),(R u82 (R u66 Z909 66) 82)⟩,Z2070,Z3018,Z5200⟩,⟨(R u71 Z1158 71),(R (R Z2293 u100 100) u124 124),Z3505,(R (R Z5401 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5761,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1553,Z2646,Z3822⟩,⟨⟨(R (R (R (R Z704 u70 70) u74 74) u94 94) u110 110),Z6527,(R (R (R (R Z704 u70 70) u74 74) u94 94) u110 110),(R (R (R (R Z704 u70 70) u74 74) u94 94) u110 110)⟩,Z1911,Z2858,Z4969⟩,⟨⟨(R (R Z969 u67 67) u81 81),Z7365,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,Z2145,(R u62 Z3193 62),Z5273⟩,⟨Z1209,(R Z2347 u125 125),Z3594,Z5466⟩⟩,⟨⟨⟨Z518,(R (R Z5809 u60 60) u124 124),Z518,Z518⟩,(R u32 (R u28 Z1617 28) 32),Z2672,Z3861⟩,⟨⟨(R u71 Z742 71),(R (R Z6716 u68 68) u70 70),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1977,(R Z2900 u64 64),Z5043⟩,⟨⟨Z1023,(R Z7808 u98 98),Z1023,Z1023⟩,Z2206,Z3335,(R Z5328 u100 100)⟩,⟨(R u121 Z1268 121),Z2428,Z3663,(R (R Z5564 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5689 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u32 (R u28 Z1399 28) 32),Z2487,Z3738⟩,⟨⟨(R (R Z595 u74 74) u92 92),(R (R Z5855 u60 60) u124 124),(R (R Z595 u74 74) u92 92),(R (R Z595 u74 74) u92 92)⟩,(R (R (R Z1814 u67 67) u97 97) u100 100),Z2757,(R (R Z4811 u60 60) u124 124)⟩,⟨⟨(R Z809 u96 96),(R (R Z6890 u70 70) u74 74),(R Z809 u96 96),(R Z809 u96 96)⟩,(R u71 Z2023 71),(R u57 Z2947 57),(R (R Z5155 u60 60) u124 124)⟩,⟨(R (R (R Z1126 u70 70) u94 94) u118 118),Z2247,Z3441,Z5375⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5736 u60 60) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1498 u94 94) u125 125),(R (R (R Z2607 u98 98) u118 118) u122 122),Z3782⟩,⟨⟨Z653,(R Z6059 u70 70),Z653,Z653⟩,Z1836,(R u62 Z2792 62),(R (R Z4919 u60 60) u124 124)⟩,⟨⟨Z926,(R Z7020 u70 70),Z926,Z926⟩,(R Z2077 u100 100),(R u121 Z3055 121),(R (R Z5206 u60 60) u124 124)⟩,⟨(R u71 Z1167 71),Z2316,Z3527,(R Z5407 u63 63)⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z5773 u63 63),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1591,Z2657,Z3826⟩,⟨⟨(R u7 Z713 7),(R Z6623 u98 98),(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1923 u69 69) u97 97),Z2865,(R (R (R Z5000 u60 60) u100 100) u124 124)⟩,⟨⟨Z977,Z7628,Z977,Z977⟩,Z2159,(R u128 Z3246 128),Z5294⟩,⟨Z1224,(R u62 Z2358 62),Z3610,(R (R Z5492 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z540 u67 67) u73 73),Z5819,(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,(R u1 Z1663 1),Z2682,Z3874⟩,⟨⟨(R u71 Z749 71),(R Z6760 u68 68),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u7 Z1987 7),Z2911,Z5051⟩,⟨⟨Z1049,Z7825,Z1049,Z1049⟩,Z2212,Z3355,(R (R Z5338 u60 60) u124 124)⟩,⟨(R (R (R (R Z1337 u74 74) u92 92) u94 94) u122 122),Z2439,Z3691,(R (R Z5582 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21341 ok21341)
