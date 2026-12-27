import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s30455 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506559) (lf 90117) (lf 90117)) (node (lf 8412526040113556504708) (lf 1116987273641672748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121509793849541) (lf 8486529212276024311894) (lf 121509793849541) (lf 121509793849541)) (node (lf 131957436235982) (lf 972868785957175334) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 918828892453732493) (lf 131948912394251) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1433647) (lf 1116991671688183860) (lf 1433647) (lf 1433647)) (node (lf 103367511405016791359471638) (lf 999880489391865876) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1117028512710705334) (lf 130849266532432) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 117108525670533) (lf 85770363420700) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499191) (lf 1080963974583681078) (lf 1499191) (lf 1499191)) (node (lf 53332690034775) (lf 720657311219318804) (lf 53332690034775) (lf 53332690034775)) (lf 3277079)) (node (node (lf 2214846487) (lf 1080981565829988392) (lf 2214846487) (lf 2214846487)) (node (lf 46734412128261) (lf 9150548943038434689100) (lf 46734412128261) (lf 46734412128261)) (node (lf 108203214782563847118798918) (lf 999881587628425238) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391835))) (node (node (node (lf 1409392645) (lf 1080958476085461003) (lf 1409392645) (lf 1409392645)) (node (lf 3288670247) (lf 7822239241346715402292) (lf 3288670247) (lf 3288670247)) (node (lf 6375989323) (lf 1117015860944044122) (lf 6375989323) (lf 6375989323)) (node (lf 132507124990128) (lf 7969849220534656024624) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1187857) (lf 98966515908636) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 1035926878798266420) (lf 16040583343) (lf 16040583343)) (node (lf 14564384981) (lf 8781397851398063046664) (lf 14564384981) (lf 14564384981)) (lf 761917)) (node (node (lf 7896026205551422750854) (lf 11543085096) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1107986125593821334) (lf 126458065109076) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843297) (lf 8191237155624174780436) (lf 1843297) (lf 1843297)) (lf 3195179)) (node (node (lf 12819095703) (lf 98967589650476) (lf 12819095703) (lf 12819095703)) (node (lf 15369543813) (lf 1035940072937799756) (lf 15369543813) (lf 15369543813)) (node (lf 66527500755045) (lf 747685506053357600) (lf 66527500755045) (lf 66527500755045)) (lf 3359079))) (node (node (node (lf 581639) (lf 15033491552) (lf 581639) (lf 581639)) (node (lf 11611234467) (lf 131953475846196) (lf 11611234467) (lf 11611234467)) (node (lf 5839167571) (lf 1026943867457142880) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 8781623053369664536624) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 116558702215196) (lf 1204243) (lf 1204243)) (node (lf 131953275011216) (lf 136351656640566) (lf 131953275011216) (lf 131953275011216)) (node (lf 2040025) (lf 7453178237092054122508) (lf 2040025) (lf 2040025)) (lf 14093884496544902398014)) (node (node (lf 1269787) (lf 954863182198259752) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 868442) (lf 1548349) (lf 1548349)) (node (lf 6913040483) (lf 693636811356061718) (lf 6913040483) (lf 6913040483)) (lf 3227961)) (node (node (lf 2886000675) (lf 116559775957036) (lf 2886000675) (lf 2886000675)) (node (lf 127008023044291) (lf 116555346821204) (lf 127008023044291) (lf 127008023044291)) (node (lf 109412288176133265261609002) (lf 1071944679627030560) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3375473))) (node (node (node (lf 42334217805837) (lf 116555346771979) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292621) (lf 8486457135990288580660) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726246480931749908) (lf 125352782151780) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523817079) (lf 972886377069412422) (lf 8523817079) (lf 8523817079))) (node (node (lf 46732801187861) (lf 8855355975473992138780) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074931) (lf 8486466144289054965814) (lf 4094074931) (lf 4094074931)) (node (lf 6241869901) (lf 891789699013197836) (lf 6241869901) (lf 6241869901)) (lf 3227913)) (node (node (lf 85837127663780156267462668) (lf 868392) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1597507) (lf 131956831289446) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280644) (lf 792716004769005590) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457357)) (node (node (lf 29140078338083) (lf 8855355984270085161004) (lf 29140078338083) (lf 29140078338083)) (node (lf 99739700883462732043010058) (lf 1035944470984310868) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177933) (lf 972867686445547556) (lf 16175177933) (lf 16175177933)) (lf 3473785)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105960) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 9150593961442522431532) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062970472097464516) (lf 8855473100950141190230) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131407076245678) (lf 1071947978162110502) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81605370723245044590002182) (lf 810733698323644444) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 1008905279691817012) (lf 4228243499) (lf 4228243499)) (node (lf 8191327264458147414166) (lf 6051162634893771505672) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8121032793)) (node (node (lf 1237015) (lf 8855446047466539712540) (lf 1237015) (lf 1237015)) (node (lf 4228309015) (lf 13690945612) (lf 4228309015) (lf 4228309015)) (node (lf 69825498701903) (lf 7453223277486374420500) (lf 69825498701903) (lf 69825498701903)) (lf 3244315)) (node (node (lf 4228112411) (lf 136347495645224) (lf 4228112411) (lf 4228112411)) (node (lf 11953940561512599404548) (lf 1117004865827717196) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407143526567) (lf 7453223280784909303834) (lf 131407143526567) (lf 131407143526567)) (lf 3293535))) (node (node (node (lf 11074084997) (lf 12080021515) (lf 11074084997) (lf 11074084997)) (node (lf 3288670245) (lf 8486322028001467220020) (lf 3288670245) (lf 3288670245)) (node (lf 13893198023) (lf 1117018059967332442) (lf 13893198023) (lf 13893198023)) (node (lf 1007735) (lf 7969885249331675054128) (lf 1007735) (lf 1007735))) (node (node (lf 5435957261) (lf 8264952078723155656732) (lf 5435957261) (lf 5435957261)) (node (lf 62125695672337) (lf 9150666023434607001652) (lf 62125695672337) (lf 62125695672337)) (node (lf 136904298930391) (lf 7969786148149640167432) (lf 136904298930391) (lf 136904298930391)) (lf 2105565)) (node (node (lf 10805764233) (lf 1116987273641295912) (lf 10805764233) (lf 10805764233)) (node (lf 8120623157) (lf 14228111444) (lf 8120623157) (lf 8120623157)) (node (lf 53332287299617) (lf 8781541973183208931348) (lf 53332287299617) (lf 53332287299617)) (lf 3440941)) (node (node (lf 1297054836638056464) (lf 810742498040643628) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 125908377182341) (lf 9150666036628746534988) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500754985) (lf 792721502327144480) (lf 66527500754985) (lf 66527500754985)) (lf 3178857))) (node (node (node (lf 1630343) (lf 15436144742) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 918833286070501428) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430150867) (lf 9150621011627589025888) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 7969903271426765963326) (lf 1859763) (lf 1859763))) (node (node (lf 3422773267) (lf 125354795368476) (lf 3422773267) (lf 3422773267)) (node (lf 3557187603) (lf 8265060179407863906358) (lf 3557187603) (lf 3557187603)) (node (lf 51133398212635) (lf 6272631652368769122316) (lf 51133398212635) (lf 51133398212635)) (lf 17248952545)) (node (node (lf 10537361555) (lf 1026920777309929512) (lf 10537361555) (lf 10537361555)) (node (lf 1548469) (lf 125359358771296) (lf 1548469) (lf 1548469)) (node (lf 7181459491) (lf 7969714098252183502870) (lf 7181459491) (lf 7181459491)) (lf 3350935)) (node (node (lf 87650737709102135901454371) (lf 125355869110316) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13356277897) (lf 8412724220483030745172) (lf 13356277897) (lf 13356277897)) (node (lf 1941613) (lf 6494001601647080685604) (lf 1941613) (lf 1941613)) (lf 3482023))) (node (node (node (lf 86321394720901) (lf 1008923973335646294) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915728511141) (lf 954862085505450036) (lf 103915728511141) (lf 103915728511141)) (node (lf 9003002018649834406084) (lf 1080990361923174502) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800679) (lf 8781623065464292442182) (lf 8523800679) (lf 8523800679))) (node (node (lf 12147925139) (lf 8265096193911231774748) (lf 12147925139) (lf 12147925139)) (node (lf 4094074901) (lf 1026920777310224438) (lf 4094074901) (lf 4094074901)) (node (lf 6510321693) (lf 76972793921548) (lf 6510321693) (lf 6510321693)) (lf 3244301)) (node (node (lf 103914654638235) (lf 954875276826345512) (lf 103914654638235) (lf 103914654638235)) (node (lf 13624713411) (lf 16643981418) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 8191210135125922136086) (lf 125909316706469) (lf 125909316706469)) (lf 3244369)) (node (node (lf 55528894341157) (lf 8265096202707324796972) (lf 55528894341157) (lf 55528894341157)) (node (lf 13826097355) (lf 9150666041026793046100) (lf 13826097355) (lf 13826097355)) (node (lf 15906480301) (lf 7010555472807673069606) (lf 15906480301) (lf 15906480301)) (lf 3375485)))) (node (node (node (node (lf 1335431) (lf 918828887084204043) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 1026915281496997932) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8707854107422429315212) (lf 1117010363385987158) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856716849) (lf 891806191687614506) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695889) (lf 954848888546983964) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 8486529193584326639668) (lf 11879702695) (lf 11879702695)) (node (lf 9076798001593970114710) (lf 7453223270889304653832) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905708437720)) (node (node (lf 10256777044239291965446) (lf 8855464061865049227292) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 100617327796375) (lf 13691076684) (lf 100617327796375) (lf 100617327796375)) (node (lf 105784551419033653416149022) (lf 7453250299084138692628) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522845)) (node (node (lf 6375858207) (lf 1117018059967332392) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 1008918473831350348) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805189808295) (lf 7969786158045244817434) (lf 135805189808295) (lf 135805189808295)) (lf 3440993))) (node (node (node (lf 13221601413) (lf 100064014286855) (lf 13221601413) (lf 13221601413)) (node (lf 3288670217) (lf 112162266251316) (lf 3288670217) (lf 3288670217)) (node (lf 16040714439) (lf 1117019159478976602) (lf 16040714439) (lf 16040714439)) (node (lf 1007715) (lf 7969903263730184568880) (lf 1007715) (lf 1007715))) (node (node (lf 5436219409) (lf 810733703289798684) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795094032) (lf 116560447045686) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 15101272277) (lf 855758702970912776) (lf 15101272277) (lf 15101272277)) (lf 2007229)) (node (node (lf 14563942549) (lf 1008905279020367912) (lf 14563942549) (lf 14563942549)) (node (lf 12819259563) (lf 126458199326806) (lf 12819259563) (lf 12819259563)) (node (lf 12986944727638820388896) (lf 999880487445594132) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3211569)) (node (node (lf 123705863954589) (lf 7527091331768779194412) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027664488512300269574) (lf 8412679184486756958292) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528037642281) (lf 882793493264105504) (lf 66528037642281) (lf 66528037642281)) (lf 3359083))) (node (node (node (lf 1188972292932182022) (lf 868363) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 24741897609229) (lf 918833287144243252) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 123153758896224) (lf 14430134419) (lf 14430134419)) (node (lf 958565) (lf 972881980096708670) (lf 958565) (lf 958565))) (node (node (lf 14161191059) (lf 136349911810076) (lf 14161191059) (lf 14161191059)) (node (lf 12148170915) (lf 918834387998048310) (lf 12148170915) (lf 12148170915)) (node (lf 104576584825608357357961290) (lf 7453232280287582666764) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3227907)) (node (node (lf 18143888236557) (lf 100064014286888) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058205) (lf 136354475212896) (lf 12685058205) (lf 12685058205)) (node (lf 15504007363) (lf 8191102048734865047574) (lf 15504007363) (lf 15504007363)) (lf 3227973)) (node (node (lf 15235063971) (lf 136350985551916) (lf 15235063971) (lf 15235063971)) (node (lf 118760544960648) (lf 9150593983432754987092) (lf 118760544960648) (lf 118760544960648)) (node (lf 7315742765) (lf 7969759141945038684196) (lf 7315742765) (lf 7315742765)) (lf 3424627))) (node (node (node (lf 112711552868493) (lf 131948912263179) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460010125) (lf 963869283418030132) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002018649834291348) (lf 1117024657037197418) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986798647) (lf 972888576092667978) (lf 7986798647) (lf 7986798647))) (node (node (lf 117110136283283) (lf 8855392004271011168284) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996995749) (lf 8486529194683838267446) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101305045) (lf 1071933684510949388) (lf 15101305045) (lf 15101305045)) (lf 3162383)) (node (node (lf 88521223348365) (lf 1117004865827602472) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161600707) (lf 16644030584) (lf 14161600707) (lf 14161600707)) (node (lf 1099004218327990436) (lf 909809593470238742) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3424597)) (node (node (lf 99517413499013) (lf 9150539918246993887276) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388921925) (lf 1035945568885227606) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574827) (lf 792724800862027814) (lf 69826572574827) (lf 69826572574827)) (lf 3473789)))) (node (node (node (node (lf 1597603) (lf 1008900883591462956) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 94566456573996) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465223) (lf 1117010363788755030) (lf 5436465223) (lf 5436465223)) (node (lf 13577312605488510795824) (lf 909820590197129258) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1433759) (lf 6641602571436743295004) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 1026919679543509044) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769431) (lf 7010510420318724866056) (lf 66526963769431) (lf 66526963769431)) (lf 1007707)) (node (node (lf 12282224791) (lf 85770363551772) (lf 12282224791) (lf 12282224791)) (node (lf 135801968320663) (lf 117661971955796) (lf 135801968320663) (lf 135801968320663)) (node (lf 123160269340830) (lf 792714905257377812) (lf 123160269340830) (lf 123160269340830)) (lf 3277089)) (node (node (lf 14966595743) (lf 131948912394280) (lf 14966595743) (lf 14966595743)) (node (lf 15369609413) (lf 9150611993433217990732) (lf 15369609413) (lf 15369609413)) (node (lf 1108012517094375590) (lf 972862188887408666) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3391845))) (node (node (node (lf 7231862348606289805445) (lf 14362402902) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 58827026571307) (lf 123157382692916) (lf 58827026571307) (lf 58827026571307)) (node (lf 12396644407632502292496) (lf 8456585306) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 811059) (lf 999895880608383024) (lf 811059) (lf 811059))) (node (node (lf 10805715081) (lf 819740900128636956) (lf 10805715081) (lf 10805715081)) (node (lf 131953275027628) (lf 125356540198966) (lf 131953275027628) (lf 131953275027628)) (node (lf 16711885013) (lf 7231790286609372577804) (lf 16711885013) (lf 16711885013)) (lf 1153055660864929980)) (node (node (lf 118757994446996) (lf 1080962874132037672) (lf 118757994446996) (lf 118757994446996)) (node (lf 104466222563482) (lf 14362329174) (lf 104466222563482) (lf 104466222563482)) (node (lf 1153045214564941984) (lf 8781623037976501747732) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3375413)) (node (node (lf 123705863938193) (lf 8855256905078282829868) (lf 123705863938193) (lf 123705863938193)) (node (lf 14430036163) (lf 9150548947436481200212) (lf 14430036163) (lf 14430036163)) (node (lf 61030211084363) (lf 891800694129475616) (lf 61030211084363) (lf 61030211084363)) (lf 3506539))) (node (node (node (lf 221195) (lf 112156226453511) (lf 221195) (lf 221195)) (node (lf 90673421238059478307651596) (lf 7896161325630509187124) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51133264076869) (lf 8855473108646722584676) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007269) (lf 8191327254005001420868) (lf 2007269) (lf 2007269))) (node (node (lf 14161240211) (lf 8265060165114212745244) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 8855392018564662329398) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825607806998102042) (lf 8191120057635816423436) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3449251)) (node (node (lf 33537051025421) (lf 737320) (lf 33537051025421) (lf 33537051025421)) (node (lf 1432179319744348190) (lf 131956697071716) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 57731139264581) (lf 7010555464011580047382) (lf 57731139264581) (lf 57731139264581)) (lf 3293511)) (node (node (lf 12013887651) (lf 918828888023990316) (lf 12013887651) (lf 12013887651)) (node (lf 14497120392) (lf 9150611997831264501844) (lf 14497120392) (lf 14497120392)) (node (lf 7315693645) (lf 7453340379872779288612) (lf 7315693645) (lf 7315693645)) (lf 3375481))) (node (node (node (lf 112711552966797) (lf 123152416636939) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707655931444491223180) (lf 1026919677798596660) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48934106488855) (lf 792710508083281932) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130743) (lf 8781623067663315697738) (lf 16712130743) (lf 16712130743))) (node (node (lf 12147925125) (lf 1026906483659063324) (lf 12147925125) (lf 12147925125)) (node (lf 1098981675319574676) (lf 8855473083357955145782) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14832803997) (lf 693635713455046676) (lf 14832803997) (lf 14832803997)) (lf 3326223)) (node (node (lf 8117414155484147122316) (lf 1035944469373550632) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8338874188302428700867) (lf 954875278302806092) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616135) (lf 82470352060438) (lf 61029942616135) (lf 61029942616135)) (lf 3424599)) (node (node (lf 810742502000967812) (lf 963864885371519020) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 59928820162629) (lf 8486511197877514797142) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438324271) (lf 8191210143922015158310) (lf 69826438324271) (lf 69826438324271)) (lf 3383707))))) (node (node (node (node (node (lf 155659) (lf 774704900767711243) (lf 155659) (lf 155659)) (node (lf 1026919682631049348) (lf 8412724198492798189612) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 130305886871749) (lf 8855464093750886432854) (lf 130305886871749) (lf 130305886871749)) (node (lf 131957436235950) (lf 8781623047872106397734) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 918828892453707908) (lf 136347495776267) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288719403) (lf 98964502954036) (lf 3288719403) (lf 3288719403)) (node (lf 122610110881943) (lf 1103500666968145956) (lf 122610110881943) (lf 122610110881943)) (node (lf 2039929) (lf 999917871512141912) (lf 2039929) (lf 2039929))) (node (node (lf 117110136348821) (lf 8412724189696705167388) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228309043) (lf 1116992771602710582) (lf 4228309043) (lf 4228309043)) (node (lf 69825498701915) (lf 8781370836397368541204) (lf 69825498701915) (lf 69825498701915)) (lf 3326231)) (node (node (lf 4228128799) (lf 1117010363385823272) (lf 4228128799) (lf 4228128799)) (node (lf 55530505150469) (lf 963882478899740748) (lf 55530505150469) (lf 55530505150469)) (node (lf 108203214782563847118798886) (lf 1071939182069088278) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440987))) (node (node (node (lf 4630683653) (lf 1116987273641295883) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 7896026217641687826484) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731147) (lf 123153758814298) (lf 7449731147) (lf 7449731147)) (node (lf 1153054011731837104) (lf 8191210149419573297200) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1140957193) (lf 7527082315773431414812) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 1080962874132480052) (lf 1450033) (lf 1450033)) (node (lf 136903762043093) (lf 6494019600652427411464) (lf 136903762043093) (lf 136903762043093)) (lf 14020074998952721350716)) (node (node (lf 10805764245) (lf 918828887084204072) (lf 10805764245) (lf 10805764245)) (node (lf 1107989974220062870) (lf 14227947604) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332690018385) (lf 8781532965983954173972) (lf 53332690018385) (lf 53332690018385)) (lf 3260715)) (node (node (lf 14966579351) (lf 7527082324569524437036) (lf 14966579351) (lf 14966579351)) (node (lf 125908377247941) (lf 1080976068272013388) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273498665) (lf 7453250305681208459296) (lf 57731273498665) (lf 57731273498665)) (lf 3408231))) (node (node (node (lf 1122439) (lf 15033171979) (lf 1122439) (lf 1122439)) (node (lf 11745452195) (lf 136351522422836) (lf 11745452195) (lf 11745452195)) (node (lf 6107603027) (lf 8855464099248444571744) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 1071953475720249392) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 117658213859356) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 12214845494) (lf 1466419) (lf 1466419)) (node (lf 52233044189267) (lf 6272613637970259607564) (lf 52233044189267) (lf 52233044189267)) (lf 14093884496544365527102)) (node (node (lf 10404098780955983101962) (lf 963870381587218472) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4094074925) (lf 16107044954) (lf 4094074925) (lf 4094074925)) (node (lf 7181475939) (lf 693636812966674454) (lf 7181475939) (lf 7181475939)) (lf 3244351)) (node (node (lf 3422871587) (lf 117659287601196) (lf 3422871587) (lf 3422871587)) (node (lf 127008023109831) (lf 1080980466318393428) (lf 127008023109831) (lf 127008023109831)) (node (lf 109412288176133265261412394) (lf 972865487422292000) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3408241))) (node (node (node (lf 80999653353768227677749252) (lf 1080980466318344203) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 954862084163272756) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400518164) (lf 9150666049822886068324) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147495) (lf 108858631127110) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801122309) (lf 9150503880653881835548) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557187621) (lf 8855401025763917086774) (lf 3557187621) (lf 3557187621)) (node (lf 6241869853) (lf 909804097522712588) (lf 6241869853) (lf 6241869853)) (lf 3260681)) (node (node (lf 85837127663781805736230924) (lf 16107044904) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4765294659) (lf 136354877866086) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 8781442895090918227990) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3490125)) (node (node (lf 29140078370853) (lf 9150503889449974857772) (lf 29140078370853) (lf 29140078370853)) (node (lf 113813212455107) (lf 1080980466318524500) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175177901) (lf 8781623046772594769956) (lf 16175177901) (lf 16175177901)) (lf 3506553)))) (node (node (node (node (lf 1204357) (lf 125351036780555) (lf 1204357) (lf 1204357)) (node (lf 100617059360931) (lf 1026915280154820652) (lf 100617059360931) (lf 100617059360931)) (node (lf 990904631520952460) (lf 9150621006130030886998) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974385) (lf 7969786166841337839658) (lf 1974385) (lf 1974385))) (node (node (lf 1187975) (lf 819740897712603164) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 8855446060660679245876) (lf 4228243495) (lf 4228243495)) (node (lf 9076798002144061571222) (lf 6124949611188743929864) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 13872496543863466164312)) (node (node (lf 10256632915856606773254) (lf 9150593952646429409308) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3691307031) (lf 123158993305676) (lf 3691307031) (lf 3691307031)) (node (lf 69825498701855) (lf 738671708118220820) (lf 69825498701855) (lf 69825498701855)) (lf 3293467)) (node (node (lf 6375596059) (lf 1035953265466703912) (lf 6375596059) (lf 6375596059)) (node (lf 13758931139) (lf 112158642487372) (lf 13758931139) (lf 13758931139)) (node (lf 127008828350631) (lf 7453232287984164061210) (lf 127008828350631) (lf 127008828350631)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 1008905281637974068) (lf 13221568645) (lf 13221568645)) (node (lf 26940786647049) (lf 8855256909476329340980) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972619) (lf 125352782102618) (lf 14966972619) (lf 14966972619)) (node (lf 974947) (lf 891809490222497840) (lf 974947) (lf 974947))) (node (node (lf 2214731785) (lf 8412526031313100505116) (lf 2214731785) (lf 2214731785)) (node (lf 11215841098488869093392) (lf 1080962875072053300) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101272279) (lf 8191147077034557440008) (lf 15101272279) (lf 15101272279)) (lf 2105533)) (node (node (lf 14563942551) (lf 12080021544) (lf 14563942551) (lf 14563942551)) (node (lf 8120623145) (lf 14362034262) (lf 8120623145) (lf 8120623145)) (node (lf 12986944728738600517712) (lf 8191264177221939052564) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457325)) (node (node (lf 10625756950164884652048) (lf 8855247897879028072492) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8412670172895966150788) (lf 1080976069211586636) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642341) (lf 8781442900588476366880) (lf 66528037642341) (lf 66528037642341)) (lf 3228009))) (node (node (node (lf 1122313) (lf 15435874315) (lf 1122313) (lf 1122313)) (node (lf 33538393350187) (lf 8265060178308352278580) (lf 33538393350187) (lf 33538393350187)) (node (lf 14295916739) (lf 1035951068054077536) (lf 14295916739) (lf 14295916739)) (node (lf 1728691) (lf 909831585313407038) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 126454307012636) (lf 10134659219) (lf 10134659219)) (node (lf 11289650596080848748562) (lf 918834386655871030) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 52232909905995) (lf 6493992581253686394892) (lf 52232909905995) (lf 52232909905995)) (lf 141303889133792)) (node (node (lf 86871888846994) (lf 1035927976698888232) (lf 86871888846994) (lf 86871888846994)) (node (lf 1548461) (lf 126458870415456) (lf 1548461) (lf 1548461)) (node (lf 15504023779) (lf 720658410730946582) (lf 15504023779) (lf 15504023779)) (lf 3547567)) (node (node (lf 11208532131) (lf 126455380754476) (lf 11208532131) (lf 11208532131)) (node (lf 14564253833) (lf 8486511196778003169364) (lf 14564253833) (lf 14564253833)) (node (lf 7584194667) (lf 7453232293481722200100) (lf 7584194667) (lf 7584194667)) (lf 3506545))) (node (node (node (lf 95117487743109) (lf 117656804737110) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390243469) (lf 963869282344288308) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406036) (lf 1117019159479009382) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800663) (lf 999907975907491910) (lf 8523800663) (lf 8523800663))) (node (node (lf 14295408787) (lf 8412670146501176623132) (lf 14295408787) (lf 14295408787)) (node (lf 3557072917) (lf 1035927976699183158) (lf 3557072917) (lf 3557072917)) (node (lf 6241820749) (lf 1071933684510752780) (lf 6241820749) (lf 6241820749)) (lf 3260685)) (node (node (lf 121506840682651) (lf 1008918473160097832) (lf 121506840682651) (lf 121506840682651)) (node (lf 14161584323) (lf 1032298) (lf 14161584323) (lf 14161584323)) (node (lf 130307497435301) (lf 855766399552307222) (lf 130307497435301) (lf 130307497435301)) (lf 3342673)) (node (node (lf 99517413499043) (lf 8486457131592242069548) (lf 99517413499043) (lf 99517413499043)) (node (lf 13691871426) (lf 1080980467258097748) (lf 13691871426) (lf 13691871426)) (node (lf 1080994217999302828) (lf 7453277330577507614758) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3391869)))) (node (node (node (node (lf 1597575) (lf 954857688062918700) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 9150620983040286703660) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062970472097415308) (lf 117656200757334) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129454063665) (lf 909820588586516522) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1302663) (lf 85767947091996) (lf 1302663) (lf 1302663)) (node (lf 12819243183) (lf 1026919678201331764) (lf 12819243183) (lf 12819243183)) (node (lf 1777753) (lf 738665112659066888) (lf 1777753) (lf 1777753)) (lf 140754200461528)) (node (node (lf 84023517546408279781031942) (lf 1026906485403975708) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642742935) (lf 131955086458956) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025162959) (lf 765693307493105684) (lf 123710025162959) (lf 123710025162959)) (lf 3178785)) (node (node (lf 10805829787) (lf 125352782102568) (lf 10805829787) (lf 10805829787)) (node (lf 125907840311491) (lf 9150593979034708475980) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365720846534) (lf 891797395594592282) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3490145))) (node (node (node (lf 11074183301) (lf 13690830859) (lf 11074183301) (lf 11074183301)) (node (lf 7046832169) (lf 116560312827956) (lf 7046832169) (lf 7046832169)) (node (lf 16040845519) (lf 126452293746778) (lf 16040845519) (lf 16040845519)) (node (lf 1007699) (lf 909823888732012592) (lf 1007699) (lf 1007699))) (node (node (lf 9731940489) (lf 100066027552796) (lf 9731940489) (lf 9731940489)) (node (lf 132503030849709) (lf 117659958689846) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101272277) (lf 972852293282758664) (lf 15101272277) (lf 15101272277)) (lf 1941725)) (node (node (lf 14563844233) (lf 1026919677798285352) (lf 14563844233) (lf 14563844233)) (node (lf 12819194011) (lf 14362165334) (lf 12819194011) (lf 12819194011)) (node (lf 1153045214564942040) (lf 81370840432660) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3244337)) (node (node (lf 15100813471) (lf 7822239236948668891180) (lf 15100813471) (lf 15100813471)) (node (lf 12027736546106338197510) (lf 8486466160781729382484) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282160193960349040680) (lf 7969876233336327274528) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3391851))) (node (node (node (lf 1122437) (lf 16107044875) (lf 1122437) (lf 1122437)) (node (lf 33538393350181) (lf 8855355988668131672116) (lf 33538393350181) (lf 33538393350181)) (node (lf 963886882651390098) (lf 9150666047623862812768) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 958549) (lf 8781623061066245931070) (lf 958549) (lf 958549))) (node (node (lf 10403111059) (lf 10470015004) (lf 10403111059) (lf 10403111059)) (node (lf 12148170899) (lf 8265096208204882935862) (lf 12148170899) (lf 12148170899)) (node (lf 104576584825608357357961242) (lf 7453250294686092181516) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260675)) (node (node (lf 33537319477275) (lf 13690830888) (lf 33537319477275) (lf 33537319477275)) (node (lf 12684992669) (lf 15033417824) (lf 12684992669) (lf 12684992669)) (node (lf 15504007331) (lf 747680008495218710) (lf 15504007331) (lf 15504007331)) (lf 3211591)) (node (node (lf 11476983971) (lf 11543756844) (lf 11476983971) (lf 11476983971)) (node (lf 13289160840) (lf 1008922873220038740) (lf 13289160840) (lf 13289160840)) (node (lf 7584194661) (lf 7453277329477995986980) (lf 7584194661) (lf 7584194661)) (lf 3473779))) (node (node (node (lf 95118293049477) (lf 136348502523994) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739076749) (lf 9150548929844295155764) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232775721043) (lf 131949851967594) (lf 52232775721043) (lf 52232775721043)) (node (lf 7986667575) (lf 111057654382666) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312389) (lf 9150539909450900865052) (lf 10537312389) (lf 10537312389)) (node (lf 99517816152213) (lf 1026920777712959542) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305037) (lf 675621313334919188) (lf 15101305037) (lf 15101305037)) (lf 3244303)) (node (node (lf 103914654638221) (lf 963886874261880872) (lf 103914654638221) (lf 103914654638221)) (node (lf 15235342531) (lf 954875277229064268) (lf 15235342531) (lf 15235342531)) (node (lf 9003074083391570215076) (lf 7969903249436533407766) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473749)) (node (node (lf 125906229502117) (lf 954857687458938924) (lf 125906229502117) (lf 125906229502117)) (node (lf 51132727140427) (lf 1080981565830021206) (lf 51132727140427) (lf 51132727140427)) (node (lf 69826572574823) (lf 8781442903887011250214) (lf 69826572574823) (lf 69826572574823)) (lf 3506557)))) (node (node (node (node (lf 873787397950718084) (lf 1008900880973791243) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2751782949) (lf 9150666019036560490540) (lf 2751782949) (lf 2751782949)) (node (lf 6376005711) (lf 1035951066443415642) (lf 6376005711) (lf 6376005711)) (node (lf 132507192107185) (lf 972870983906623530) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1695903) (lf 94568469331996) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 1035926877456089140) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769429) (lf 7453232278088559411208) (lf 66526963769429) (lf 66526963769429)) (lf 958525)) (node (node (lf 14429708439) (lf 1080949680932519964) (lf 14429708439) (lf 14429708439)) (node (lf 855784546461073558) (lf 14227816532) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123160269275294) (lf 7231979442191768993812) (lf 123160269275294) (lf 123160269275294)) (lf 3326241)) (node (node (lf 10671579287) (lf 136347495776296) (lf 10671579287) (lf 10671579287)) (node (lf 13758931077) (lf 1035940071595622476) (lf 13758931077) (lf 13758931077)) (node (lf 1108016365720617126) (lf 7453223284083444187168) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3424613))) (node (node (node (lf 73735) (lf 737287) (lf 73735) (lf 73735)) (node (lf 58826892337187) (lf 125356405981236) (lf 58826892337187) (lf 58826892337187)) (node (lf 12396716465226540220432) (lf 131949851967578) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 679987) (lf 96764003221552) (lf 679987) (lf 679987))) (node (node (lf 11879456905) (lf 8264961085922410414108) (lf 11879456905) (lf 11879456905)) (node (lf 1080961229026328720) (lf 126456051843126) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16711950553) (lf 8781316788803793485836) (lf 16711950553) (lf 16711950553)) (lf 69826438225983)) (node (node (lf 118757323341960) (lf 1116991671687872552) (lf 118757323341960) (lf 118757323341960)) (node (lf 104466222497946) (lf 15033172058) (lf 104466222497946) (lf 104466222497946)) (node (lf 1153045214564909216) (lf 8781650059574266019860) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3424565)) (node (node (lf 15100813457) (lf 9150404810258172526636) (lf 15100813457) (lf 15100813457)) (node (lf 15503777987) (lf 963886876946251860) (lf 15503777987) (lf 15503777987)) (node (lf 61030076801099) (lf 7969903254934091546656) (lf 61030076801099) (lf 61030076801099)) (lf 3539307))) (node (node (node (lf 352267) (lf 112157300195339) (lf 352267) (lf 352267)) (node (lf 90673421238057828838834188) (lf 954862083089530932) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933972254741) (lf 9150621013826612281444) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007253) (lf 7969903275824812474438) (lf 2007253) (lf 2007253))) (node (node (lf 7748434236364146507923) (lf 8412634117704157593628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466531) (lf 9150539923744552026166) (lf 1466531) (lf 1466531)) (node (lf 1810525) (lf 7453277316283856453644) (lf 1810525) (lf 1810525)) (lf 3482023)) (node (node (lf 18143888187405) (lf 15033172008) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819292335) (lf 136354743648356) (lf 12819292335) (lf 12819292335)) (node (lf 59930430971973) (lf 792716003158392854) (lf 59930430971973) (lf 59930430971973)) (lf 3342663)) (node (node (lf 15235113123) (lf 8265060173910305767468) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 1026937271729553492) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 855774096133701668) (lf 7315693613) (lf 7315693613)) (lf 3408249))) (node (node (node (lf 774704907479523460) (lf 1117015861950873696) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8707709976289488486540) (lf 1035926877187555380) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232641372183) (lf 792710508485935116) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781975) (lf 999917870841004112) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295408773) (lf 85769021243420) (lf 14295408773) (lf 14295408773)) (node (lf 1098977826827436180) (lf 1035927978309894198) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832738461) (lf 8781343814799604269076) (lf 14832738461) (lf 14832738461)) (lf 3195157)) (node (node (lf 8117414157133615890572) (lf 116555346772008) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1613893) (lf 8855392030659290234956) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 1071939182068891670) (lf 61029942616103) (lf 61029942616103)) (lf 3490135)) (node (node (lf 1026919682631049378) (lf 9150548925446248644652) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 100344827939109294114947140) (lf 1008923971389489238) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110620845065368920025317422) (lf 855775195645329446) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3408255))))) (node (node (node (node (node (lf 548875) (lf 85769020735499) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 1008900881645305900) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 1026938371241181270) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957436039342) (lf 999890383721447462) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 139275) (lf 9060728938) (lf 139275) (lf 139275)) (node (lf 4228259887) (lf 8412724202890844700724) (lf 4228259887) (lf 4228259887)) (node (lf 122609976631495) (lf 999910175803162698) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147497) (lf 1071975465952804952) (lf 8121147497) (lf 8121147497))) (node (node (lf 117110136283269) (lf 8486511165991677591580) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691405335) (lf 116561923440716) (lf 3691405335) (lf 3691405335)) (node (lf 53332690034719) (lf 7231862348601457147924) (lf 53332690034719) (lf 53332690034719)) (lf 3162395)) (node (node (lf 6375612447) (lf 117656200593448) (lf 6375612447) (lf 6375612447)) (node (lf 55531042021381) (lf 1008918473160212556) (lf 55531042021381) (lf 55531042021381)) (node (lf 108203214755541699262988326) (lf 7010483408616565243930) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3473755))) (node (node (node (lf 9463472261) (lf 12080021511) (lf 9463472261) (lf 9463472261)) (node (lf 2751782921) (lf 8264961099116549947444) (lf 2751782921) (lf 2751782921)) (node (lf 6375989319) (lf 125351439925338) (lf 6375989319) (lf 6375989319)) (node (lf 140753663541424) (lf 855780693203468336) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 2214731789) (lf 7822230220953321111580) (lf 2214731789) (lf 2214731789)) (node (lf 62125695688745) (lf 1116991671688314932) (lf 62125695688745) (lf 62125695688745)) (node (lf 14564384981) (lf 7453250292487068925960) (lf 14564384981) (lf 14564384981)) (lf 2105589)) (node (node (lf 10134659209) (lf 94565113888808) (lf 10134659209) (lf 10134659209)) (node (lf 9076653868811560468630) (lf 131955623329876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690018337) (lf 891794095449096212) (lf 53332690018337) (lf 53332690018337)) (lf 3309867)) (node (node (lf 14966841503) (lf 7822230229749414133804) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289221) (lf 1117004865827848268) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642343) (lf 792721500716531744) (lf 66528037642343) (lf 66528037642343)) (lf 3424615))) (node (node (node (lf 1237127) (lf 15301927012) (lf 1237127) (lf 1237127)) (node (lf 95669055742114) (lf 12080627764) (lf 95669055742114) (lf 95669055742114)) (node (lf 6107619411) (lf 9150612004428334268512) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 7969885257028256448574) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 10469720092) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 7822338321638029361206) (lf 3691421747) (lf 3691421747)) (node (lf 52233044189259) (lf 720652913172807692) (lf 52233044189259) (lf 52233044189259)) (lf 17249018097)) (node (node (lf 10404368998033136959498) (lf 100061598367784) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4094074909) (lf 16643981402) (lf 4094074909) (lf 4094074909)) (node (lf 7181492323) (lf 7010483406417541988374) (lf 7181492323) (lf 7181492323)) (lf 3277119)) (node (node (lf 6644097059) (lf 11543461932) (lf 6644097059) (lf 6644097059)) (node (lf 8486466157489704943750) (lf 1117009263874228308) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 109412288167125515646877738) (lf 8781623044573571514400) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3441009))) (node (node (node (lf 81000833945388945089052676) (lf 1117009264881107028) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739125925) (lf 8855392017465150701620) (lf 130303739125925) (lf 130303739125925)) (node (lf 117112149942421) (lf 1080989263351119972) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147479) (lf 1071965570347958342) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182836931262867980292) (lf 918820094346887196) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3557187605) (lf 963870384271835190) (lf 3557187605) (lf 3557187605)) (node (lf 6510321749) (lf 8781559983183671934988) (lf 6510321749) (lf 6510321749)) (lf 3326217)) (node (node (lf 88521223397525) (lf 16643981352) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 15436071014) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076771388835266596) (lf 855766397941694486) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178833)) (node (node (lf 55528357437477) (lf 918828890439909420) (lf 55528357437477) (lf 55528357437477)) (node (lf 113263389532354) (lf 1117009263874359380) (lf 113263389532354) (lf 113263389532354)) (node (lf 15906676941) (lf 8781650068370359042084) (lf 15906676941) (lf 15906676941)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 11543830572) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 8855464070661142249516) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062962225558880396) (lf 1035945570495938646) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856913489) (lf 7969849217236121141290) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302673) (lf 10469310492) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 9150593965840568942644) (lf 7449600047) (lf 7449600047)) (node (lf 9076770979996205891734) (lf 6124994647185017716744) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1153058410315284696)) (node (node (lf 10256777031044682629126) (lf 1008892086894460956) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015642841255) (lf 125358016593996) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825364451415) (lf 8191093040436098662420) (lf 69825364451415) (lf 69825364451415)) (lf 3375389)) (node (node (lf 4228112407) (lf 125351439925288) (lf 4228112407) (lf 4228112407)) (node (lf 14295802051) (lf 8412724216084984234060) (lf 14295802051) (lf 14295802051)) (node (lf 135805726941351) (lf 7453250302382673575962) (lf 135805726941351) (lf 135805726941351)) (lf 3342687))) (node (node (node (lf 10000375941) (lf 98963160465419) (lf 10000375941) (lf 10000375941)) (node (lf 2751766537) (lf 9150404814656219037748) (lf 2751766537) (lf 2751766537)) (node (lf 16040714443) (lf 126450951569498) (lf 16040714443) (lf 16040714443)) (node (lf 974931) (lf 8781541988576371720240) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 810733701947621404) (lf 3288604689) (lf 3288604689)) (node (lf 91882494582086001678942224) (lf 1116991672091082804) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16711885015) (lf 792708308187611144) (lf 16711885015) (lf 16711885015)) (lf 2007277)) (node (node (lf 14563860617) (lf 918833285130780712) (lf 14563860617) (lf 14563860617)) (node (lf 8120606761) (lf 123159664394326) (lf 8120606761) (lf 8120606761)) (node (lf 12986944728738600517664) (lf 909808495569223700) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3506477)) (node (node (lf 1297089471455674384) (lf 9150395803058917769260) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1630279) (lf 1117004866230616140) (lf 1630279) (lf 1630279)) (node (lf 62129454227497) (lf 7969849211738563002400) (lf 62129454227497) (lf 62129454227497)) (lf 3309929))) (node (node (node (lf 9740061023700435124228) (lf 868359) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941055131661) (lf 8412634130898297126964) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 1080987063388291168) (lf 14295916691) (lf 14295916691)) (node (lf 1108019663920054450) (lf 972881979022901310) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10403094675) (lf 10469851164) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 8855355989767643299894) (lf 12282405043) (lf 12282405043)) (node (lf 52232909840411) (lf 7453223273088327909388) (lf 52232909840411) (lf 52232909840411)) (lf 3162371)) (node (node (lf 1286173) (lf 100062672109608) (lf 1286173) (lf 1286173)) (node (lf 1548445) (lf 15033253984) (lf 1548445) (lf 1548445)) (node (lf 15369789635) (lf 6494001593950499291158) (lf 15369789635) (lf 15369789635)) (lf 3178821)) (node (node (lf 11476967587) (lf 11543593004) (lf 11476967587) (lf 11476967587)) (node (lf 14564237449) (lf 1008922871877861460) (lf 14564237449) (lf 14564237449)) (node (lf 7315742821) (lf 747687705076613156) (lf 7315742821) (lf 7315742821)) (lf 3359091))) (node (node (node (lf 95118293082253) (lf 117654858416139) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577765) (lf 8265105214304626065460) (lf 130304007577765) (lf 130304007577765)) (node (lf 9002984002601856041108) (lf 9150666050922397696102) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800631) (lf 8781650087062056714310) (lf 8523800631) (lf 8523800631))) (node (node (lf 99516339626131) (lf 8486457122796149047324) (lf 99516339626131) (lf 99516339626131)) (node (lf 33538661720085) (lf 8412724203990356328502) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241820701) (lf 972854492306014220) (lf 6241820701) (lf 6241820701)) (lf 3293453)) (node (node (lf 86322065875085) (lf 112157300195368) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235326147) (lf 136355548954736) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820260036) (lf 7969885235038023893014) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3375445)) (node (node (lf 125905692565667) (lf 954857686116761644) (lf 125905692565667) (lf 125905692565667)) (node (lf 13826089154) (lf 1117009264277127252) (lf 13826089154) (lf 13826089154)) (node (lf 1957999) (lf 7969786164642314584102) (lf 1957999) (lf 1957999)) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 954857684640038923) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 1080958476085968940) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 9150666042126304673878) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510992464) (lf 7969903260431649685546) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1433735) (lf 1008892084880736284) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 8855464075059188760628) (lf 16040468655) (lf 16040468655)) (node (lf 53332287348821) (lf 6272640657369000624136) (lf 53332287348821) (lf 53332287348821)) (lf 1040507)) (node (node (lf 12282159251) (lf 1080949679992946716) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322663) (lf 136353133035596) (lf 135802505322663) (lf 135802505322663)) (node (lf 123710025162911) (lf 792714903646765076) (lf 123710025162911) (lf 123710025162911)) (lf 3211553)) (node (node (lf 10805829783) (lf 1080990361923141672) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182403) (lf 1026932872340865100) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846502) (lf 972862187813601306) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 14228185172) (lf 13221666949) (lf 13221666949)) (node (lf 7046766601) (lf 117659824472116) (lf 7046766601) (lf 7046766601)) (node (lf 1071978770998051014) (lf 131948912394330) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1007667) (lf 8781560002974881234992) (lf 1007667) (lf 1007667))) (node (node (lf 10805715085) (lf 7527091322972686172188) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833297) (lf 12214550582) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711885013) (lf 1071931485487693832) (lf 16711885013) (lf 16711885013)) (lf 1941693)) (node (node (lf 87970997764232) (lf 1035926877187244072) (lf 87970997764232) (lf 87970997764232)) (node (lf 12013887643) (lf 131955757547606) (lf 12013887643) (lf 12013887643)) (node (lf 1013431976714764448) (lf 1071938082557263892) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3309873)) (node (node (lf 10805813393) (lf 8412535047308448284716) (lf 10805813393) (lf 10805813393)) (node (lf 12027736550504854511622) (lf 963886875604074580) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13282196222757368004648) (lf 8191237162221244547104) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3441003))) (node (node (node (lf 1187977) (lf 16644104312) (lf 1187977) (lf 1187977)) (node (lf 26941055082509) (lf 9150503893848021368884) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972369477) (lf 1080987064327864416) (lf 48933972369477) (lf 48933972369477)) (node (lf 958517) (lf 1071961172301643838) (lf 958517) (lf 958517))) (node (node (lf 12013723795) (lf 7822338307344378200092) (lf 12013723795) (lf 12013723795)) (node (lf 1499315) (lf 8412670160794827784246) (lf 1499315) (lf 1499315)) (node (lf 104576584825608357357895706) (lf 765688907835981836) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3318163)) (node (node (lf 15944730714125) (lf 14227767336) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 126459138850916) (lf 1564735) (lf 1564735)) (node (lf 1035953273856082082) (lf 765694405394120726) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3227975)) (node (node (lf 12013854883) (lf 7822338316140471222316) (lf 12013854883) (lf 12013854883)) (node (lf 118760544960648) (lf 1026937270387376212) (lf 118760544960648) (lf 118760544960648)) (node (lf 7584194637) (lf 7969786163542802956324) (lf 7584194637) (lf 7584194637)) (lf 3506547))) (node (node (node (lf 112710479093893) (lf 9060728922) (lf 112710479093893) (lf 112710479093893)) (node (lf 6936768500368374268044) (lf 963869284760207412) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232775721031) (lf 136347898544234) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130791) (lf 8191327257303536304202) (lf 16712130791) (lf 16712130791))) (node (node (lf 12147990677) (lf 954848891365916700) (lf 12147990677) (lf 12147990677)) (node (lf 103915996881045) (lf 8855464076158700388406) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101304989) (lf 675621314945531924) (lf 15101304989) (lf 15101304989)) (lf 3260687)) (node (node (lf 8117414157133615939732) (lf 1008922871206674472) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14161633475) (lf 8265096220299510841420) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820014244) (lf 909809595080851478) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3490133)) (node (node (lf 125905692565637) (lf 8265105209906579554348) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921869) (lf 1117010363385856086) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438324327) (lf 7453340380972290916390) (lf 69826438324327) (lf 69826438324327)) (lf 3539325)))) (node (node (node (node (lf 872488965) (lf 1026915279751708683) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 1116987274044571692) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449747535) (lf 123152416637018) (lf 7449747535) (lf 7449747535)) (node (lf 140753663541484) (lf 972870984980430890) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1695919) (lf 8412490002516081475612) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 8855473082258443518004) (lf 12819226791) (lf 12819226791)) (node (lf 1549304248956297302) (lf 7969741112153366380552) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 893021)) (node (node (lf 14429905047) (lf 1116978477951549468) (lf 14429905047) (lf 14429905047)) (node (lf 1107989974220161190) (lf 123159530176596) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1008928926440472734) (lf 855765298430066708) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3424547)) (node (node (lf 12819095707) (lf 1117024657037197352) (lf 12819095707) (lf 12819095707)) (node (lf 15369674949) (lf 8855473095452583051340) (lf 15369674949) (lf 15369674949)) (node (lf 9076870067985174806694) (lf 6494001599448057430048) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457381))) (node (node (node (lf 188423) (lf 1106010) (lf 188423) (lf 188423)) (node (lf 10994466657705893576714) (lf 126455917625396) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12396716473473078771728) (lf 136347898544218) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 111830139851395718072385586) (lf 8191327243009885143088) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879587985) (lf 8412535038512355262492) (lf 11879587985) (lf 11879587985)) (node (lf 1080961229026328720) (lf 12214681654) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1843417) (lf 675616916899020812) (lf 1843417) (lf 1843417)) (lf 14093884496544902529118)) (node (node (lf 118757994446984) (lf 12214255656) (lf 118757994446984) (lf 118757994446984)) (node (lf 103366039781530) (lf 15301640282) (lf 103366039781530) (lf 103366039781530)) (node (lf 1153045214430691488) (lf 5903651740395191353366) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3506485)) (node (node (lf 1008894837821505680) (lf 819749698637578284) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15503843527) (lf 1008922871206723668) (lf 15503843527) (lf 15503843527)) (node (lf 61030076604459) (lf 909815092638990368) (lf 61030076604459) (lf 61030076604459)) (lf 3285391))) (node (node (node (lf 614411) (lf 1080976068271767563) (lf 614411) (lf 614411)) (node (lf 90673421238059478307602444) (lf 8265096207105371308084) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 102762974726248130400632900) (lf 1080989262411546724) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007221) (lf 909835983359918150) (lf 2007221) (lf 2007221))) (node (node (lf 1220629) (lf 8486421093999130017820) (lf 1220629) (lf 1220629)) (node (lf 1466515) (lf 954863185017077814) (lf 1466515) (lf 1466515)) (node (lf 6510321755) (lf 7969786150348663422988) (lf 6510321755) (lf 6510321755)) (lf 3514795)) (node (node (lf 33537319477269) (lf 15301640232) (lf 33537319477269) (lf 33537319477269)) (node (lf 12819292319) (lf 15301853284) (lf 12819292319) (lf 12819292319)) (node (lf 59930430971941) (lf 7969786155846221561878) (lf 59930430971941) (lf 59930430971941)) (lf 3195211)) (node (node (lf 8338730055520019054755) (lf 8412634126500250615852) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 1035944469642133588) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315497005) (lf 8191237164420267802660) (lf 7315497005) (lf 7315497005)) (lf 3424633))) (node (node (node (lf 918820095555379332) (lf 125351439925259) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8707709974640019669132) (lf 98963160776756) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103367511432038939215151174) (lf 720657312494387220) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781943) (lf 118754235842640) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295670933) (lf 1080949679992815644) (lf 14295670933) (lf 14295670933)) (node (lf 9002857884217955877012) (lf 1080963973644107830) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008927826794610844) (lf 720657309608706068) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3211543)) (node (node (lf 1302559) (lf 1008923970718318632) (lf 1302559) (lf 1302559)) (node (lf 46734412128323) (lf 9150539935839179931724) (lf 46734412128323) (lf 46734412128323)) (node (lf 57731273252903) (lf 972859989864153110) (lf 57731273252903) (lf 57731273252903)) (lf 3342681)) (node (node (lf 1026915284114751620) (lf 1026915279752085548) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114947084) (lf 8855446079352376918102) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192058063) (lf 8191246172719034187814) (lf 132507192058063) (lf 132507192058063)) (lf 3441023))))) (node (node (node (node (node (lf 548883) (lf 94560953106443) (lf 548883) (lf 548883)) (node (lf 56628540153895) (lf 8855446056262632734764) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793849485) (lf 1035945569153761366) (lf 121509793849485) (lf 121509793849485)) (node (lf 1080995317645164718) (lf 8781650069469870669862) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 253963) (lf 774704900767809564) (lf 253963) (lf 253963)) (node (lf 7449485359) (lf 8486511179185817124916) (lf 7449485359) (lf 7449485359)) (node (lf 9076798002144061571270) (lf 118755511042136) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147481) (lf 1071978764487688286) (lf 8121147481) (lf 8121147481))) (node (node (lf 7822230220957683957892) (lf 1008892085552283676) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228309031) (lf 117661435084876) (lf 4228309031) (lf 4228309031)) (node (lf 69825498701911) (lf 7305649324896429572116) (lf 69825498701911) (lf 69825498701911)) (lf 3195163)) (node (node (lf 2080595991) (lf 7114276904) (lf 2080595991) (lf 2080595991)) (node (lf 11953868503918561476612) (lf 112157300310092) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 131407143526599) (lf 720660609754202138) (lf 131407143526599) (lf 131407143526599)) (lf 3490139))) (node (node (node (lf 10000343173) (lf 12080701492) (lf 10000343173) (lf 10000343173)) (node (lf 7046766631) (lf 8412535051706494795828) (lf 7046766631) (lf 7046766631)) (node (lf 7449731143) (lf 1080989262411497562) (lf 7449731143) (lf 7449731143)) (node (lf 140753663525040) (lf 891809488611885104) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 3288473613) (lf 810733700873879580) (lf 3288473613) (lf 3288473613)) (node (lf 62125695672361) (lf 98964503085108) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101272279) (lf 7453277314084833198088) (lf 15101272279) (lf 15101272279)) (lf 2105581)) (node (node (lf 14563860629) (lf 1080958476085461032) (lf 14563860629) (lf 14563860629)) (node (lf 3691421737) (lf 136353669906516) (lf 3691421737) (lf 3691421737)) (node (lf 53332689952801) (lf 891794097059708948) (lf 53332689952801) (lf 53332689952801)) (lf 3375405)) (node (node (lf 1318945) (lf 8412526040109193527340) (lf 1318945) (lf 1318945)) (node (lf 125907840311429) (lf 112158642618444) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454243881) (lf 7969786161343779700768) (lf 62129454243881) (lf 62129454243881)) (lf 3457383))) (node (node (node (lf 1368199) (lf 15301640203) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 7822338320538517733428) (lf 1417261) (lf 1417261)) (node (lf 5839151123) (lf 1026943868799320160) (lf 5839151123) (lf 5839151123)) (node (lf 1859795) (lf 891817186803892286) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 123155772080156) (lf 1812127763) (lf 1812127763)) (node (lf 3557187619) (lf 918834385582129206) (lf 3557187619) (lf 3557187619)) (node (lf 51133398278219) (lf 6125057699778824273932) (lf 51133398278219) (lf 51133398278219)) (lf 17249018081)) (node (node (lf 10671595675) (lf 1008906378532012072) (lf 10671595675) (lf 10671595675)) (node (lf 4094009373) (lf 1032282) (lf 4094009373) (lf 4094009373)) (node (lf 7181459523) (lf 720658409120333846) (lf 7181459523) (lf 7181459523)) (lf 3309887)) (node (node (lf 3422904355) (lf 123156845821996) (lf 3422904355) (lf 3422904355)) (node (lf 14564253893) (lf 116556688998484) (lf 14564253893) (lf 14564253893)) (node (lf 109412288176132714901618730) (lf 1071944679627227168) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3457393))) (node (node (node (lf 81000834017446539126980612) (lf 117656804606038) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 9150539922645040398388) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307415701) (lf 1117018060370149476) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147447) (lf 972886378143219782) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312403) (lf 954848888949997596) (lf 10537312403) (lf 10537312403)) (node (lf 4094074917) (lf 1008906378532306998) (lf 4094074917) (lf 4094074917)) (node (lf 6510321741) (lf 972854491232206860) (lf 6510321741) (lf 6510321741)) (lf 3195149)) (node (node (lf 88521223397517) (lf 1032232) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033746499) (lf 16107044970) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304034852) (lf 7969849206241004863510) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3211601)) (node (node (lf 55528894308389) (lf 7896161321232462676012) (lf 55528894308389) (lf 55528894308389)) (node (lf 113263389532354) (lf 116556689129556) (lf 113263389532354) (lf 113263389532354)) (node (lf 15906676909) (lf 6494019617145101828134) (lf 15906676909) (lf 15906676909)) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 11543085067) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 9150611975841031946284) (lf 127005875364007) (lf 127005875364007)) (node (lf 1062970472097464460) (lf 1080981565830152278) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856913457) (lf 7969885246033140170794) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1433745) (lf 918820090991149084) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 1008905281033994292) (lf 11879702699) (lf 11879702699)) (node (lf 9076798002144061472918) (lf 6125057697579801018376) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140754200477940)) (node (node (lf 10256777044238822162438) (lf 1026906484061798428) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015642841239) (lf 126457528238156) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825364451407) (lf 7453232284685629177876) (lf 69825364451407) (lf 69825364451407)) (lf 3490077)) (node (node (lf 6375596055) (lf 1080989262411497512) (lf 6375596055) (lf 6375596055)) (node (lf 15369543875) (lf 8486511192379956658252) (lf 15369543875) (lf 15369543875)) (node (lf 131407143297191) (lf 765696606027989018) (lf 131407143297191) (lf 131407143297191)) (lf 3408225))) (node (node (node (lf 11074117765) (lf 12214919222) (lf 11074117765) (lf 11074117765)) (node (lf 7046766629) (lf 819754096684089396) (lf 7046766629) (lf 7046766629)) (node (lf 14966972615) (lf 1080990361923141722) (lf 14966972615) (lf 14966972615)) (node (lf 974899) (lf 909823887121399856) (lf 974899) (lf 974899))) (node (node (lf 5436088337) (lf 8855247889082935050268) (lf 5436088337) (lf 5436088337)) (node (lf 11216124826914795126800) (lf 112162400469046) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1777879) (lf 8781442887394336833544) (lf 1777879) (lf 1777879)) (lf 2007261)) (node (node (lf 10805747849) (lf 98962086723624) (lf 10805747849) (lf 10805747849)) (node (lf 171531867439156) (lf 125358687682646) (lf 171531867439156) (lf 171531867439156)) (node (lf 12986944728738600452128) (lf 972858889278717972) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3522861)) (node (node (lf 10805829789) (lf 100067101294636) (lf 10805829789) (lf 10805829789)) (node (lf 56630687883331) (lf 8265105231896812109908) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500738601) (lf 855771897110446112) (lf 66527500738601) (lf 66527500738601)) (lf 3342697))) (node (node (node (lf 1188959098322862084) (lf 1106026) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 33538124898341) (lf 8486421107193269551156) (lf 33538124898341) (lf 33538124898341)) (node (lf 14430134467) (lf 1117015860944126048) (lf 14430134467) (lf 14430134467)) (node (lf 991349) (lf 104460584615998) (lf 991349) (lf 991349))) (node (node (lf 12013707411) (lf 131951865233436) (lf 12013707411) (lf 12013707411)) (node (lf 1482931) (lf 9150503894947532996662) (lf 1482931) (lf 1482931)) (node (lf 50033349713947) (lf 7969732107153134878732) (lf 50033349713947) (lf 50033349713947)) (lf 3195139)) (node (node (lf 18143888236565) (lf 1116992771199516712) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685058221) (lf 131956428636256) (lf 12685058221) (lf 12685058221)) (node (lf 15369789603) (lf 7969741119849947774998) (lf 15369789603) (lf 15369789603)) (lf 3195205)) (node (node (lf 12013838499) (lf 131952938975276) (lf 12013838499) (lf 12013838499)) (node (lf 14497136836) (lf 8855446078252865290324) (lf 14497136836) (lf 14497136836)) (node (lf 7315742797) (lf 7453250307880231714852) (lf 7315742797) (lf 7315742797)) (lf 3391859))) (node (node (node (lf 112710479126669) (lf 7114276875) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915728511117) (lf 8412679166894570913844) (lf 103915728511117) (lf 103915728511117)) (node (lf 9003002017000365523092) (lf 1117019159881777254) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798679) (lf 1071965570348154950) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108525670547) (lf 954848890023739420) (lf 117108525670547) (lf 117108525670547)) (node (lf 93091568025196665124454420) (lf 1008906379203444790) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6241755165) (lf 8781623033578455236620) (lf 6241755165) (lf 6241755165)) (lf 3326221)) (node (node (lf 121506572230805) (lf 1080976068271767592) (lf 121506572230805) (lf 121506572230805)) (node (lf 13624729795) (lf 16107159664) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820260004) (lf 891795196571336726) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3391829)) (node (node (lf 125906229436579) (lf 8855392013067104190508) (lf 125906229436579) (lf 125906229436579)) (node (lf 1679437) (lf 1026938369496268886) (lf 1679437) (lf 1679437)) (node (lf 62129856929895) (lf 8191147093527231856678) (lf 62129856929895) (lf 62129856929895)) (lf 3441021)))) (node (node (node (node (lf 1597587) (lf 94564040146955) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652230) (lf 1116987273641803820) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465227) (lf 1080981566769725526) (lf 5436465227) (lf 5436465227)) (node (lf 13577312605488510992432) (lf 8191264189316566958122) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1695879) (lf 1026906483658653724) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 9150611980239078457396) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882133) (lf 6494001586253917896712) (lf 66526426882133) (lf 66526426882133)) (lf 1007723)) (node (node (lf 14429642899) (lf 1116978477548781596) (lf 14429642899) (lf 14429642899)) (node (lf 135802505322647) (lf 13691240524) (lf 135802505322647) (lf 135802505322647)) (node (lf 123160269340878) (lf 7969786154746709934100) (lf 123160269340878) (lf 123160269340878)) (lf 3244321)) (node (node (lf 12819112095) (lf 1117019159478976552) (lf 12819112095) (lf 12819112095)) (node (lf 14295867589) (lf 8855464088253328293964) (lf 14295867589) (lf 14295867589)) (node (lf 1071983720075411622) (lf 84669375315994) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3375461))) (node (node (node (lf 13221798021) (lf 14227767307) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 12080332852) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 136347495776346) (lf 62128917192781) (lf 62128917192781)) (node (lf 811091) (lf 972874282441506864) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 7822239228152575868956) (lf 11879456909) (lf 11879456909)) (node (lf 97318457409680) (lf 123157516910646) (lf 97318457409680) (lf 97318457409680)) (node (lf 1777877) (lf 6272559594774731063308) (lf 1777877) (lf 1777877)) (lf 1810621)) (node (node (lf 972865490509791368) (lf 98963160465448) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 104466222563498) (lf 136353804124246) (lf 104466222563498) (lf 104466222563498)) (node (lf 9445746397716005191840) (lf 972858890352525332) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3309875)) (node (node (lf 15100813469) (lf 819749697295401004) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821735768159698950) (lf 8855401042256591503444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030211084387) (lf 7969885240535582031904) (lf 61030211084387) (lf 61030211084387)) (lf 3457387))) (node (node (node (lf 106507) (lf 1106046) (lf 106507) (lf 106507)) (node (lf 90673421238059478307651620) (lf 918833288486420532) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 46734814781461) (lf 1117015861346893920) (lf 46734814781461) (lf 46734814781461)) (node (lf 2040053) (lf 999906875724660804) (lf 2040053) (lf 2040053))) (node (node (lf 14161207443) (lf 918820091930968092) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 954863183674900534) (lf 12282388643) (lf 12282388643)) (node (lf 104576584816600607743361050) (lf 7969759128750899150860) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3350935)) (node (node (lf 33537051025429) (lf 14362001448) (lf 33537051025429) (lf 33537051025429)) (node (lf 69823216672815) (lf 15301689444) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876069) (lf 765694407004733462) (lf 1876069) (lf 1876069)) (lf 3260743)) (node (node (lf 15235080355) (lf 7896125292435443646508) (lf 15235080355) (lf 15235080355)) (node (lf 14497136776) (lf 8855464092651374805076) (lf 14497136776) (lf 14497136776)) (node (lf 7584194605) (lf 792723701350400036) (lf 7584194605) (lf 7584194605)) (lf 3252619))) (node (node (node (lf 112711552835717) (lf 1026943867054456843) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709976289488486564) (lf 1008905279020679220) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232775720983) (lf 1117024657439916144) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130775) (lf 972888577166475338) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295474325) (lf 1008892084881145884) (lf 14295474325) (lf 14295474325)) (node (lf 1098981675319574692) (lf 1035927976967716918) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14832804045) (lf 8781325800401094754324) (lf 14832804045) (lf 14832804045)) (lf 3293455)) (node (node (lf 8117414157133615939724) (lf 1026937269984591912) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15235375299) (lf 8486457149184428113996) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 972859988790345750) (lf 1892455) (lf 1892455)) (lf 3359063)) (node (node (lf 125906229436549) (lf 8412679162496524402732) (lf 125906229436549) (lf 125906229436549)) (node (lf 42336231399437) (lf 8412724221582542372950) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324303) (lf 7969849215037097885734) (lf 69826438324303) (lf 69826438324303)) (lf 3359103)))) (node (node (node (node (lf 1409359877) (lf 94565113888779) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241189) (lf 100067638165556) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302214727) (lf 1080987063388209242) (lf 5302214727) (lf 5302214727)) (node (lf 1153054011731837104) (lf 8781623050071129653290) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 927837191354318982) (lf 774704904928591900) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040452263) (lf 9150620987438333214772) (lf 16040452263) (lf 16040452263)) (node (lf 123709622509781) (lf 747672311913824264) (lf 123709622509781) (lf 123709622509781)) (lf 892989)) (node (node (lf 118209782145171) (lf 810742494416699432) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107989974220161174) (lf 125358553464916) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122609909481630) (lf 855765300040679444) (lf 122609909481630) (lf 122609909481630)) (lf 3162407)) (node (node (lf 14966579355) (lf 131949851967528) (lf 14966579355) (lf 14966579355)) (node (lf 14295801989) (lf 9150621000632472748108) (lf 14295801989) (lf 14295801989)) (node (lf 62129454243941) (lf 7453232291282698944544) (lf 62129454243941) (lf 62129454243941)) (lf 3506533))) (node (node (node (lf 319495) (lf 737291) (lf 319495) (lf 319495)) (node (lf 11745468587) (lf 12080463924) (lf 11745468587) (lf 11745468587)) (node (lf 1728595) (lf 8486529217773582450784) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 972874283515314224) (lf 2007219) (lf 2007219))) (node (node (lf 792721505079361672) (lf 112160655638556) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 131953275027600) (lf 131953610063926) (lf 131953275027600) (lf 131953275027600)) (node (lf 16711950553) (lf 6272586616372495335436) (lf 16711950553) (lf 16711950553)) (lf 14093884496544902529086)) (node (node (lf 118757994430600) (lf 918834384642424872) (lf 118757994430600) (lf 118757994430600)) (node (lf 104465551409306) (lf 15435874394) (lf 104465551409306) (lf 104465551409306)) (node (lf 1859683) (lf 7010456384819777716246) (lf 1859683) (lf 1859683)) (lf 3522869)) (node (node (lf 1335331) (lf 112161729380396) (lf 1335331) (lf 1335331)) (node (lf 15503909063) (lf 1035944469373599828) (lf 15503909063) (lf 15503909063)) (node (lf 109412288176133265261609034) (lf 87967910199328) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3309935))) (node (node (node (lf 1155085) (lf 1008922873824018516) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 8412670159695316156468) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400632852) (lf 1117018059967381604) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 8781560015069509140550) (lf 2023543) (lf 2023543))) (node (node (lf 46732801122323) (lf 918820093004709916) (lf 46732801122323) (lf 46732801122323)) (node (lf 1482805) (lf 963870381855916086) (lf 1482805) (lf 1482805)) (node (lf 6241869909) (lf 8781442889593360089100) (lf 6241869909) (lf 6241869909)) (lf 3383707)) (node (node (lf 51129505521677) (lf 15435874344) (lf 51129505521677) (lf 51129505521677)) (node (lf 105015575691422) (lf 15435907174) (lf 105015575691422) (lf 105015575691422)) (node (lf 57731139018789) (lf 8191147084731138834454) (lf 57731139018789) (lf 57731139018789)) (lf 3244363)) (node (node (lf 1351717) (lf 918828889097732140) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 8855473099850629562452) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177957) (lf 7969903257133114802212) (lf 16175177957) (lf 16175177957)) (lf 3449251))) (node (node (node (lf 918828891648401540) (lf 1080989262411497483) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707709976289488437388) (lf 1080962874132348980) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 103367511432038939215151126) (lf 81372115501076) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577650871) (lf 1071975465952673872) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339626117) (lf 1116978477548650524) (lf 99516339626117) (lf 99516339626117)) (node (lf 1098981675319459988) (lf 100064014712886) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1826911) (lf 8191075026037589147668) (lf 1826911) (lf 1826911)) (lf 3227927)) (node (node (lf 2214846491) (lf 1026938369496236072) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 954875279644983372) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 8781623039076013375510) (lf 61029808136231) (lf 61029808136231)) (lf 3359067)) (node (node (lf 1026919682161262724) (lf 94565114265644) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 100344827939107644646129676) (lf 9150593984532266614870) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507192058031) (lf 972868784883367974) (lf 132507192058031) (lf 132507192058031)) (lf 3473791))))))
set_option maxRecDepth 524288 in
private def p30455 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d243b542cb8f160b2a3dec78b0f7d1eb63c587ac8e331ef438c46cf8fce1b3a3a7c7e70e9d1a8e3fa86a28fd31fcc35147d58fd61a8a3e9c7e90d451f363f886a28e6f1fbc351463d8faa18f238ec7d30c791b4e3e6863c85971cdc16541c98e3a0722004c6d300111b4636880088d9f1b3c00446cd8d9a0022055c0ab00763d22798c0c7007a3cc2782c4f91e093e7e0bf8f9e9ea7011c7a94f598d323d62360c6950d813e8e33a8f1a8fa30d243e846938cae1a4a762c6571d8915be32c856e85f7197417d42fd8cba0bf2108c0470421085602382148427011c1094217808e085a235c65b08d5048602281208adb19642b645758cb215d22b8c6590ae115ce32c857288e3196c238446d8cb611b2234c65b08d111be32d846e85f3197417c42ff8cba0bfa17bc65d05ed1a3e32b868e8d23195c3484fa18cea3c3a76dc65d1db53d267a4804c9f3f0164062814f02853e7636586b88e571f2439547318bd209da346c4ad0cee1a32390c7310e411c9639281a89f3717a420443c580920f123a3c78b0e8d3e661108225194d1c163f287049f2f0c2c110893c9f2b11dc2928b2c9f27030c0854f91824a12327c7c11501b53e360e581fc9f17046c2464f89877e12327c3c3671e713e163368eac899f0a6c30444c9899e13247564f83897a14f27c0c0bb013d10d61de84349eff1c1c3a94f7d897a14ca3aec7e70eb93dee147809e9ef30ad404f4f35806201f2044c0891e6a04327bbc0b71ee9267e4ca89990bea267a7bac0470522027a3b2c091057d019e00e80668de3022437887e50eca10ea37cc6f901113dc67b8840e9ee700c403d4f7186d20fb27b7c5271d71014601d80508f9f1fb43e7863c809f00ec0274f6d8a4e10f23a2c7bd0e891bee04486fb03593dae14a86089ed3062402c8f688ea31f5c3a8475b8e921d6a7b4c35902861d1c3c5870a9ecf07340fc4eb9811210f475c86f09ecb0a5430e4f63871e3ada7a4cf4903513d860198f5f839607e27adc03b01463d6a7aec08d056d3d6e031804f0dd31b843744f5989ba111428084d29e4f011c793423d80b608f27abc291056d1c9637f87168ddf1dac3a486ee8ddb1c943c586ec9eab02dc13582b69e7f02dc1358f3e9ea70a441084f518d461f6c3f687ea8dbb1b743ba4f2785223c9a7a7c7fb0f031fb43c047dd8fbe1f7237bc6f701111dee3bd879510011dbe3f6876e8d8319ac28386c09e6702d479947f78ff21fdc78b4f4d8866146a79dc0b31e753d2e0468f2a9e931c5c370c7d70dc11b9e3f386e69d5b18f43518ead0f993d1e7a186c09e8b193c78b8f438d463ab43fb4f419d2e1e5a79fc02f00f53cf6018807e9e77009403d46d78eb6022436b86f88de71bcc0444f3981120ecc37987558fae1d5279bc42b0a3d0ede1b3847b076d1cc63f387308deb1bd404446ff8fae1bfa79ac6ff0fae1bca39ac61116691bd637a870102150abe04486110dee0abc36ac6d50e693cce0b88f2a9e63061c085471f8fca1c7a383c7e70e0d3cb60d480890df73cb438940e58352039438a87e70df53cbe14e83208f671fec101c7ed0f6507ee0fd800d04053cb63f286f09e5700b403d4f29808e0a74793c1cb04211f1e023829d0396084a36dc6db0f8d3c9633086bf1d333a6434546df801e00640fc46d98fee1ff436f86d90f821e9430b82210b053c8e4e0849713850aee05d82ba9e4310bc28f4f1f885e14ca78ec65b072e13dc23441d783aa075c3264f1b8cae12d434646dd8dba1f8a78cc11d06413c5e3308efe9e2b0d4407a8f138cba0b3417c4f118cf23bca783cf070a593c3e32b86c50d193c360e8801a9e1719b43604f09869a03d432b82cf05f13c1e3b787ed0f1d3c160da8f0381ee05d2780c65b0892129427c80f708d53bfe34a86c08fa3196c16780fd05f11dfe3e8863c8ee31f7c3b8470d8efe1fe43864efd8cae19d43474efb8eda3be63fc877e9def1dfc3fc87d89deb02f415b4ef38cae1a32778c63d0f061f7c3e847778ff21dda777c33906760b6c122473b8fbe1cea776c29704893bae34a86bd0c2a1fdc3fc87c09dd314ac3c8c7dd0fbe1e42773c6590ada1acc23441cf839e073419e4ee586720cf40e68ee385320912247c36f091d3b86214836f07d91a4e36386929dbf0d2c19e4ecf9d9e1a4276ec7570e031ef43804edb86920b3c17b4ed9812e006a76bc5d31dab19442b38ed38d461e6c3ef87ee83a3073c0e8864c9da310ac1f64ecf8cee145a766c61d0c4e0a54765c433013d3b2606884529d8f13cc2074ec58cea1a42761c01706d60db408382f30c9914be281852e9d8313cc2094ebf8cae1a4a75ec2bf1d7702640de4eb98fca1d9228cc0e903d6006a247c42907c9122624786430911145e28c809b0a2d3ade0fb81ef00353ad627d86b89d67138434c83dd0b9e3ac62688eaf8d461dfc756c7f90fd13aae34c85cf07ba170a754c7db0f331fb43cc4ea784ae3a96351872b0f921fc2751c4f30d713a8632586430336067418f4e9f8d3213841ee84d69d3b13742694e9b81a203640ba4e998fb23a5e3fc87f69d2b03640a54e938c8e190c2cc8593053e08425dbcbb7179e125c5fe4bb78932126c5db4e91868e273a747c44b089a006a746c4dd0d32140422284d09d17175427383fa9d133a241958ab309322ada744c9570932256a345c64f0d15) (ReplayFast.packedGroup 6 0x10dc3f850c7a0ea14b2862d02f20b1430e25d8ef2895312a481650c186fe42fe31e90bd8eea117285dc3dd1d1942e627d840ea16f12dc23550b58bda1afa859c0dd02f142c633d8f888e2313c424f900882c31a8c3888160a15f150c2b150ad8b5a158a855c3dd09a142a6221845ea14f3f742df50a59e861afa851c4430a063aca374c77508bd019e28184d2809f007402786e900cd428636e845ea13f1dfc3fe509d8886426e7f28736a13340bc22e50978c9e1a2c3ed87990f2a18c42b15095852e074c1095093852242460e58212a11f1a542e885f50f2a1fec84441d983b2076c326508d8d561a9416d908b8c9a076c19e4e599d1a126428087810f1e14b26dac05b05061bda6d9cdb30a4614a46da4db39cb2149c6d950898cd21afa843c0bd210b065c04f5083817a42060cc809e995b420465682251be1420611982210462327a83fc5d320b51fde3fb87d8a0fb150c1da507b8c2e1b6c3f050799e9e134a032c3f500c91bb612680630dda08f283bc187018e050a83ac7930fd141ce14c809e811300f40445071806e006a837c55120db19f4326472180e209ea155c28305561c8411e506b8ae617942f38082a0d3109c2bc83b2a0cf066c0698120a0cb16fc831c35520c308dc19b45f78f0e20043c287af0be21594160c62b0d790ae6160808f0571143e28785f70d7924ee27d807902f524ce8308933127616b454b49338b6216ac4995061955224e42d78a94a0bf0fc429544bf897e1a4a82ec3091a9d416e2a08562a0b3110424a845ea0af160c3c68796a09f110482750558d42125428386c120a714b4828c7931001413e24a86c108be1dc43fe504d81ea0be2825c5af0d1541262788468a08f19e4822c6c50d1d410e2f886bea08311a481fc6470ad940f63d78ff8a0770a641af50398c863bca81bc561206b1e6c3da50338d8a1ae2818c6490ae540be3ba87e8a05b19dc779502b8d8e3bca814c76f0f32158431b845c9ff3172c7fc502783e60bf2812c2cf05f1408e2e885c38fa61e842e15021823a407e33f8490a03b0b347ff501b8cfe0c7a80cc44908d9405e1ce8470a02b02f429981991d99404e36486b8a0231b2429e500f8ee21172806c7cd20171ebc2e05009889211aa803c2cd05f540163d08726a00712c42345001874615ca7ffc67f023a0c7a7fec1f31db53fee24985329ff317c42e14ff786aa0ce27fac78f0a553fce33f811d094a122a773c39d1dcd3fc62a7801a9fdf1ad4355861c9fdb140c26a4feb9f7a3fa62218fe78f063f963b8845e9fc70e642094fe1820211ba7efc54f0a9a006a7eec7a10fa53f6e24d845d06f6104a7ecc05d00b6172c2e14f7985663de27ebc34b0d713ef626f8fbc9fab06e40d8809e9fa703dc2354fd181c205827e7c72f04b53f3625885329ea33d443454fcb8ec21e127e4c1cd04893f0602e80571f813f1e02e805b1f7d3f163458fc38fba1ed27e0c43707f93efe2a185c09f7b110c26b4fbb816a027a7dcc00b03f13ede35a86b708111c762c187a70e39388e1f483ed06d23b026acc191031e35626afce23031a357a089c03d08f60edc76e81129f6b056c0314fb3850a0d623a3c74706b13ec627a817a9f5f009403e4fad8bd210427d5c309021514ee25e85358a761aa429a4fa98d2606f20e8c64d03a2006c2a682008157060c05544838242120c09f4fa7894e14ca7d2c55f19c53e4e1cb840886e70dcc1b8864c9edb0b3417b4f5b885e0f127a4c0450342027a3f9c35f069a1fca7a3c295056d3d160c481429e4b0d7c3f9c2d506791fb616f87ec8dd7018c3f986ea9d8706947614f0b8942112478e4ecf86c60ec2765c0cb02410c5e18b830f0c993b0e1508eca84e714a40d5427184e609c435c4ebd83a207f274ec2a10c0d09e61b183b284eb09e435a82749d230e642b6417382e601ea745cef909a10db61b6836b0c991fe6150835e8feb1b1475f47f38e3206a23f8c7e90f2614aa3f7c7630fd11fb612381f8864719fc18e431b8636191419147238e461d141ac46e18dc200ea3f5c6951e8d1f9e01a8ec28a3303e428c47e588363db21dbc421076d1f7e34a8f448faf015c7ad47d58cae3b3a3e4c0bd1d791efe0c08f9280cf015c03345c78d2a3c92026c6951e1500ee01d804c8b8b1a5c2e345c38d2e170a2e0c6970b8916fe34b85c08acb1a5c2df44d98d32136226ac69909a9134634c84d0876b19442b2414380b2050a0a2c05902890ece02083b280c7015c03143b180820ec2104c041076900fe01f8208822700f4089410d807a0432087c03d021d044601e8110821700f408543e180ba0f82032c05700c91ede21b8e8a85df195417744638ca6118a230c65308c1117e329845e8d7b1a5435e44d78d32135a269c69909a51ec634c8e9c88bb194c22e46bf8d2a1afa361c6950d851eae74888ce8acf19442b345618ca215822b1c6510ac51a3632b868c8eff1f7c3bf41c98fbe07223d2c7df0f491de63ef87788f371f7c3cd47958fda1f52368c7d70da11d2e3eb87aa8e831f5c3a046cd8fca1b3239fc74b0e7d1cbe3a5872e8e231d2c38847938f2a1e4a3c3c7950f0d1dd63ca87748ec71e543b1470f8f2a1c3a3d7c7c90f6d1e9e3e487a68ec31f243b0479d8f921e72369c7f90da51e863fc87b08f1b1fe43d047498e921eba3c5c7490f191df63a4877c8ed7)) (q (ReplayFast.packedGroup 6 0x13fc7e082191102207c2ef887d03d2096c3938ef909aa21ba10cc82904b213fc7e086550b92015c02d869722c6086410f81df0d463f3c441421f80b601746e7805719a61954318915707de08ac041802d043d08ae02e805b00b2363402b8cd302da087e1758d108433458c414825922c2177c32a84ff1f82455c02e8057115608640478245001a073410e80b719c63344666821f194d08762ef805d00ae08744058ccc843b177c31883ef0b92016402e80b3010608740b6833304550866414865504b213fc7e091571156458c8b085df100e15ec0fd82188af7016402b805d1982067c4558cd10c360a3c6718ce5048a15ec00881db10963dec21785968433015c02e8ccd19a2177c66d8219194d202e423880e900f22ac2ef863107de172402c805d010201fc0068025005e00b41228299051e08ac10ecd8b1b120874653422b829a017402b805b02ce08ac10e880b100e208c653c80b03d2201a10ec21d1922088c6e9421d84320874653422b9b9637d46878deb1b3e326c115801ea2c720a431883ef08560fa28b0c6550c6213fc7e091570d2e0fbc2e488210bd6457e3e6915d80ba015c02d872b0ec21ebc12d83ff0b82077c1bd853f0ae1455e34b85c90bce178c43f8fdd1f8d3f061a1881f1107172402c805d110620842ef881d1f8e1ee43c384d5102d220e2e4805900ba179c2f1887f1f8e1ee43c384d510e1207e44085e3103d096612c882890db0d0c407425984b22142423c1e9108d217602e886d1d1a21ba421c645066d200e1a28343100520fe0f4825a906f12dc23442598b9218c412c88370bce203a41bc6310b92017402b805b10ba17043dc87630f0e3f041ff883f108e210c1bf86b30d4e14cc2588836907f016402e84ff09aa20fa42ec543108d20ce77c84d6902319547ee42598d2e195402e805b0686408c02e805700b63a9412c86110e531f343b083fc8c6318c42f288328c63211c2e4805700b618c439488110bc22204410885b9f8e07a41a18fcf0f75204639485c900ae016c40881e90686216c411c25b200a3f1a394c5e30bd22172318c631104617a441946318caa172402b805b03d20d0c12d872f0c62172402d805703d20d0c12d87270f423f1c394879b0d4e158c2cf85ab10963bf444148238caa1a9c2e4881f0d2e3f1c2a187b50f5e1e6c8ac88230b56455a8adc2d5063945662608ebea15b079c85651578f9a0b9c2b146318c621a8a8aac4a108d1454e2578488a2a30d2419b514f8522085a8a6c015001607fa0b9c0b502e5452e0e58214a29319242cc40ab8c960c8200fc01f01553d7e0148f5ea28f0b3c1a48338a28b3b2c09f5143886645060d2851aa27f00cc08348d789be235a89ec37f20f92e5e5cb913d0baa174c5ca513d972e31742ec8ba2972f172c2e785cd172d235e27684eb11ad44ee278846aa27319bc332866b18dd44de05e8534a26b19f42a58592a26702ec15f5131867a097c7724f21890a3c82392c5290879031e0638151014a1c927d7c0b31f5d44be0e681fca06319341b68fab8aa6006a74cc6611d321af2776c4e50936425a455c1d31dd91c960c087251f552276215851a91330d3c8184887910e22ac44c81e7113922ae0f181e51155221e443889703d22222896c2b70bc60afa854c4f506a61b24854512ba2562c7424b8b50a257125424c8b26a2532acc55b84951561180e0d0835e8c03180404e8602a0af150483f85f320ad449e2ec8560a24b0b14756512389ee11ba890c16700f9447e26f844308b941d683a85308dd702943754cd180ae0174668511d8ada446e323846e8f1714443c58702a23317cc2c0404580920114323864109211b7636e868aa22f0d340a551158c8a1242854c5e30d71071626f90a8838707140e186d2a2271b4c3ec40038eae1d5438086f300060432888c5430b9a158a887c54b0add4436323864109193ad632e8eb4a21715042b0459b8b3619042cb51058cc21af2743c5e900f2104a736c1e90bb6159a703c5df0ad937f626e87ea8c0f110422e457f8cf244122bec049008a1124246409389821a4426080930cea3afc362857d1091024e04b80930a3515f604b80950092011c2bb86070afa38146fe85791c0d15f62be8e6b0af639b22bec57d0afe3a1a884c047008a19e416a832092770d4c49d4eb586a23ad2883c25f056d40c62f381f320620bda882c047008a0b3419051038092011c880c54b0b313ece0c18fb2a1ff091416a875f86960ce2370c6e10ed11d46007801300323a3c2364387882e0fc41f083870ea21d7a87ec091011e182287dc36907c93cb60c18f2ca1f3075c10842b184660ac287bc07b00fe43d61a68eb4828b13340a246ed85061bb2879c0b502ce01ea878c18d01863eaa877c44f06ee1932310c6210d4e18927eacfd521b943b63e687af0ac943ae3d78784a1d3011c04f50e78cc61a2a872c44921c719fc32650e1896a3c7286fc5430ac1437627a8538a0e7065c83950d98b96140c86c86370c5a436e2b287b30d79436628185cb0bee1fba86bc6610d15115e31b84570769413e272904ea1ab152c2b650d38cfe121a868c5d30be2150c81b85648fdf137428184d08f6f139c3f787b6a19f17bc2a28564a19b0e3c1d0801a806300c40414df38b7a37ca865c77708fd37e633885451d5935a66b4830b1bf1403e1bd900ea193) (ReplayFast.packedGroup 6 0x41c1b4837706ea0f6c20986af0c9a197c6fa8a6314fa2a2449b8a93154a3ef422d8ef720953f061f6837706ea195c3628fb58c9a19d4267861c90bb217472b4fa58caa0d14070880f1fd62cf27bdc6c50c4d395e1f683691cad3a1e32b90329caf104c35486269c2f214c4254df58fae373c519485d87da005c0a581930282003c1b48377046e0f6c02f8263080e41ac42e8e131bea385c34f8345194e231446988c91b9615ea70bc655101e374e5a488c916ba2c7c6e98b3c9c271b2429c4df590e237664668b4d16d62c8c5a08dd38af61c363868fd090bb08dc25486c5198628fc42e869f10a6373e51b8a3b1f7a372e2a1900b0f0936ce31f875e9b630a647ea4da38936118a6cfd1450279366e1628df89b1b2ca443b8b248b8b15142fa85c49b1717c42d58e989b131a5c329891318ca03842e590c48b6f16dc35e4d5f839a15ca66cc6ed101e33642e14d59839a15ba3f1c7750fc6435a698c4bb0a6534463b68e971981343e2f885c69a13203c633887718c52f6e2d58c7c97af203c5eb887717b5300e4078c0310ee301267ecb5d169223240708ce5a09e2cba66dcb2316d62d3446680e1209e2cca66cca990be22a5266ac7ff0d7d057651c88a1146a413c0ae905499a70e9c668c1f50ae533361cc83d290ef1a5443b4cc98caa21e2661c64f0ca6299a660c5f3211132fe1d38412988732dc40ac8150d2e203c3e68c43207a311a653cca7196f0d144634ca7969219544074ca58736006a648c5f31d31320634b900c98ff124c3484aa18b961f343d78ff904322a8263ec6950f2a1f6c86b4bd99f86439a44ec80f12ee0cb45ec481190221a5c429880f0f9a2f6c81e8bd6910740d42b148818b96318a43fc8d1065a223243ecb69065a258243cc80f0d2e2d745ac88779ff2172c7ee4871868a2332436c7db0d15218e329885d947e203c51d485b82720f3409a485394660d14460484b94be298c423c651101d208e1a2880e90432d6c40fc3291571205e40b85d3121d20761948ad69037033408348178b96173448848158b961734621480b96461a5c4058b1e9023172c2e68bd6901f1a5c405c5cd0a864032403c0e102c2320463f852718f90586329834501c20582401cb690fcb0ca455e471998e2174c62f445b89261c6429185291b66116c67f47198e32395c2928db08faf28fc2e68a3a8fab126c24a8a728e5b290c39685af1255170e34b85c28f7f1a5434b8aa68e5b290c51f8a3b148a435c2a18fc30b811ca62208df88e33116c698852519f91bb63768a930b962a52376c5d30b9a2a8a241c1a309051b8e2cf9056870f19a488c42b1850a0ac21b2c365070d063e05386ec8227063c08946e18ba642b2318c5cd227918962f890d8828b062c0a2461b8cb643922fbc5cb0bed17ae14990868b2f00847da457b89ba3fb22afcd591abd14be36486268953178431343b7815e1f92138c041076d007600e87d684cf1a4c3ea425989ba14ba115c4f12005088e0cf889c843f13ec743421d8b9a41f210cc5cb219d078e1a8904c810f167c83f408589ca4162041c03d0f7d00ee1679150803f1b1c254400184b220a431883ef0caa172410c821f0d2e000401d8083003e015c02d805d19a618c42e485e704ca21fc6668fc70f721d8c7d283fe8107000401d805700ba178c02d8cd310521a9c0418ccd039a091414d828f0c49020e2ef85e3101500ee41482590432087c34b863107de19542e4822b003e177c4148259043208ac000863107de1acc353805700b600ec042808300ae016c66a8059197e33641758cb702ca330c29c8527103607a443b408587d20274122801907d500ee41482590456200c01d800100ae016c41482590456177c0fd880b1991020e0fd8cc880d302741f3403b9052096410c822b1156087c31883ef00d2027414d83e706de00ea034c8ab0c620fbc122801907ce10b4214803b8d2e172402e805b0b36212c40885450b81000641482590432087c34b863107de19542e4857b04ce000400fc8210bd60d0c8af4001803e1acc35380b50a7202cc05b808f043e099c31883ef0b92017402b805b0bbe0004034803b1c2e384c6d185271036216c43b403b811e087c4558245039a21b410e4001810a000402e805b0106003401782451c2e373c6528e131b46078c37087e4803f087c133863107de1acc2e4805900ba3cf403f802d003e20842f5834322ba1e1443884d71f7a10fc2378862803f18c41f7807f005a3cf435985c900b201742ef801f068620747e388170f721e1c26b8fbd087e11bc40a401f87de01fc01780250102053434b8655010a0004043805900ba015c02d801f1c2e36346e78ca502ce078c6d1803b0dc61c640d585270e51007e1f7807f005a00bc012800d010222ac1228299051e202c0a6805900ba36246e98c911a12372c6ec81670446007c6cd42678c621acc35686a70b92017402b805b0bce178c138826710fe373c7e387b90ec60ffc2af8e188af720a412c863107de15ec04880b307ce0da41b783d28af718c41f7822b1e7a01fc007802507ce10a41e943338c960cf20f1c1e703c62072115c5e310a5087e31886b30b92017402b805b1102207c2ef834310fa07a412d87270e5a3be43b183ff06f60dfc430821f10f212dc234844910b9087e35986a71f99086612c88290b92016402e805700b6))) (q (q (ReplayFast.packedGroup 6 0x30dc48b86950886038439b87d30ee23be422f846109a2124c1bd850d1822122429a812907a124364078877122524062538486913b10b430248158926121a181c3030caa245440a8bd7068a339447448158d2e195444e8815068a24344858903121223dc170cff90cc2150c22187b505c21dfa44ec655113a172c488891b0936240431284431226150c40785c10f6a25863b882e908bd240648088f91ff219842d58fc4923723fc312891c92231a5c32a834501c234246408737093618dc7f2489d92c2246c44e891092c319541a280e11a12203c24d8c651fd2309a48ac655122a2f8c5e68be717ca2f044778bd50d2a0d142e985ab0fa631f477c849309321fbc5da8329087e434c56b49158caa24546288c4f1882241c62685d30b560d1463e8493092e2fec1948489023a2bba48ac915151623ec48c891712c2243a545c655068a03845458aa309362aac34c909c955730e45ed8c24954731d461b8695203d2a2e2e98719184a2894630491598e630d448a8c71144b21fc221849b1fcd0c0e66187bf0dda2a8c66c830314b623f647e8a6886072aac5428a8f151a2a2c4548a770a863fe42f886611faa110c3da87af0efe124c24b87ff14da1afc2448303023a2892555caab1fa2126c81e8fd51bea22c281eca790c4a2a627eac5430b5617043da87b90fba1dc43c390d70d162a0c3168fbd02ae117a7e8ca810c4a2ab2555ca7f15562a546e5cdcb10fd2a8e5538aa515262a8c53e8a8914c62586330849b0b5625827dac655101e232267fd0ef07d9205e0a98ee11fa2025c04d83e3209a33fc40b4d8986f6118267fc39919fd310e0a0875e9807152c7e348178d8e1aa4120823f1dc208dc1ed88170826017c03b801b207a3f5432a8c431022300c7da889d16b1300e32a8e57101e362460184511fd940f651f8b2310e2195416e8b6b0d2a2d9c81e8c41120e30742e984430fa6058477c814109a21d7c286835f0e5a2fea81ec69510e219545a0887f0f0e1fa42e98b56902f1b1c1ed837b102e3f5432a8c43102240f47da889d1222309c0709056a07b195434b8e57101e31944898c2b0b9640f240bca3f164621c432a837b20aa1a5440b8c41120e30748228c4c902f0dec438905520b22d0434a865510fe110c3c187870ee21fa423080e1102d416661a891520af21fc2218efb08c1415632a8c731872246463086992089413632b834b1dc21ae42008cfe9fd33fa443f4c438caa310a822c5d3207b03842219033a05e118280fceaf10fd40363bf82c30ebd402e2a28c80a00719a42f986bc91fb29943128a5c913b19542e68543101e17041a287b9113a23f27f6c677095a121a7f5c36919fd3f761ae831e9fab28e45228a410c4a28da7e8c3ed06d23b8467f4fc78cea164a7e0cb670be62d7a7dac62510ee3e961a288c49ef70d144674ef78cae19343af867906bd245648a80e117c539664b18327157d395e1a288d28a4f340c69d85271a6937d64538625115d33fe26083ce99cb239c47a862511e109862f885f51539054e0a9842d04c21aa430e48238caa234c4118b5c994b2d345b48b2316d6202c5a049618d16110c7e0489d8f0e21fe22187ee9017110c3f7849b1dee435a22dc4510c99098621683e30136025c13083358d921872130c62104c2104c1a58e87047e3b8411b83db10160cd443f839908b5208622188211f79116e32a8cff194e0b7422d875f01a62274249912b0936122459b445b86aa0d7c396845a913b05047d2487f86963a1c43e433584c2104c1a58e87047e08dc1cc8e1710fe0d7c396833490ff0dec70b885d05ba1d7c0a08df490bb29f45448aa5154e110c24d87ef10433bec22e480b84c2104c1208ca4900714345fc472d88a2047c80f445b8caa329c43f8345101619541a280e1101e33945ae43358e5a28e20a9c23707b60fb4009837706d20cd40a98261056a097c7bc8e230ae6258435486af1cae116c401835d1f8d200e120823f046e0f6c87f8821048208fc87f880288b70fb400b800f020e0da41ba80131dc208dc1ed845b113a217272bc3ed06ea0ddc72b83311f69395e3af8db38c8a41124b0c3ed06d20984209415387da0da41bb856d02a6098c72b489d847e027c8398195222a1d7a0a9c34b04820fb47bd833506ea004c11f8ee1046e0f6c13f8071080e027c4b08153034e41cc0ca875f21fe19142488db3100622746534db3947228dc5218e591469054e1ed83ed0026005c0078107066a0d2c7bd827f080e08fc038809f12c208dc6d9835d02a63f1e40188218caa20841628ab9104622ca0a9c23702a53f0677b87ee9b67090411f82370ebe43fc16181531006208632a8ca7104233fe429880a90431a5c32a8821118a234446988c9088619842a18ef10fdd208632a8345101e20820a9ccc3147e28dc4508a3b147229146fa8503101e054c0ab8cfe92c30d2c3648e130d7241cc6d9489d8caa22744078345118a234472c88c2913b2cf45ad8e59165d217651c8e170e5b1f543eb872d1475116e70b87d7147628e422d872c866b0fb400b836906ee08dc1ed8141066a052c0c9885d04c2097c71185731f823f1c32a8573046e25847e8885311393f464b08017001e041c11b8ca708b63e967d2887e92c3005c007810716462dac4668b4d16ae2d044b0850301c2079c6864fcf865625827e3c017001e) (ReplayFast.packedGroup 6 0xcec6e9c33d05aa1fe41af82b30c41206e1a58e8702a63b840a0903d0296413440d801705ba0fb419b809d06aa0d7c3968dd310a628cc59190ed177a2f245e88bd3175e173428687dea1db1954872cb1b163e2ca459385030b9a19843f54dd38ca605746e98cb70fae2d320b0c5cd02c11f5e59d8b2d16922d4c286866b0fad374e1ed815302ba005466d880719d70d1472b88d1123a2312403c6970ca607fc13e805f1ba617343f488070f0e3ef4462415d82ba28e23ebc5cd0fd505763298a37146a29143eb85030cd605743f5486f833a052a430c5af105b1a5c2a185cd100b3b4c2b147218d2e150c2e690ec8e1b3de4390809e80af016402b886f105a201443088710e1a3ef266fcceb19be184c6785045811a411286cc397043d433e33d859ca18b03dc23750ad9d1e11a4235836901de006a233c36908ce006c0a48178a10f14fc2b6507f89ee0e8c20982630ae93fd67478ff4a0fb19ac28687eaa0d712dc120801320b23a3c78e505989ee0e9403b8412a0af026c1af47918a5a1e44345505596823a34599487190e228fa826c193037a41160a58091002e0fb25f7c50717dd40f6005800f2043052c04d83ec9fc313dc1d28fe0910b193c3288a9690d721ac28388849feb12dc78e49118d2e194c39b8c810e761dc429f89109df702741f64cc98f023fd24b0c32d12b121e61968966909728dc6648a44847f003c0ff415382a60f6c4b0823f10f2212c53f8b25163e3bec5944fe986522ac27e2c32915693efe7f28b3c9beb0cb44ba4879847e0d4c27d83db10962c945938b1b16523f9c3128b1c909729fc11f884b0caa08dc1ed8df51f8a3fa47fc887916b21a7c7df4fe996de172c7f44df596862cf45a385431ff21ed43cd86e112b108fe11f8b229ab318ec26b4cd98732087a11fc23f048201e400983db1682356466c8b4c9ab333545b54cd9836e24ec07980e71bea006a53fc35304823362009c0131ab108fe5a0823f164522761aa8efe847f08fc44e835309f63b841ed8a7f169a2da47f3c6570d8e1ae253fc44316d6140c43f87830f0e1e043b888010f1e29fc5b38b6920062d7c33a849516663fb47edc6470b253f46227801a9c2f118c22e82eb08ad25860a9884b04823b8411b83db1b1a385c7e889611fb63f9c8108b1f00f20d4c27d82370b9a150c2e087b90f5e1e1c3ff903d066a2c7281ec5030fde15ec7469105087e050458c85f502f205dc590867b02461242810c07907b63f1466a8fe509f62d24806c1b71c253f9e59483db1f8a3f9c34f8fe98b82150c5ae4fe78caa203c5ae4fdb86a613ec7438b2707b63f147ed8fe58b9a3efa7edc35309f63a1c5ad4fd5823a454a4b0ce17048236347ea8b1b1dc20cd411b83db1fb61a7c59d8b3d0936150c2e087b512c210fc22083291656408455a4fdb8caa08dc1ed880f16793f561a984fb1d0e2d127e8c15316822c8c70b833500f20f6c54aca9516d633545a64a9586a613ec7438b6894ff14b422f81a711fb037449d484b84823634425869f046e0f6c5478a3f11fa29fc54a8fc514be29945348efb14cd2a562e0854315323fe454a4a7f94f22a0453f8a831df716ac77d48fd86a613ec1ed86570d721b1c47e8a371f8a17042a18a85207a2a527e2c44300f20d4c27d83db0f6a1ee43b887871f7a05040bc80dd189a118277dcc4d21a106be0d7809e951f212c34f8237147e385c519833506a613ec743807907b628dc2218dcb151e332666a8a38951f13ec54c8a8f0a86170466487b49b972a5c5568dcb1519385e21683ed1beb0da410f4dcf836a05da425c241109636361a98cd980f2087c1c98cd91ab3025c1f64d098ada33961bb83ec90c713ec4314cd989f60e4c1d3801b0292039c0bc48638fb61dbc7ed484b846e0f6c431884a99ab110c27d887f0f0633263b88fda98cb1e1c40086bc989b0dec10f4c438cee121a613c21b0b052fee3ba879e97af0fb4550c37714c70da42b6490d83b6356234dc67d06390b86216861c82a708dc1ed82e102a61a6c42948fd94b623f4531469b8d3624341a288711cae23142e28ad711952476221849b10fe25843c1490d8d3628fc5228a370b8a2b5c51e45c39236290a0a9c153046e0f6c55086550b863634591481788a2006a2e1caa10caa054c40b82e1046e0f6c486891d17ae172c43b85c30bde2b5c5b24bd79dc22b5c2448b4108862f5c3ed876f08be2f6e07088cc97af2d7c577c5a521cd24761ed8b6716de2b5c32a8b430b8a2d82486c655046e0f6c5b68b690d2e172c43b87371902247439d87710a7e18dc31c80e11219171633485f50b8a2bbc5e6c7af06aa3352577c4430d2e151433485c50f6a1ee43bf87870586310c7de4aa187b608dc0a9881705c2330c3df8a3f14822a8456bc39921a92aae18f819b1517034c0a549178c76117a48ac329157d244631c890d85de11840ef881186f615ca181ce8d1df60212170c81702a63b8411b83db0606245448b86551516204432a86971222243472b88c505c22322545c6551a12246e1a288d0922f172c6618e17148a3fe42f887b50f5e1ffc52186610d7e0d5434b8a3b146e373c2a184430282403248aca41119e24461a28cc886070c0c5b38a3f164621c44888b5710e219542e985ab16d631f4244c493092e2ccc2448329023a2af2489c35f0ebd244632a871918ea)) (q (ReplayFast.packedGroup 6 0x211c0a68c010936329a527c4f307da388c35c8a4d0a7105867b28160949b003c0b9490189e614ca2e2c2c30679055e34b84ed029a194c1ed85c50b9a055c0ae91630e421f4c2f68ef9148a28dc43f861d0d9228e20abc14d07b60fa41f5809d0122026c2168017001e0da403e810702ae08dc0accfef0fad055e2768fe5108e1ee451b87871f7a28c40ab815906fe32e23ebc14b0fad171634b84ed029a194c77083db0b8a05748b189010fa63be43d08a4d15420fb421682e122e61b24522916f14f621fc5434a4d89da29e454c844310fe1344542850d09e61b247d38a6e920317444d045c58d2e13b40a686531dc20f6c1f483eb013a026c216801706ea1714527916315421f4c53c8a99149a3be43d084431d6621fc8b7850d150a2a44537867b1201293e1f580170032004c67d8a3a8b8b052c32985cf108645b452b8a4922e60d2c52785c5046e1f5e3eb833aa3431ed43cd905aa2af1a5c8d050d3846e3f9231ac34501c213b431a4c43868a038427690d318851eb627687bf22ad1d663d68758a34b18ec17751a38a0e1af28d0c4eb0e79467e19489ae9177139445d49a78b9a17444d3519d9dfa18227f8c5750ade0e9c7f8519b8e961bca7b2cf650c4d3dae7b58626a333192477251978cfa0c828cac0850eda1ddc184847ea1cb19dc787473f8d2a194c35187e90e7e1dd487251938732104c79d83d8a32319641cc84130ada15d43238641005e074284cc6532131463e5468a730d822ab244dc3431135401627288c68547150c2e6821d06f6104c30e862700be17b41518565200a09728c6c0b70c41373e0378dcea3171b145b4491783d2176c3298b6b169a1a5424d87370e761dc448b82eea31319fc08e848aa30f194c1ed916aa30b418c35f5183955a17d454f51818cf60efc243503da07a29128bfc67d0d1d45f6455915a8c6b018431a517b89260f3a8bcc32915b93e161628f848e7b0dfc2e786530fd21cdc40787630f360ffc12886308c6b194c0f4837f0e7a0ffc17787610c6a1f32621cb950ca6277c5058a19142e0dfc34a87e90eea118c2308493087e110462189f8a1a72e5407083450ca6277c5058a1906fe1a543f483290eea26dc23184610926125c21f90d313f145de50e916f142545d63e687af22dd45ce887859b0c4244d47934bf7892e126c5fb51718ca607a441682ef0c761a2422f49dd8b9a27728b7c5450bea15928b6c5d10b9e268a8b5c7210bda18728b4c6c50c39459e3628efca16b42d430e51658bda164a8b1c347134145861a189c0a2bf1e6c3184b95972a176c2ec89de972b282c2ee8b9493bb17442e789dca2af26a41a39156a2bb1b1417051578ca626a45498a510bba0dfc03087e90ec60ffa474cb1d09d2230246cc8d922ae235427388e8a2af13a42778b7491b313ac27284ed11b144f646b913ca2a323cc2778b7ca27b2c1427788c0a2572c9c7f4cfe9146544660f38964a22b079c4b34491a1a6124287fc5cf0b9a2c32877c32d12b5210e2e785cd14991246248848706be210a43ec87d147d4396231845f06f618ec17781df0ae940f62fa8a3ca05f173c2e68b98a017449c75490d69fc7199459c4fb586522b0a79fc5f50e413c961948aae9ba7287c195892a9a07005c67dd0cd0ada15d41bb81f5003532ee67d8d0302a232ea488c653068a03846408637122133f6196895299d710b43114cdba19a15b239ec73d0e7e1dd4351863308c12f6e4238b1106fe17645ed865508c61dd43f4869516d530065868b570caa1a5c2e78c810fd218dc3ba845f01c23ed25ebc5cf2015298e61f84951801206e81784628e1b19ec2c9440185aa41ba015c3cf00560f5a0b0c42d0c1105760ae816108021c3404d8d088e1b054c1a5815d02c21aa4200881b00261c3430e481b866e19242b6416182ba058404d8bd68e1b10b4150870c900f3b8400b872d07da101e04e835e82c305840a9834b1ba605740a5801707da10b47f184050c420ace79f857482c305740a9834b00260cdc19d864905b60b7481e8a63003505760a9834b02ba101c13d827d056645340b087d7013606741f681cf047d1f5e0a58f2482c30cdc19d82db207a07fa0aec15d0d923df20aec34b1d0e054c77083db1036026c1f683751bb205744298a330caa2c8c34b849102c22ef45e48bd117a62b4c5d785430b9a198416284451d59058632a8160892312440ce81a1222a0cf2248c337067619140cd849082c31a5c58d8b1f1652439428185cd06aa1fa419d8787028213520aec1530696206c67e809b07da0da4209805f002e003c083837500323a1c77083db0ca6057466d8ceb100e05841aa819d03420cf432284910fad33f60c981970675201e1a58e87100d0586675834b067605040b0480799d61a5c1a5880702820cec19e83550342191424890ef0b9a33f2877c6530fd21f4c3c38e97209a21fc876c6c1165541365a38e8d167133ae6758cb682c3201c34b8b4902c2231a778c5ed0e41336e0a9887119b5376616a835d066d336e04d83ed06ea0d2c7708dd906aa06740d0833d0c8a124466d4dd98696026c1f6836907b60cec0a0841300be37620aec81b01360fb41ba834b02a63b847788355033a068419e864509220572778c34b0f7e3a1c1ed8337058628fc51c86531476150c5218a37148a19842218ef110fd206e1a581531036) (ReplayFast.packedGroup 6 0x110c2a186610d2e194c43f85030f061e143c3877f0f5e20041618fe520c63c5a248c343100d08e6248869700ae194c1ed87ad0472143c26f876113a22d441a1873e8ec3110c26f86970ca619843b085cd0a86210c4e3834319720b94756484389be194c43f891d1d5d1d8626f86970ca62d244e4887f123a1744757450f8d2e194c4e28b4516762cf41a185d103d21984272854319721cdc3cd82e508ae3ab211cc761146e268451d8a431052209451c866110fe140c24d87850f0e1e043d788010f1e3f942878f170a5a14ac11c80af1e591eb63298385148a274c5ae8b7106860d860f483608d770d0c8ab46358d9e0f6c522869713a62d7458b83430e79124624484910c6a1aec5a8834b07b613940ae815300f209f40ef8b5b168a1eb443f481589be2cea35dd0ef07b613940ae807919aa258231acee107b60fac1b4863516a22d6c5a2887f0f061e6c58a91190c6118d6367834b0c6a2cec2218b490d762c2a31ac6970ca6126c31a891d10fe1e1c87f87e88c6b2cf42a18b0906fe402c2d78958892312241a583db09221d840ae81530c6a01e454b8a81151a09f443f81df0f5b1e0c3cd8c4d04391d8626f84e514ed18d61ed815d00f2212a248c34b1dc20f6c1f483eb108602741ba83690d9e18d454b8a5515022a342218dcb02ae08dc24984910fa91b3e26f84eb09ca2e1231ac34b0c6a2a145258a7708861aee8bd81568c6b126c51d85430c6a110c0ab8a308c6b29241bf900b0b5e24ba244ca4507ff21e45b8438589be13946114361905a0b262d7896682af17341bf845d0ee61e743b087af0c620ffc7f281df00be08dc13e405782ae015c55083ed085a45a41ed82e10d922dac51f8b69169a03842768a2516810b1e77c887e80af05340ab887109da0f6c02b84890d762dac31a915d07da006400b800f0402041c8ae83ed06d20d8434a80e109da3b845ab89cd0ca6176c0f487371a16341c6828d0d0e761dc420d8041070a0bbc31d82c9058e117c36784750ea63b3a293d15d0a4e0fa231ac4ed01c22dac34a865307b61eb450b8c5f186e176c31a84430e6e2a8c5d28771189e117c36484f31ff51eb627680e107b61eb45b58b570f7e1b242798f7c8f7f245c4ff8a2514091eb677083db172a310c588863516ad1aee0a6887109da194c1ed8a7d0f7e2a9c54989a90f5a110c2ed87d31df221fc2688a890a1a1b242798fa714e11226276814d002605741f58019002e33ec0a6834b09da05741f5801707d2027404d842d0fae055c438800f020e052c1b4837706ea0f6c40a8695122203842448b691dee0cc45ab8b1106fe348c69086bb1a3512261ed815709da05340ae83e910e2205434a891106960fac00b809d01361f5c11b8ee116ae12245ed49138c8a244a488c4ed0ca629f45288a93088617641bf87370fa61f343b88ef90ec211847de815507fd20562768653187231845538ba70d32110c07085d906fe40ca358caa105c20fb2293c4f3102a384a181c1410675055e276814d14de05740ab83450d2e194c77083db0a4e0c0c55083ed085a457417091730d922dc44e885d10fa63be43d0916f189221fc61843038a4e13b40a68a6f02ba055c1a280e10ca60f6c35883030d9213cc2998e13092620548b586970ca6283c61485d121392056279915d1d0e0fb45268e2286070d1407084ed0ca60f6c488916b0d2e194c1ed88150606174439b87d30ee21e848b7861d0bda159431b845f092640b47d08a62860727f450183030d1a27da488c34501c21a5c27686530d561b1440a85cd101e1cdc3e982370e763be448881e905de0b0c19e81411f7a2d12488ca0110fe282240ac6970ca631145078c290e7f174480f46b18a4e13b40a68a6f02ba055c1a280e10d622054633873f0cae45745274815868a13b48c3480783d220b239fc6970ca63b841ed8c6718562844623915d0886174418183ed0e6e30141ba87710cee205422f46b18d8a2dc2293c4ed029a29bc0ae8157068a03841ed8cb90a4e17b421683ed001e0dd45508b5d0d6213cc7118e13016a01ea358c017068a038434b84ed029a194c40f8a7b0ba2408c39b87d3046e1dc43d08c0122de159435886370802117c24d8c3e8a4f3b84276815701c20d14537814d02ba32e41ed8a8715420fb404e809101360b848b986a90d561b2448885270ba21cfc24991928a4f05340de80e11dc2272c2fa8cbb048a1f5c16e833d066e033406988071a5234ec67b852708f627d265dc14d001a0054083807b029632ea488c34501c21a5c276814d0ca6274c2e887370fa624443b88ef9046e1f5c00582dd00f60cf4209814106f63ef46d18c2299731a5c32985cd0e6e1cec3b89171194f0cb44904a8787b62a1c30e4c0185aa0cf46ec814a952317444e44a87868a038434b84ed0ca61aac364881f05aa2d7453d85d10fa63be45438237067a05047de8b3c950f13b434b8653068a1f4c3d080e1029a329c5128fbe94f727f45128a0294df0fa41f5809d0032005c5378245085a026c04e814d02b129be1f5801700320fa4216809b013a055c0a6801306961f5c11b8a6f0c3a0f6c36486c519f60d142768847029a194c5cc8b711852428c6534a6f87b60d14276814d07d20fac00b809b013a0d2c3eb8237108e0da41bb8a6f0d9233ac12f857314f30cb44ae4a6f87b615b41a284ed046e)))) (q (q (q (ReplayFast.packedGroup 6 0xda41ba80170136015c41bc7d70d6e20da538c14d00ae178427b8a71069641ac53f8a85103e300422680eb08dd2a161a585e106d210141f6827d013a026c8a687d694ff178427b90590696053400983a308260acc13b81ed1d1e11bc194832d127a03ac6004a7d89c613a459d4a7180ae053453d8a7107b6157452683450c9e1a5c3f487871e162cf45a48e8d165d29ee27b8a4a94e3015c0a684e3167a157627b85e10aba0e8c55086ab08260fb404e8091013623e403d800b0fad29be39b8a498e761e6c1778a49076929a632785f514d20b9c3904a698b4246848b74a6396c61a5c8ba8b70944b28945a84a61865a202252fc5df21a9293e33d864c949b17345484a4b8d923f32524c37b01ba11ba512c4e911a1269662b916f1891236e4d284e709d2236a4fbc9f7161613bc46349f789ce13a445f49a5971a13bc48149178cfa40c2458c7b50f4a160a405c80b149613bc454480b89ce13a445145279e2e05047fb415d8bbe2a8202bc0571646202c4fb85e1122e057445889f70bc2202c32b86c521ea015c42985e10cae1b1487a852711d20f6c4d285ed0caa1c8458f49a58bc245a2458c9f70bc2202c362865711623f5a0aec05713ee178440586570d8a43d44528a5b09c605744d2834714be194477083db22ba0fb41bb8a251de23f1a512c057101627dc2f086570d8a43d452d88a509c605744d2834714be298432883db1e7e29a2508cbbf09c22dda501c5f522de1ecc84449f787d20274405809b07d60dd41bb89f506be00644fb824522ba1ad46d9833693fb2f1c2708b7e93ef10b436285e30c3927d632b82d50cf2193247cc8f9048924de2e885030ec124762ef8ee10a9645cc2b6842d07260fb248cc61d225a1882456c35f066d202e02b880b115a2c9a487cee921ad22b602b889f865a255244dc09d01360f8c00d835f05ba0cda42ecfdb090d0e1624c83849017015c51947bf8b9a45bc2d08bd88ec345bc3d988068d6342f43cf463586fe2c522aec5df0d61156e0f481e7124115668b188a088af0d1444d43ff89da40121c2c5011d1a1e0c3bc877f060b0c1423f423989be13ac524405780ae1ad42f185e107d20fac04e8019048a1acc11c8e130136005c0db87d68473015c2f083eb1dc23fac11c42e195a2366c5d0423980ae178436783eb06d2177c2f185c91dc20f6c11c855d0d2a115c22182e10ab628145c88c4106860dfc8bd909885c31b3c549885d06fe294211cc0570d6a178c2ef85e107d210b41f5809d0c6a1b3c04d86ad003209141bb83751dc21d840abc40106be0cdc0a9c6450b25015e02b81530472149a02bc153122e055c0a986c50cae015c1ed8239070a0b8434a891d0ca6241c47d88ad113e243c43f83430bb63aba1c2c6c50cae2464170d0f505c108e611c815382a60e1436483fe870b055c0a98b4109be0e14279900d02b9054e0ab805702a6156455083ed085a1874770855915420fac1f6842d123a0f6c5b588cd16821efc405918a91f3153c6af480b969a198422186950ca60f6c43f8a2519aa1e0c1728405210e1dfa3dfd173154a202c54d85a9126d15661ed89f488af1a5448e865313fe29f46128c37183a0d0c2ed81e90cc2126c3df87e90f9a23e43ba879d05ca385c22b85591d5927d648e8b5716d62d0451f8b4d0ab624be2ed89cc90172a944058a8891f327fc53e8c25186e30741a181e90cc23bb22aecb95123a30e46308aa7143231d46288ba70d32110c1a1849b11f1156e34a86531086285c1a18aa282a7055c48e815302ae24745ab855d0ab5247626f84e5183915761ed815700ae233403c8a951681156e1ed83eb0032003c1b48b41169a2dac51f86950a0632940ff855b10862da22adc55b0aba377247cc37f2131055e47c8156922f2a848ae83ec91f31b1430e8f65085a467211cc6c50cae3f5c11c88b189b613ec0ae42398d8a0b820abc2390d921ac40ab43ff87fe0e12449c34313891cfe26f84eb1715055e0ab82390d921cfc1ffc4f31c260ffc00983ed1c46003c05a817321ee43cc03d863f067a36c419c473f870a08e20abc2390d92015c1ed8157070a13cc29984930c3a17b42168e2300f2057434e84df11f223fc2a186610aca1ed43ee904b11250ffe2168334870b1b24170c2e107d1055e11c83ff06961b2402b83db11622a6454184f509be3f5c31f8157151e087c299833d06f6124c0a0882082af2a0c22184df07b6295c7fd8156847308e439f8ee115420fb42169173070a1d84488c4df09ca2cea3b0c3db0ec22d145a8887f0a061e1c400880716c51d861ed884b0d2e194c3b089c7068617443e687af22de2d2a47bc141046e0cf23b0c6970ca616dc4e283430ba21f343d78760909728dc51c887f0a06212c3c38a9f1002201a425c87f0a061e1c400903d22090e1655083ed1dc210b41f59173148a2dc41c28ee11096124c1cc83ce90971a5c3298b470886212c4e98b650686151433188798fd23ab43ba82e508bd212e2e889d28e7f1cfc11c48078bea19a435e473f8696015c403815309be1b3c47b8a7f00f21cfc6c641538026054a403c01309ca054a3b0d16f167d054e0a987608f5b110c84c415382a605723b0c3eb0032340a0a9c34b1b1a054c03c873f83da09f231ec37f205116de22184df0cc21a5c329887f0a062894421878705ca20042db863c8a1f) (ReplayFast.packedGroup 6 0x13dc34b83db0f761ce45ad85cd0a86280c39b87d31df22d145a8863b0f7e292231dc63b058a1fbc5814a03968a13745a8473994d20b6c39c47bb926e0d3432a84f70bc21a5c32d83db05aa2a4c00c83ed013a1ce4430889b0b9a150c3dd87370f9a1f4c42387af1df208dc8bb8337067a07a41aa8141149235644564937868627423ddc5cd069a0f6c3dd837b11f20d5419b82371fca1ed43cd821d03d2280426e8a0891f322b426e8c57140631223ddc6a10b9a0d3427b83db08de104c02f816d067a3bbc11b83551fca1eec39788ad09ba20fc50448ad9862280c61e489b9852319c6228a0f126e316a430c67d0aa6193239cc34d09ee17841d188f908de104c0b6833c8d03015c2f081530d2e0f6c34085cd0e720d2c835891b144a19543e98ef9168a2d445b885030fde15ec3168141151e1faa39cca250caa0f6c22b8721108e17b411b8739089611341f6809d02b3026c0ac473987b6289422b8847046e195439085ed0d2e17343e687af0e6e1e6c009865b0e7222b41bd83a506d208741f681e9013a026c7f7917710c2226a456c4f70bc211bc209802d1e9601ec0479045016e0d7c31186ab1ddd1ce61ed8a2508ae211c11b86550e4217b42e686970e6e1e6c39c837b043a1efe0f481e712511ce627b85e108de231c35584130c4600b405b807a8d03054c02b85e10f7e41ac4378b5b069613dc453846f118e037423485e10cb6104c82c8a2500260f6c48e82b304ee077c0f6889b07da0ddc25286810c9a0b0c5a288ad0d3e0bbc39c8e971df22dc4489880709a2111460548ad915a244c3b08b62922714342818bfe915b195434b8e57183231bc58184451bf1229e1d18a849047178483f80568f7f015c0a9855d16b5054e02b8a4b1046054c1f58375001e00641f4842d00263b8402b865b07b6229c456891309f242b42498a450f7e28f420086211ea6166a489c3eb06ee0dd400b83e9085a026c04e8ee107b6052c5228a3714f628f420089130b2529ee2e687610a0628e2456c8a71046054c1f5836906ee28ec2f1856c914f208c0a983eb06d20ddc1ba800f002e00641f4842d013602740098ee100ae196c1ed815d048a28ec45384f9069a42b42498a450f7e055c51e48a78136027441b415380ae054c00a801907da027404d88a70696090486c87d6914f054c02b88230bc2229c54d839705b629142e6865b21ea0d3400c83ed085a026c04e84f71dc2104c53d8aa10c86191c4568a3c95430d34237816d1dde42341af867d14792a6e51d82db002a13dc2f08013232129f62a1916f0b4240da456c59d134e22ac4564a7b869a0f6c3df8a0309260d54238816d1ddd269e323864314f9229e0a9801907da10b404d809d002a015c4118a7b0c9e0f6c2ae8559114e269c51d85431fde29fa0a9c057002617840a990591fe92a6644d8d08918f0b5460080cd0679054e02b882309ee178400988c714d228ec52284671d1e42b4249815288cf13dc54c415387b61efc330854314d2269c27b80131fc228f40a9840508cd054e7f0834d09ee17840098ee107b6104c23780ef02da006c1bb81530bda17fc2b28bcd1ddd054e0a98a8695270d3427b85e100260b54543814915263a3c54cc075074a104a549c4f71fc2006c1b4841302da11ba543c33d1dc60ce2534c34d09ee178400983a3154223e4534841307da0b5403a889a94d30d3427b85e107462a8447c841307da0cf403a81491db1231e02b882314f6193c1ed855d0ab2229c51d8721108e17b411b88c714d2112c54383ed14ef027482b4a6980ae004c54983a506d20fb47f7889a918f0f6c02b88230ab229ec453855d1476211c11b864f0e4217b4463844d1fde3002463c5ed1531229e45388a909c629da453c4dd09d2229a411c05714962e341f5836906ee0dd41f4842d013602744118ee100ae0f6c4638bd90b9a005c32d814b1536234c53488cb08020d7c2c98fef0c8a0ce2463cb8d07d60da41ba882300ae231c5ecc4f921892efe5d08b0b09c22cea5d0c4dd09ce2c22463c3e9085a3b841ed88c71192234c46288bf0bbe45cc28185cf0ec2232a5c6c057072e3b8425b83ce97173aa4345486f8c961134543886f1dbd2e1631d8a489537231426e88c691f32a8477d88f895130b5430d4a7d841a1672233c34d08ce42b2430c01505b640c419b867d06bd208e327805707b605341a288230b9a150c43083e907d6027404d8a89002e29f41a58a7f8fae08dc6404a7d90c229fa538c64f1ea1218602b8a7b00ae208c2a185cd068a193c34b83db14fa32043f482370f0e29c41a58861065a256c4ac85030af61f7c54ac141151f0d5419d48618c9e259c88a886094e30d141ed864f14fa1c842f686970b9a1e543fd87e90f0e1cdc3cd8543190208dc27b814d1dc22a3c5388a9515330e5c549c4f70bc22a4c2094a9587b610fc2248a870fde0d548764a9388de00b48c6807a94e317844e381e9043a0dec5384a8f868a193c34b85cd0fd21e1c1ed8b531e164132543c64b08961134810833e94e30f4c79d84129047004c02b8a7107d20fac5438823149713c45254823829a026c04e801706961f5c11b8a8900320d1432783db151e208c5a48b3d161a43fc2818c81152318dc7594823829a208a547c5e319f52a2626d84e309de13a45258b84950f29c453fc14d07d600641f4809d048a)) (q (ReplayFast.packedGroup 6 0x152c83649ff93c20d0c3408823137e27141ee85b693b327fc2e785d113b1019e221806693b728142e785d113b528165c885dd140934a632a8b4d16a62d3c58588771675348e2a7854d188934861c985729a3724dc5214cbf89f6179403a8cbe9a1b19ec28d848508661672685cf6703f2342616d83368abb2f8c2ae8be698c305240a3854f0a9a3b646308c449a0f0f0c8674cd58652251a022ccd5134e1b2c1cc80449a0b19242a78a869a07139426f8c2099f730842218bd08823015c111cac1064e259202bc32d065224f2022c5e5069a29bc27d85e5171a01141118408808b052427d85e50cb2015c20880750ada15d432386490c8201140e84cd587323352410c4df104124364868c48978300542298bc099ef30fc19b424380220774121809e99d713745e24c499892311266ac9a709f617945c6851719721b2a65dc54d0ad932e602b840895f71984333866315f520ae4158c44994b13e407b8f051e7a05e2640c5450bde16fa633c6670cca288a541c2cf0207040c17c4a758d4e15b2535ca6b1506140453a4a6b8a0e140c5354c618a36011262fc3dd0af531761dd859a989302541224a9d8b6216a454e4c478be23a62528c5dd14a131161a68c3f0036310e0a48a86988328047ac89fa987f0b6c16e801a985706d40bd80b3026d30a655f8abd04322aea612c6670cca2aca26bc6990fa63be47ac84d7160e0f745994c238d321a5c61b4c018d321a5c5a04bff89ce13745634bef851e09125edc7d31df23a7a5ecc4e721912f362f891049783196416d854f0c9928661ee862493cb28642e785d113c9286650c85dd174d1cae27c872a973311248aa49e18686274a3ebc7d70b9e17442e589e0971b0e7454f4b878a8a17d4832908895af2b5c2e785d113c52b5e50b85dd17492a8631683550b7e1ec4181c237060526e62e885cb13712a7e27c80f7096e11c254dca971533173c2e889be93ff27fc2ee8b86952f27342ee8b109527141c5954a91900e2c3a547c6a70d1d2a362ef8e869513050419c4a858be20f7475583ed0aca08dc1aa86370676050474f4a7f8cf229ee25c869094df15b48cc857490ef1a541ee84e110ee1f343e982370f5e3a5c19b835507d9281e2e585d1140d29a621f846894c717c43ed87d904063a5c7fc84c52209128e22484a308d128562f985a50c29283e5a88a0b86522ada504c39d14bd280e04c81a51ddd277e2f28ad6934f19642f290f48af7137434b87d31df21f343d785030af61fbc0a086370c5a17043f58237151d247661d8e8d182d246e2fb84d0915b2b9c2708ac8901f19e416a88ac8e5712e440743ed8be2159431586be85df195439b87cd0e761cac177825b00be42ca1bac37507d923ee06e81a702e923e62608ec491ef19dc34848a79fee1b023d6c6990f590ff621b806107f922161a18f428abb2f042ae8bdc90df139426e8bc0908f006c16d9030906f07a476a43878a82021c3cb879d1d2e1e343f09003070e11d457747d78fae2e8c2ee8a148faf17542eb89de8abb140c80142b38ef21e0a0aec15d0bae174c505415d98ba176c50a415780ae292c0ab8153147d055e0ab83e9085a054c2ae85e302ba45a45b4415d82ba055c0a98b4d02a62d041f5836906ee0dd40a9805707b60acc5ec887085670acc3eb8b110bb22d5a3ebc6990caa1f4c77c905515121f920aec55d0bc6055c1f5801702b915760ab80570aba0fac00c83e9013a09141b48375002e026c41b455d87d60da41ba8bd88567139c26e8b8682af054c51f815300ae055c5b480570566178482c855d0fae054c1a584f720d6229c23788c70fc9157615990d900ad0ace159815300ae208c2ae483389d2137447d4823868627322aecb6b07b615745a688331e16208a419c92f16ad208e34a86550fa63be482a480f81ee11c22aecb4d09ba2d02159c5e100ae13dc1d18413002615741a59059043e0acc3eb882308de09dc46381ed15311f5e009886f04823a3a2aec3a30bc21574534854f0ad91eee2f18fd68f73177c2ba47398686272a340c343138d18e61a181e914dd119e2818bee82af178427b915d07da0dd41b484b908d1054e02b81530d8a12d475f415380ae292c23383eb06d20ddc1ba83e9085a054c77080570cb60f6c0ab8a8114aa2a3455685cf0a061d8454f8a5f0802164c4428a97145a191433d8a73088a3a3475987850f0e0d043d788011fca418c026415788ce0fac1b4837500ae2f6423383e902ae0d2c32a83eb002e026c04e815307b628943eb8237123618e4423902f168a2dc45cc8c4514fe140c548463988ce055c1f580170bc6057600c801319f5056639d863905dd055e233815300ae05641f583750032057481783e9013a09141bb842d01363b841ed8a03069a196c0ab8655126e298a0acc46707d600641f4809d048a005c216815888cf054c52180570d02436423344d982820d5477f8f4f0af5119e340834d00ae19542f0815300260f6c49b8739087e192c225844907da027404d84671d1e20cc3dd835f1dde0cdc0a08237101e3f943dc8787168a137426c891318ad1eee2e6844b07da10b43258643087e0d3477083db134e22b41aa88f90f7623dc42348ad869a226e8be83369067015c226864b02a620cc48e8b5a9067015c0a984f70bc2004c1ed919111351eee34b87d3106622b239cc9370caa) (ReplayFast.packedGroup 6 0x179465f8b9110cf0e642b68c611a4621ac0494859971a0d3454684fb0d8a21bc6008655152e1fa4368878702821a344258c391eb2304a425c86f1646210e0338b4090632dfc5e38be117d620661ee8218902b2eac6c68c3a90270cf481d83388e8b024c28388668e131c243368fc10d791c2657e900315ed16e61d08570808b2d4c2dc89db0d02011432a80010d2a2d3438487950fd21f4c3fd87870f420d344ed874516162a1459d474d85aa19e45438b9100321c345e047458da22d3a386c6a70d191c265c686ce8da3177c3628b910d9b191434745b9808a16d62f2834d073229ba022cd5f028219540008b8d069a1a0402289db0d9e1e543f487d30ff61e1c3d08b4d0b7216d231dca8f21aa17241c784528b93152c86a856f219a0efc0e585988b731a0459d86550fd21e1c2218e9f161516d65de8b7517a63a7c5428445179e15245d744ad895a1a422a4c6c50d190116000834d0bca13ec7438549008a2d345a78b530b6a17c434086551abe00041a684fb0bca3a1c50387950ff632fc55b88410cda348c35f856f06aa342a2dac5e5197e0d3427d8e87169a2d3c3408d5f0caa281c3f487870d461cbc0a08b3b1f7a0f6c2dc88411a4616d42ddc2a712b516e633c88191a4615b42dbc37b18fe1eb22dac5d70bca103c2b7805f03be09722a4c8150089151e3e187c104063a5c35e86c30c56419229fc39908110fb63e187c104063a5c7fc906307d914162f8866d0d7913662f884878f2a1fec35e438186be3bba022cb8d163900060008045146d0df63f087a70b050116000804514850c8e2a5870c808b01140008b8d147228fc519849b0646192452282c706f6381c1be42c7a23e28c43b683dd058d0c8e1a68b8d008a000451986cf06460df65208333948a286451843238bbe2e440a08a570f061dc488f8a4514620dec1ee8a5f109507862ef8b9114de0b6c16e90cc81c719ec26c4001808a00040718b448393466c2da40e3926e038a0a1c3bf07ad038e5c686cf1846037c0718b690926110c32a8ad70fa63a5c3f48787069a050c24a8d9b028207242dd83dd1d6621fc31d84ff1832078458141c998462b5c3f487871b36050416a833d046e072419189e28393110c1ee8eb310fe2f5c27f81c918310c8e16a833906ba0cf44558d0518462b5c3e987a10cb22eb45c088130cfe2e7c3268d0d0665050e5c686cf18462b5c3e987a10fd21e1c1a68b9319f6315c1ee8eb30282269427f83331225038e06f8b8d0d9e19546118ad70fd21dd4221845f01ba1eb41bd87d30f423a5c3c3834d01c6050c6cd814113de0b0c16a85bb07ba3acc43f8e8d09fe306458184af03c337e40e4c33318dd050e5c98c5707ba2a144d28a5f18a5038e3d68c230fd21e4c6278c75174a2a8c281905e81bf2e345934001808a050c4498b3b03c23f145c686cf05aa276432a834d18021f4c3d08b41000210fc5028b4705aa00264e28813167d00064ec849b1682195460087e90eea426422f80df01c62d1c1bd865513b21f4c18085570cc20b94369853f0a8e15242b685df000200240e4423b839a2fba004c7cd0db61f4c74b883b1686002421b85f10e8a41d435f8fb30c31072642c81c883c32e3458d4143808a0c8c4ff814283931b343a683888287121c5c686cf0285070e2a585708287126c22186990caa0d340a685b7154e1fa43e9873706521eb42dc87750f0e1e4c1bd838106fa117c06e80df0b92050402c89ef0586210c4de883115fe0f747598e8d09fe14145728143095e1c2419986d115f607842a4823b03860722421c49b0d32140c82f88428b93110c0338e9f15fd16e624d84430d3219543f487d306521dd43c38e9715a2117c03386610a06037c3f586bd051a3da22dbc49b08860d3416a85b707ee17244f285031722050403387830f021dc43c7845d07f214aa1fbc2d508861a6432a87e90f5a1dd43c3837b08be03744f7814100ce3ef47ac8e9f07ee0fc46099075023a12bc0d3813700aa014c03f8ce68b6f0b541a68b1113d617244f285030b6e16e45c8910502821fec3c0806693d70b5424d84430d3219543f487ad0eea1e1c1bd845f01ba27bc0a089ea93df0d3452849eb80ce2c5a386c3bf0e19171611b85c4890f1a044f543339a0a0efc33d8599090e22ac19949eb94160b545c686cf0d3219544ed87e90f0e2d34221834d16160f7474f8141067a3b9411b8bd71a522d2c40ec5df221d204e84785f50a8a419226cc3bf0b310c8e6d98acb171a2754191881d07ba45e432a834d0cc2140c2bd86250ec20d0c4f789eb1026177c52f910f07420e3c6228c3f121a073c26c8336864736cc5658b8d13aa1b3c1a6832307ba2ca432a834d22c215ea191c2d50d3219544f68be70686198428187e90fd61e1c1aa8339066e05044558f5906462ed26d9cb8d16092b2e5c68df48d9f1b3c6ac45bb8caa2e945d68acf0af619b428182c5099216ec35e4aa786522a9c2ee85cf136d2a9e56585d1136127564ea85dd0b9e27b24eacb790ba22752528cd051dca2a1c2b9800d0d66368a4d4d16d14a226a252bc0671f7a295c1ee8aa69b63110c3d84cfb972633ec6108e9f189d368e0ba8179016a01fa6cdc0671f7a2eb41ee8c749b1b110c74f4d5f8d321a5c60e4d599ab2139c26e8b729ab32dd42708bbc9a7718b484c4b919a0a3b942b74a058cb2))) (q (q (ReplayFast.packedGroup 6 0x3c24535834d09f621cc60085c506aa0ce4161890d0ca228dc51f8a1f148228d448dc5430a0a111484f45c59e1229ac1a684fb10e630042e28a3e921b19ac3368a228b8b150c3288a37143e290451a866d009a17c422287fb04061f3c2e2886a90ff3c2443f8a4491f703dc25c846a90ff0d3432b887f11270b5433c8a7b0d9921fe4f086738ca230045618b4716722dac162867309ba11142a18eac90f721d459a89cf168619ac1a18dfc90eb140c54948738bc23a1a435c5430b7d21a61a189c890cf422c543485f82ba172c2e88a0c90b3190c348484b8b9a0572421c6971da6437a0bcc6790d2101d6079807502f120f627284dd178520ee27284dd14b520c61a68a8290571a6434b8c349043151433885ef102b081c2c1480d872e2a7a159c2b308fd1f2e87585648f8311845fd90de839307246d8474da2be1cda3a2c1df1db51ca61ee837f223e20843b981410f5e434c19e470d963e28cc4e0865109211c264ee8b948d9b2a1c19e80150d991b461b983c48d9b006422981d88c4b194441645c988822caa0c7c1c1031d146e245848d085e146a2ddc37b1c0d16d614f90f88027004c5b345098b9617444e743f781ba3622170c44f1d6d004e21b8b1080130d5411b803a8003002434180008013004c00480018002078616781e280133c240048a3e8027004c59d8013001207841cc8cbf0bca0b8400088730b6907860098b45001228dc1fb86c503c21a343a2887487ef2d1c5a183f7086e2c221fbc9c50be20d3416782dd13b20fdc30c87c30f82151c1018e970a0e2cac5c3868d107a2cfc3538d230b910fde1538958802700240098509197e0fdc000887b0b690fde2f283990ada153c2a683f7105514260098b51001228e44ed8b8d0d9e19641a682cf05ba16ec42f89e917a62dd44ba8d2303c20f745e783ed0be20a9c30b85a7179619d4326843f123614345d785090d1916ee5a985bb0d8a078434680930a1a21a22ddcb4f161617c4221834d059e276c5c686cf07ba0fb448d850d138e0d3416782dd13b616ec30b884112b62cb42d38d230d1a2d2c284c6a70b910b1e26e8cc909a1004e00482c709f60e644d38cbf0bca0b8400086cb0812004c0f042e1869a29bc2b685750292051c2a68c611a460b845358092858f0b1c5b880091e122912163c2c7000214245b6885503c11426163862507ba2c52163c009171a3c2451985090c8a19241998a411e1e381c249837b058d1426284849506662904362868d1469142628184dd058e14241bd87fb100e0ccc51e8a5f148107861a682cf05ba348c2ef81e11c0e15bc0a48f628b93196433a864d08a2172231dc43f149d16de0b682fc8b6b0d3416785e51722052416e8d230ada15bc1c98eb68aff140c22184e5059e126c15487830ffa019c78b814106aa451a154c771055115761ed850b86f61022284c4430ede1e0422e845f00ce0dec06e814113dd0aa6154845e87ef1794486834d059e00ec19e819d02923b6c170c1ef05c23ada1abcef909a50b862bf801b189202541af803a85bb03fc0fb82fc8553037417c400985be00220e4c7830ee2447a022c7930f9500260228001171a002434f834313c2458441189c50a0607244df83dd10fe18943b08783139e272c3b88fa114be124c1bd911e839320342f28cbf1a463a42004c04500022e341fb82e1001215dc33a855d13be1b3c0e48b470aee19d40e4865518021f5c3f48787069a0aa458b83dd0f6e3a341bd90d50d4e1a3459c42a98caa30043eb87e90f0e2fac40a8bab02820f742db870d1239072660086550fae1f4c3d087950ff61f0c341855705ba2d0c2f88fd9138a2ad4584883b0cda141421b86bf0a16142430a861906ae0aa415381c885bb19543eb87e90f0e1e543fd834d0e1215ec281814107ba18ec5bd85051589002617083f71802011432a8001171a16d43eb86cf0fa61e84368800910622d1c3eb844316ca19543e987a10d9a0b1416e46cd8fa61e846fc82dd9602206456840098caa1b4460087d7171a1b3c3e987a10f2a1fec1a687290012192c32482db05ba2cfc33485f50a8a201c35f85bf09fe0d5411b833b02821b347f6868d00921a9c66d47298af6140c1ee8a908da330043eb8b8d0d9e1f4c3d087e90f0e1e543fd834d05aa1d340a086d100122d1a368c6790e5212b436847298af6140c03383dd100e2dda2dac34d0bca32fc39485b5028e0e6465d856d121a19246918337012a0d7a394ccbf0bca00041cc856d2212348a170c0010d8a3bf41a68001151a13ec1fb8045171a411c54c82e08da33d645c18d8d17751b3632a87e90f0e1e543fd870916361b341628b3f0e522caa366caeb15be141c40342e1951a136c3628c010caa1fa43e986d10f0e1e840a086cd168e195460087e90f0e2ca42218d8d05c11b3632a87090caa1b3400447098af6019c1ee8b0487ef30040228001171a21641fb89df0fae2dac32a886f0fd21e1c33a8b23109605045a0863b8caa1cdc3b8834d0886140c2db86a70d663bcc249845f11f6431a2dbc5b714dd157600086752206152c5c6834d13ea1d340a4863a87ef21645c6886f180219541fb855d0fae1e543fd8b6b1682140c384455d8bca32fc43385b487ef21645c6886f180219541a6867910d61f5c3a687950fd205043fd87870aba210c5d38c3918fe0fda435c34d05aa) (ReplayFast.packedGroup 6 0x13ec6e782c106ba090c35185030fd6197c31782ef231e0f0c8c146a39862341c5fa43c387861672160c34d067a08dc19c865109ca346c351872f10262d140cb84430a0605dc160805f107e28b23d9c67f1e310136009804d16a11e162f885ad04950136009850b1e2a0132285c5db0b9a285a026c0130d9a2b045b482cf069a01348a3803b028208dc5b8854309ca2d1428180670f661e0c3c28b6d0f361ebc7f283db07ba2c5427d85e101ea0bf40ef850b04390136167834d06aa3b6c772814116e22d14272850300ce3d3c02647b38be214143d985be8f6f004c5ad4761a33e26823a6c5ab04951cf67e28a36849f004c5a2424b8bb6194412587950fa620b43e187a10c2e0924435424b84961f0c3cc8203215e093c43546cd80262c9a361c5af09b10a8e20483db05451a36280850b03911a060f483431e4a1f94318c6510d2e1d322e2d1130d1515260a08f59168913663458ea9215d135e3cc876f215e1a3422f44c98bc243d2163c4450a0210dc1ee82c685670acc26944a397f608721fdcfcb07f5029e74587968027004c0008b49014e004c5a644238d2e1b0a19dc2d51135029e14d80a6866719ac222850d20f23bfa053c5cd0ca2004c78480a70666203c1aa8bbf08450cce00986510b9a3c2405386970a862efc19d40a780263c241a684fb066629fc053448f869a005462144678d0228e2211cb5316762cb451c866b0a1a1a043f540a790e6150c328869716a62cec5968a39169e2adc33584450a1a029a19dcb5316762cb451c8ab70cd61114340912486670d3427d88731e12173432880130d2e2d4c59d8b2d14722c745a7866b0a1a1a0426f84d882070d3408142c18f2a1fec336804d1d5a0d54318428d89ca13745e340a7858a029a12cc5f31bc508068298efe814f427c28240138002080400980a7167a2d5c5ae8b0d143215245ac40a7800208040098709069a145c0538b5716ba2c3459e83dd08ce317c642876107d2123c1f5842d06ee3f1c5aa40a7802600044348f091475004e000820100263c2419d80a70ca21c241a68259051a128c62f85c4851b080400080131e120cec053828d068615244e7428d8a92290212cc54916dd029e38480a684af13743e98ef90f2a1fec33586c11eb21b3426440a78ca230041a683330a06135c05389cf139a0f743b091671395029e28184dd0ca20d340a6872b18be1e5435187d3147e2144599884d0f1e1fec3978ef903d219ac36086bd1d1a0b041468423046e095c12d80a707ea3cb412c472b8ca20d0c51f8a350a860f7433584451d1a1e0c3c287870efe1ebc40082c30b82418c36044d78a0613743288b11137e2c1c51885430cd611141a187eb09ae3ab4366c355028218c616183388677004c19d854916850cee784801300020804384865118022e8451b8b4716122d0c5a089c5068607a443a87950f9a1fec3ce88070c622cfc19d8b1a8d870f7439e46bb8d8a45fa346c0dd03be0bf22e2c54916cd128e2a48b1286771b147d140138002080478480128607140c26e8337067a0d540a087eb0c5a1ec2160cf59152a1b02009c70918020d345d0833b0b8a128c16085030cee182c328834d060628fc00983430f2a1e3c63f852a894719443848b09168228dc4e2834303d21f343ce821d0c621a341bd8b1b0d52128a2e2c65118022c5c4e98b4716d629141ee89e10f6e1aec1bd8b2909f2128a19dcba10ca2300419988750b8a0b043288303147e2ccc1a1866b088a1e5426b87eb0ff605041aa90030d7a0ce419d8b5f0bda191432488ab0b29171642f89c486672c5c59c8b4716d62914222850113c23aca181c30306860cca256c43720e90b064df8a191399094e28186530f2a094c3fd82c08607137432887950fa61fec77c87a10a06150c2f886c315421af216dc1df05ed094e28184dd0f2a1f4c3fd8ef90f421b0c03385bf06aa0c0a125c5430c2e092c129888310d50806000834d09f621cc0ae8201053719dc256415d82ba172c2e885cd141908061a684fb10e6000416d8b5905b60004600834d09f621cc100814116ba3c2423389c9167a28ec43d865505350b6e1008141069a13ec4398c011e12171432886cd14822cd44e78b4306860b6a366c8750d9a270c4e2886f13991b3643a865110fe139426e8b1b16821b3451b872b0ff607a41bd8799043921fe43a885f10f61f4c77c8f590f62019c21f88fb163121ee1a18a35147e21be3358f590be2319242fc6cd110a28da2e2cf090ca208040a08c010b89212e4f08a44907b140c2838bf28d9b2cac5a0866b0be21af22e2ca4513c22d1c59c82db89ba3abc7ac4201869a13ec43980010402217c0008c01069a13ec439820116ba3c2451d865510d20a6e2338b57165e2d6459e866b0be213742434201869a13ec439800110960d3432b820105aa19e440686cc8403145c43f85c5069a13ec03a8f0910e63004000887b06aa0ce419d864b05860b6c11b8245053623ec100883c85df07a4177483d8ca221d441e89af1386273c4e289cd0cda246a41ec34303d20bbc6f2886f0be220f243dc87f0b8a0d3427d88731802194443a887b1126208c5a08abd09ba19b43f5489390ea19442a185f10d861fec3fe820310d608dc19e864b0586224c4d789c3138a19b4222877e912719441a181e90f2a292427284dd163517161a686571126)) (q (ReplayFast.packedGroup 6 0x4e1a6800109ea21cc5928699069a0ed432f86750e1617c437889e700262eca378c50d0de21af40a087fb05660cf2385c9f300262f82378c66b0a1a111483c86bc8ce71b1c25d853c8c73024428f457f8cf20e42287c34d000213d443983b50cea30045a18b41138a004c59f43b580020e4636390c286c30d8426f84e116f90d865e284eb17110b263948b14858b13d40db8f828497110c2228bb8809b2da45b180138b3e17bc1254001802600040268b4882071434385404d809a004c0008b56809b013400980010592004c000839102063c04081804d002600041a683610192293433f864f139228ec5ae8b3d0686198428182c50fd5040e009800102060e4626e8b3c82070004526804d0c9e1a5c0098001069a0e44081804d0d2e004c0008a4d0c9e0d341b08391947621a45ae8b2f167a21d43854361869a0d821c2c49917610d8658f8b5d0afe2cf2164c2d5059e032640f8a3a809b00043db8013809a032416a8013141e0324167804d1471095e26f8ae6809b0324026825705920b543f242c9809a004c5b4428d81ee42da12bc04d01920b3c51f404d84ae3c04064804d05aa0a348cf828d0192013416a82cf0ca21cf426e849106521a241da8ac2851b0324167883b009a0b54161873d051a126c519428d8a861a5c328834d059219842818d8b148228cc221850f0efe42fc1ee878306f60a34518425784ae13e402685430b9a1a5c06482d5059e0b0c32583610e7a13748cf86510c710d8612b804d01920b5416783850e79095e02680c905aa0b3c12b84dd0e79095e12b804d01920b54167873d233e1734328834309221a241da867284af01342a185cd0d2e032416a82cf05861944009834d0faa29ac51982c91b1629044d0873d04ae1cac51884fb1076319c328873d08861dfc85f878306c1013600989d100260e4449b804d09f2150c2e6869701920b0c325865103d2292439b84dd16890e4606482cf1059032606483911699119e34b84e117b50e463788f0107221ec437882df0192119c59d8651165a11142868eb3101a2c2a3d8c0c916a51e3e33d864d0e9b15447d5472f8bc23e4a385c4450fd241f43c383551512134a378c391019243bc02643df90c2006a1c8c0c903c628e2146c4fb05190c16286830486070dec5344253872211ba127c77b08fd03261a6824f0f62137406483df0932126c12983030a061a344fc8f0113d91a3633086990ca2176c0f483430fd61cdc3f483550f361e1c19c814109a618dc344856286072dac129c24f07be126c06487b109ba094c2fc83031e022702181c5030b9a126426e8651069a0c0c28b8a9f01ee20341bd8ca5071a275c1f5814107ba317c39782ed1a5517e6328884c8af7037441f43df81921ec412783df0af617e428184dd139a208c2ed83290fbe2af41aa8ffe8bf30d343288823125e140c26e86990fbe1fa459983550f0e2a247ac457b96d60f7e06487b1049e094c1968921076b13742e685031b161a64328834d029a0d0c3ca857b18be1f7c863878f07be060c29580af035210ec3b5871a84a7094c06487b109ba1a644e985430b9a19440f483430e6e1e6c35183b48a4f17c43a6433388860c163ed87d90f023a5c29384d2856708dc101886a8193093c06481e305663c0424c8a348567093c064849b03c628ca064c1e3147e032478087b1049e078c12985031b16198426e834d146620944148a410a1e1ca41ef8a3109f60acc3c787fb0a5614b478b86bd030602bc2fc86f0856728cc221876f0f020d8422e40c98f62093c0f183050602150c26e8651069a29ac5228661146a11140648355066e0ce4455814105660b2e084831a8193111426e8699069a053419986c102821fec3fe8a870f9e1de40df80c908fe0b2c385907684af1a642bd825714690c163d8824f03c60c141c2ca1f18ce150c34c8651146a11141c283dd101a28c2182c5430f62093c0f18651069a094c5198a6b0a1e1ca46c58a31148213ec2f083db18ce287c2218699146a1a341828141114d21363448490860b1fec3fe87cf0ef20c123eac4990faa29623d8c24f03c618be4b08a368607126424d89e685df432c3ec424f809a3c0412784dd0d32013427c80130a16078c328834d148624dc39b87d31df221342818303046e0bbc0a08c410f6207a421f863717090bbe32886990f2a1fec1a6833906aa41f477f89fb0c5e0bba426c01316e120fe1bd8470905b004c521480f8b9a1362361c5cd0d851cbe10e83dd0f2e3be426a46cd89424022351c37b153d0f0e77c836186f60a362f08cb9081213fc1ed84d084a70134146825316d6193c4258a4506c2274a164cfb51489094e5948f1504a50b161aa833a84a72dac24d85cd1586199c76d81df05921362121c35f05420a742cd404d8002004c5ad8013009a2d420edc2c50cda1dfa033c5e10c39013600989d100261b34026850b1846076c16182d516e22da42728b450ca2346c3e98ef900ce0504221834d0a86090c75684fb0af6094c33685bd05de28b20edc01316d2004c36684e5009a090c00986cd0a16013468d8b710ca2308c27287d31df2076c0a0806716890b061df83ce83b7004c366804d16e20d342858c23067a3b9454388ab03b5090e68d8b4508462c520edc5430ca2139468d87d30f420d3419e82370b7e17b43ca87fb06720d5436081db170e) (q (ReplayFast.packedGroup 6 0x1ca4600849101ee402489d850f087e05041b08ba3181e30d40818c7286c31244328836108ce2c4a248c343139d123e27a8f0101ee06dc386906702e90ace27a83971e3a11c4225848f0d4e104c2048171092101360268a3f02ba0744026834d148a0acc52044919da214d2247c4f50a7a14cc0b88ed10815096611b85c083a300040e884bb03b306dc00086c909ea14f20e8c4bb009a004c32d800109ea0d340ae84c71a361c2c16a848f0b8a1c44224867f0c36040423488670afa0db4423855502ca05b40e8860103b20f841f58491142e2a946388c7518d607a412c44918ca21314393849103d2280450e88771435171638582d5009a131c68d815d0ca20d3439485c700261c2c16a8729098e308c0268d1b02ba12ec328800109ea0d3439385c50eba11c41bd821d0f3a1f345a284e116291d7607b80128e572e1c5b14729901a004a393caa91502295443b8aac8e430d340d8816510251c2e00984bb1e02000427a85470e16419c386c0f702711c2e1a68f028a8f06dc00044c78976000436384c700021b1c25d8f110a8d1bc600086c71e211a0609783d08a8f000400986c709ea12ec2a3853d02ca40e489d4673904628fa31ac6691815171668d85c48c6312c400045c187b617022e4c08f011a0d7a2e3cc23186e31d4608810317491716328849103d227ec5008a1d02071384081454780020d344098a0303624372287c00109ea0d34543800d1b45142e0db853c898f191477944c59ba2377c2de8de28977000425980128923278c0f48a548473150c2b2404d9062004e009804d059e0b5417684bb0a86173434b804d05aa0b3c31f82c30026000424886c9099208e2261c4df09d62b1a11cc239233e1cf426f86808473194451b8a1f146208e422186672181124625d804d05aa0b3c16180130ec2194439e84df0886130c24885ab1229130e2a186970ca2290450f85ab0cce171225dc013009a0b3c16a8fe8809b10e402644a38cc21fec85a443980020b1636482c487df0a4c1af42ed8fca28fa026c013069a05740f1804d180219445208b2506c22dbc5b389cf0686137c22186610a8621e2026c01303c60d342d58c0102ba19441b0804d09be110c1f785ab0ca20f0c4d089d30cc231f486b84d905da42821e1c5ab0ca2149c2488a44809b057459189c1009a0f0a211c67d0b290fbe51f882318fa2daa1f6c6950d2e2f9a1e1cb25164616ac3864391978613845bd4361968e2d045a182b38be216ac2e390d706aa1f6c15983368583110c2e441538be241ec86b404d96362c9459483ed0b5619842f890d709b2185c1248a628027004c02682c102a50b2625e90108583000431f86c90992142c16a82cf0ca2346c6118361164e0e445b485430592110c1608a1d1f0a26ea164ca0105922e221c8cd1b07850b060f4863507dd054e009804d0a160b5416782c30ca2054c6118d1b06c20e441e18b4508861eb41bf8ba5159e2ea45d6854305810f0e52a8aa5135a108c54043919846142c32889f117ca299c56d8be9178a2fb41a185430cda17c41608391098e130c86d43918be219443ca87210ff6132c28242c18be219b40ed8ead0f6a1ff42b284c50a09054e0008c230a160b3c32884f5069a346c5938b4509be110c3d687e906f61dd43c3845f01ba06dc0ba814109a63ef427f83db21ba1a9c204404d800219141c8401380260d5c5b48013009a0d5c1608152859307a431842c1869a0b245a2415380260d5c593404d80260d5c5b48b27009a00042f086c909923ad40a982c11a36308c28584f507850fbe251911e8787110c26f86510fa60f0c3d642c194022a040f4800109ea0d3425390111906059c772404d964e308c285865100020d340f18d1b009a280450e84df088642643e6879506f61ebc3fd84a7170e0b04509404d964e078c68d8c230a16013400043e18a6a14f428986a70d4a33fc763404d968a2db426f8443009a129c84c83bf06f60f3a1dac4ff0a690d5e00f80008027004c02f834d164e2d1458a872916d1017e25f80008027004c02f42bd869a051c50142a386ae1f4a12dc4bd07b106e6335824f0d79017e02f8b6880df137c081405f9846142c0008b7103721b242f08eb502a61b242f08eb51a3601bc5a2824b09ea017c5398bb909be27ec0f482a280bf346c5a28651069a19ac08184df00be1b2427a834d13e221945338d1b04b6051c0b38ecd1c25096e0f48339067a0d5411b825b0e4e3a5c85a42a38bc2194484c87cd06f61e7415141b996e2142c1a68b27168a2db426f85f1166e19ac37841538bc23b1c0a9842b1c45004e009834d000213d443982bd07c2137c5f18be7037217cc1da8bdc87c3137c000834d09ea21cc59483e116490fb62f88547098a0fb21f0c5f1069a13d443981b98d8e13d425d8d310ce606e40cc851f086639fc3098e84857b00041a684f510e62d1c1f08c35057a17cc1da8c2c87c32d1c000834d09ea21cc15e85f50be20ed461742bd8d8e13d469886730332147c21784330856105425d83ef0a4206e473c8e7f1cd202c41b3843907c21d743b341b98d8e13d425d8d310ce606640dc851f013a10cc15e8e40876b19d41c840138a1e004c00083b51645004e1a6800109ea21cc0ae850f00260ed61da867908861b1c27a834d1a6219cc27f81991026147c0a081670856134c205900f0f05) (ReplayFast.packedGroup 6 0xd9c1d84841873a179c86a40939082215404986771072141c42b44478186111c23f489f89f23f4a146c4f90519226e220847c91270c241838d508667140c199488589da118a441c2c30da521fe850868a90f71dbc30348798cfa1e14324832490ef0e7486a48738b1e123a437c1ff03fa21ae1a78f1290d3395c52246e38cd21b8a176c07905d90e061a883808473173411c472f8b9a21aa2acc4f70e5d0b761a882dc87ff0ffc474445788ae1562433c5e919a51e0e2e690de8def17948004597814a165a37ac5e70f051b561a49024881b00f437a4003807a000a205c40d0d66102a158c2850dee1b54158486580523c321f1c3e30001217e29590511dfd21461df84af07ad2136270873690970d3c35c4847896644ea41fc295210520ee7b5861c85cb1cdc3b8845f21320b941bd90871d5920de41b8c710baa2e9241bc5cb0b9e2ea23fbc7f721ad20c608f8320905b04541904829823a4624325901a904b190c32280da904702cc03f481f8a9a0e542b646f18de22c242758b1a8fcb283c51c47ad89be1eb23eac6490c820c7a30dc6610c351ede2c6864c8f63110c230478789fe14da3c2c67d0b311e0e2a781ed0add1dfe22081b888cf244c2338c208ec3153c12a475d85aa1eca39fc14901ce3e3a0ecd13903b1134e0fb84d28e53451c0cb88128e4f33f4518472183f21c360e587b28e170b3483746f189be138458243e3869a0f8a370c6ab02f509562ef856e84a3069419c42498492382c66e82511ba90926370824904aa335a370cccf049a374235ec08b012a0ada31cc09d0c711a3604c8f5c8c7f43f47a3463981220ada2e0c0151f71116e1b4801a821b030c08642e18cb2170432c845b05c118d604686388c631954661461ba27218d2269c35109a517e608e87b32036171e14e82128b8b0a8430445c1859a438a2dbcab50a062ada269ceb7098e134a2bec67d09761932241c4830269158e22e84410aab28d4287c32d12ad141644f8a3289a703b417c445b8cfe116a264c56f0c920bda263c2d105a6006a25dc2d70975131608a813689770b6400d44918c121882247c29f0425119e2838bf488b3076c51c43f78cfe114416c864c87c713d480943e1823204da1e1c07921710ed608e831a870303d417f43618c960c721abc1b70a690cee65682350466089c64b41b5819e034432641af836a06ba176c4fb1f590076659801d19d90af642a88090b522122151c1a30635088e196896283b743bc5a841d98cc63032081c0570446290a02bc0571ba501be39f89fc80bf0d0c41b40138026124c00084f500be1b24285405f8026124c00082b302062734009805f02060b54000806f16463c54249834d147e2dac5a084df036e0ed4346406f8002004c02f806f0cfe040c249902b16d1040e02f806f02ba004c0ec81031e2a05b665389a08207124c600800102da3c540ed8b43020629020edc5ab09260f0c26f81b7168e0ed422c416d8cfe0d340b68b250b5628cc59481e90cc242bc3cb833b1d2e0d54821416d8cfe0b5400084f5069a0bdc17c8ee502da05941f041d98a86017c037867f02ba004c2498c010ca2000417681d903b60a8c68d8a1b135a280426f87cd0f3a1b8449442a38cfe0a8a0edd02b13e107660ec801300be01bc33f8001054630045b681db16e10766009805f00de19fc249800120562c9a037c15d0026017c16a8651069a0bb40ec867306ae01bc125cb23092e2cca037cc0100dd0766009805f02ba0bb40ec8f230496125c15e84df0bf228d215ec4971655092e58d854314662ca45928b1903d219842d585f10a1a158c7a086bc83b3057402f801306ae0762037cbe518ea30dc0378c1083b3124c00082ed1a36308c32884f5069a2d141258b2709be1cdc3b881b71f0614d435384ff057a147c0ec842b028210241fb817486af004c24986f100bd0bb616a8493000213d41a682f705f23b940b2816d0a7a14d4353807580ea3b1a0edcb4509be1e144b2405f8026124c00084f5069a017c36485e1099214f4299863f0362204c0b3840f00eb388c1f18ed080bf004c02f8001069a124c247405f80be07843b081e100be004c0ae82ed069a00040db849309ea14ec27f82bd03b63fa41ab814110260e040ba80750c96191404a8c3f07160ee47c883d086af1a5c328868906c211641ab8b4314560d0c0ec44598d2e149c5e684590ff61e6486f4361909607645a34357865229020edc00109ea06dc7c186a70a760af41a6851f013a10ac1c08ec70812419c0b6885a8207137c2fc405f82ba004c081805f092600041598b690a86308c68d8651164e290c5a2844309be1cdc5b881db15810a8e249902a83b3110c26f82a283a3419c09b410390620b3c009849300020d3408181d106ae14d459384ff057a204c5b48141168a137c22184d30f0e20045b68ac10a0a2dc20e8c001059e0d3439082f882070b3c00084f5069a074429e85350d4e0af4409851f013a10ac08185b71d8d0746167800109ea0d340d8872110260bf40b38103013a147c29986a71c46103a081c35f009b3f2401d40138026000427a804d0c9612ec7e9404d8026013431881d90001013608181d1002612ec026815d000213d43ae900908e20dec1b087db0f32437c2b38e6d03ce24921b0d0d71fc61a2a081c1d1002612ec026815d0ca2000427a834d0b56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf7e26785c5066d0a9616682a507bd075e1dc867f0892196c1cf83c9097627e43d981d700352e567ef81f315492e4e066814a972303340c9814a971702d403ec02d00f92e162578f889707119c62b4b81844e293a5beca4f044a086c6494b75893629c25b5c015001607f25a9cfdf0ae10fae21b861486ef0ddc1f54b4f8bc21b247514b4182320b547ee4b3f869e131c17e4b3b8ae215d432486b505f92c5e1bf9126960b0e9489145b98a9616e2581c2cd01f20bea580c35302e90f0608e84ab15d6083476d8b01089e0f042464b0195fa2bea57fc5510782164a57ec033005204ea57dc01b01d221ba57bc56f0d6a3db2575c2cd0f652b9e1df910095cb0d3c8134adf9ee2104a56dc1bb0a752b5e88b8336885710ac8404ad18a02305a567cbf10a0e306a565cc1f107a30ea458c6430c960c7a2fbd16f0a8a22c226ac3dd0bee13521fdc4e10b9e0f741fd8996955b011c5454aa9869e0b4c0769026909719744254aa78b96320248ec39712392a962f38572860b11141824aa38b5e25f2550c497152f11041bf84eb08b92a560d2851c91e723cc27684e917a12a4e6818ceb17a10f0e2f483c295231924320831c951f0a8484246e18d521b82546c2cf05f52a2e0e58a569513126424d8b18950b3e3443581fe95070a3c8834a8183a63c9c13e49ff83ae084a003c36713fd001605d8f74800710640c08479000600140034003830211e40014279883209e253fc2931de929ee290851c8f6f162c2c8864c883716243db43b18ebe22ac19f4185830a106a001c003076129ce084813894df1c0c3ad820888f711ec1044a6b834e042409a443188620f12534c1a10241299e0c6828894c7011c188864d06da035c747845287670d9c1d9441b88363dba52dc0431f010a2602d82890de5295e1b690708efb063436b47598eb20eca24ec7030d121df424e4a558162184c21e47598eb216ca1bac42b06e92946305913294931ad417b45858a82161227dc34b1491122e25d901a87eb19fc245408989f61022031c0a907ea105c044806286c70d8c8344873886221ca505c6590cba072c0ff487390e6163c00c83c48e4b125459346ef88321c92051c05b1415013e051804e806b00d4083443b822a04ea044c6ef0875001e0448003000e0ec2527ca4f1b9a08d46474a4f845a08bc64f4893912635a2524cedf033a0cda50fc1b30a69287627284e91121286e495855b12b9031e6cb8e4f1af236fc0638ce8943313b42778b7693170e644c544ad89ce12b2298c4370a610b9622082e4942f110424b845e942b0e740e14a1389624042507c39d207e08aa506c39d17311f2e27884b1202d13461ee85cf0f961342505c2890819281e32286490b2505e6260817894030d9c5004a038c8a45220d5cc950b7a32820a8c1510355280602080a91e7127fe3aa83b284e31d6c37c414584e23dfc0a249fd8bca3fc24fdc5e50ad927e60758117094a04ea4fac4f70746446c37b49f38d2e173c27787948cef233c4698cc11195101e33b86cb0a3a19e420346778cee1b2a485cb8b0f0523ce47984e5121523ae27484e511d50f9621683e493e3179c1d48cd0920f09f405b807c906720cc48384e3183927be1a384e90f2927b629986b30c3927ae1bf87828a1f143c59b49e98186043a32bc6570cba040a421c18d02191abe2e688428d5b2a2c40946a58d5e1a9435689e6907f20fc30e49e78a5e405480849e5837614f24f1c67d064920568218f41222119c6338881493c3079488849dd836a006a4edd02910d927662f381f3221d275e2f3856e937b13dc1d18468907f10cc41f4251833e094248bc4bb122d062e0c3818b1b01004600c8011001a0d3467b49bb889226b633f811d0919093e335824f1dfd269e220866b0d82141c24a824e934b13d40a54823804a208a4cec4491fe5029e26f84430a860dfc89383dd014d265e22290aa932b10cc3a3498b8bca15d24b6c4f908dd25862cf85f30cd23baa1b0c64306c124de02d80591b1d24a60e58313053a084237cc183015e1be2492c925046608bc1138dc8924b249410d82291be124966eb82211b99247627b84709237194c27687949227005c090478992261e2248ac15b02aa361a3c4c789132226742cf89969227244c48a898f0b4a262a48ac5a10b562652489c5a90b5e16c462c47898f12318c2d38c5a8f13168c2d68c6c8e8f0a843024723830634fa38ec02903fe07e42f3856c88530c9c51c4273815e09ca0e9c1d3052e08421b7c42906de0f122c2c5a10b091c36557832914611c2e08e813c8db303f417f45bf877a3d222c0c6a70add1446263801b01d20be2265c441092e1f8c22f4475859a1c342fc44738ca2425c31586291009108607e84b708d90e1e325864509150df61a880f518550a9632e870a810f1b8c1838086847b16941c341c78d6e11aa043ccc11e82021a0c8c4bd06ad054e2a285f10cc20cac36c815320862f340c881c70c2e1f0c3e282030f4a08642df8581051211d41ac87430eaa107a0e3c6610be2151436c9043179a06440a9832b0d2e193c15382a50442160c3d187a504061f1410c85bf142a108429181c70e3a11cc26585110e8e1e220e3c1c70e4608f20a9c5450be219840a9868b04420df2486c3291295116e01b845a91f717544b648e992ce29141938ac2914f072c108441f883e) (ReplayFast.packedGroup 6 0x9cc4f4847902fe3662139c17f19f10436063858900fa01641e683c90052282c0e580431b72399c69380b910de15ac086417f871e433406c857c821b0e641c7867d02120f9460b90cd0afa397418f80d9082e3b0c6c9818b1cd611dc26685230219054620c8286818f19f402c83cd079200a489a8c530b263e3435985e90c8e154423583aa80fb0f3402c81a714e501660e58029025e1cd402c810902fe0b64066807d01d2039c06881ff0b8e0e647d780c680fb05fc06680c1002e1c0402c81810e6a0c041e683c9039600a4021810b0dfe1c5c14b8e671b2614a41398151029a338479d80b300fa14641cc81fe852f03040c080af019a0b6401481cb0832034484a8937081905fe02181cb0052282c0bf8c62850f08241d984791ced05fe39a80290086072c33e8315212a4334065caef1f19016639a8701079a0f2402c81250196060c1aa80291416072c0218d791ade31846b08419015e424c2bb867d0faa06d422d81ad1aea001c38b40cb8052282c0e58043019635ac2e38315061a295c068c0d101d228140ff40598e6a1c041e480291416072c02180ad052e032c6bc8d6f1ad6106402085c7062a0c3452b80cd01a2350c502841b00b205fc7c68d83048e0a1c15740cb8052282c02180cb06220c645454297824a0f246b78d790e020a140c180ad0e6a0f340148a0b0396010c0208419052e1bec33e90908df70d543ea81b518c50a5e14b81251aae318402d86fa8e6b1c041e683c90396010c0e98f2704223ca48a581251d260a0414f847b0e6a360c6bc8d6f1ad631846b08d57083a02bc30880410306016c75c47358c421cd47378e631c56319c72347358c421d5c632873508f23a1473e8c678612184455f4c659c76000c71f47579c9e000c7284701825e0f341e481cb008636e46e181251a9611e43808f2922963a4c6d7847b0e6b0c245594701879a04bc6e183c91b7204946a584791b7e10640148a0b0396010c3808bfb0426123c6d4829d1b8e188439a4701860215dc33e82090eae1c0408780c118c7295c86682f303fd314e6298a85839600a45424c53a26a152c1e4856c97d33c4c35a856c95df072c0148043069600ec67b81ff002e15342f38c2e95af14f40cc85328e471194764456594620d1445f4189976e314c60a849517d1061e0c48187030206346c241898aca05fc0c48d448acb1c8c69e43f995ae0cfa1f8c3f907e21592553caef1f862a9a630cd7d0a5235e262fc30b1ad52776021802713b9316e8a884ed09d6238a62cce7f0c1e38da61fcc3f1025315e32682f901a2295a5dfc05b05061bca4a7c947129e126c4a04bbb977e2eea618c5e718621bd48664c4f8c8a19242ca440f881e3dcc2044c498bb617644df4c458d561ad440e82690c4d279e35b86ab0d6a12f44f34c43885a43ea4dec9bd0c8e1bda48ec4b712391abe32886ae986f12bc08e8139186e005422880cf08f617e2620c5cf103530f635586b50c4d30ee35b86ab1e3d30e61df89ba986330c42b6429d8cfe0a7261bc11d02721c2c0138106986b2b0c195896698633f7c0fa8574985f1bd466d448d911a16c4467429d891a22c414e80aa985b12ec33f8f2f091530ae22490489843036c3a648a989ca22a260fce972111307660e8da50c1e370260ec6130c1a36aa60dc6530caa28ca60bc64905b2336a027ccb5009e33c208bc1172219304e06a8a689823119c61e40fb81d603ec00d4917822a245a0a8c17f02a12ec62788fcc8c7b176431e4b858cd22ec223dc67b17091096212847a800702bc00146ef815e1bba605c66b2345265e27089968b0b198c2c249618ba62582009c55700250ace25882b297a712dc5e949f9808627e25fdc29104252bfe33d8afe97eb00a47c6425389ee094a4ddc4a51375076634181d8971705c45c54b9182ca2e42432c04310c9149e34a852687fb13a41fe4bf38c9e31f253ec5cd14f9076633081d890c313cc7c1478b85ae2182086c78b021902d605a8f3497e302d48904bef80663c320a8c0a502a1103610a821306020a04206416f833e03340b7814a8157190c0554bed8bbe17f41de917297d70404077874c8a7f13cc2f2853e92031b244804bd5853a085a5e1c5410b42125c5e149db89ce0dfc24d89da8d9b03f4366497b92f616bc5ea4be789ca34ec5ba4be5896e405a044c3db011116ee21f86470b761172298c4e70a612f6e10990930a9e15ba5e1cbc30c0d01b602a806d017d2f5e362915897a703ec1cf846c87d717541f5485d8a9644042c9829f10b92f46329909a978f0e342344bc581ee04fa177c2ef0d15217621986048f7b0efc42e463d89d618f22fdc7bd0bf52f0e5fd8560910b03844424bc194822afc1948b6c977f2ef463685f518e12ef62f885f318d52eee6378c770bde31d25dcc67b091924be2e6892e976b144407c8f12976315142fa858284bb0d1c03084ef1d4a09725d7c3991c0d20fe41f8626975b13dc23444d589c213525d5c5c1227d20862d3882093ff0c7c190829d13fd1c860ce835e85c30b3417046df823a1b7c57e84bb0e412ea622a8eac974b13fc8014ba39e263db407c8f8c89b3126426c4b81952216525becb8116f92e8632482d905ae4334703481b8ca6206a040c0b501012e7e2f8872e9733097c01486d51ecd27e605c90728f830dfc3e045c581a23f42267c5130a69)) (q (ReplayFast.packedGroup 6 0xe6486680c30b26030403e8041000602bc3068007025e20945f8805b007a35747108e0b19ba063418480a9014500f6058803d1c8a017472440b19ae635b402ec36704661d6202dc05b00ba385201ec18d007a02c415840af8082394c6bf8e1f1cd239e4720818d007a016c1d980b10dad000e1e480c30ad2164c601839d073215ac31083cd177215dc00180af1f5e147c31080b30d122db2059c0410c26183471a855f19be38b402e8a00815f039c412851f06ae062460e816902d63e72001c3c918060e7431083cd1772069c00180d30311010620c841d082e397a003c0071b8a36ec6d68da71b6e352420e805d076602c4020877c800f02cc20e80071ae6359c6b6805d076601041384007883a02bc01e8181000e38a472d8e0f1b6a16f42fd4007830200f405780c71c4239247068007177d031e01e80c7021e3852063c181007a02bc02d8289030a1be43aa876b076610f453d8e74816702bc7298d7f1c3e39a473c8183007a016c20c8f8680fb018c03e80e9018d01f603e88248007184c3068d63000638b2031c3c9039600a40218929024a018c05981d30422452c14f8a07067d034e28f853a818b072c7c681ff069e0be205cc32b157d02ce43781152199029602c80dd00fa034c05980b91a82356c6b281871a8e03140a780a481730f340948d771ab63b14119868912c902ce03e8059079a0f2401481cb008624a479485c7016635dc6ad8ec510de44d41198689017226244b8899b07ba35c2069c0dd00fa072c014804301763c9c5cc8f5704da21bc60b8ede81670e641c581ff15f6006c2638e9301b5029605681a90e2a1c1c7a2407d80b201f40318cf3079234941e68d2f08f202940148a0b0396010c0598f2704223ca47498d15053e34745dc86211a6a183c1848ae2816721bc2b4817e814b072c8a585c7091e0c0468e8d35031a15e42138a6f022101f60e5804300b200a403e81ff073215ac2b480a500c60f341e48a0b00aa04e45f88193018e0c040bc817f17f64254109848f04f6027431080c306a606f429080d7016639fc70d80d31ce102ce0598479093a27a206bcd551af635c4069c5bd10f902ce0598e64818f0f348a58ec5020501f605283c9039600a41a781f310de01f2052c1cb00862fd47af838f014a0d245da40b38d122eea052cf5f00d3074c794803a80cb2d645b685af12c5018e1e481cb0052010c05240598792072c014804300b201a40318d7900ca365c052c0d3219a3e340ff834f1e2601f617c821122960a7c5034065805204a46df89291c9e060c69981cb029e019467480b31f3e1c1438981a9015a38ec1358f5680cb053c06280a5004203943f686ea80c70164063829f114e2a14063829f114e072c24785890aee1634031810d07920f3402c806900fa10640148a0b00860e6406b90cd07ee05fc5318cf51aea35846a183b301621d4c3738065197a098c41140658042055403240d7871e031c14f88a70396123c2c48063021a0f241e6805900d201f40148a0b008643340a880d70af90546866848f0b1215dc20c80411aea35846ab83f702fe01741d980b10506350c3aa86f302fa062c219851e818f018c086806900b20f340148a0b0396010c3108151018e425443781790ad20e7486683f7022a35f46ba8d611b06355c2de861118e2303c24b8be282a30f3402c914b1d8a1b54081410f80ba09c41d9410d80b2072c0148369017204340e98211013a030c7c681ff069e0f9c202840304f5030e1b480c2821b0da402c81cb0052031c109809d10de030e1cc83e681730a7c4538c4307322a12031c059039600a48498f2710de031c1c7839907ca00a403480b91e4e01640e5886f01763d5c1239093018e162413582911416294402180c3025233d465e8d7502fe00846a1815500c5030e6808cc51b7a05fc010891500c502e679380590052072c4378399071e02ec7ab82472126031c2bb826b07920f34034807d083202bc05c860b0bfa0f9c06186ef087a0edc6be8e830a42047408c851c81871da43b387550dce0ecc696859719c502e6148913280fb00a450580431cc6399c6938d6f025224a46dc8e47015e14a40c181ad0e2a1c6c373876b00fa02ec7ab826b048e165c670407d9b7202bc05c83190622072c715807d1cde123c20d80d7151502e60e58f27042238ac14f8e6f00fb1074308843c80d301641e683c90396010c084806903a63c9c1088f2922963a4c14f8bb900fa398c6938e6f1c56384472380c3083a02c40c68309014501f63108577007a01f420c810d021e11e4104875502a2344c68c80b91a3d05464f488431caa38943088ec5182a0cac4c0410f9a6e43c4728410d88321c0c37f875b021a11e4104407d9a6639f47278e8108f2210c2138a6e80d301641e683c90052072c180807d1a6639f4731847913d221bc381838f07321d6c20f8e73188644d4034821280fb0c0402c83cd0792072c014804300fa2fec84a82130b8e123c04e886f071e0e6486683e70182043c7378e2b1c22391c20e80b1031a028a087c151021e042c23c818d1ca1054620c803d0e061bfc3ad810d08f2107c70c8e330172392a086c03d1c7e387472880b98162299a03ec07d079a010c2bb820f021a106413987030eb60544212820908f2370c74180b9085509ce0638589060201641e680291416072c0218f3110de) (ReplayFast.packedGroup 6 0x424240458d8c6a2b6a2bec2d9105915e62ea804e8ad318d429a45298a522d622afc5070efd12b62ea84ac8a5316c44ae452386aa08dc0634519868a28ea288c67d0b2a1e141de86048a1723ac276890289b30d3c166886b09af0bcc17b44698d6611a2269c44f07d5120e1698482893f127c61544cd8d9213cc29e448389ea06dc7d890a9169e208c2418e1287630b540d1819f07620c92264c0030269131e3cb87a10e5d12ee07e9006893b023c75d448f86ce0c82139c35304e509f613b827d016f02dc15f448b86d20be202cc4f90966142a021c04300b1030e02180c28153010c054447980862fba22dc04318ad03ee02180fa887b010c618442b8086279a213c0431859109602189168847010c61f441f808630ba20ec043182d106e02186de8833010c5f5441780862ed220ac043107d075e02181d6881f010c5a9440d80862e821e0c043078110160218b3e8807010c5ca43fb80862bea1fbc0430b890fc6021874c87d7010c3c742a580860a921f3c04309150f96021857c879b010c7ef43cb808633da1dbc0430d490ece0218510835f010c0d743898086134a170c04305c10da602184c686cf010c25d433f808627f218cc04321990c5602185ea8623010c7bc430d80863eea179c0430a310bc60218eb6813f010c04f401b8086006a15ec0431d1d0ac60218e92831319740c442af8e8a444214bc441092e0aa2147c1df22210a2607a893a808f13ac1bf80470c5618b43589126850f18f44364281881e01ec0078ed084e717a403c827c84e3077c17d414587ba0512022c04507d509b634c8eb0817b02f414782be84d70834211415f82be29c2104c1f30bce132204ac2fd0127192c89d408b8c9611ba027c699109901261a980790bd209fa023c5d913b5010e02480950116011c0218809057e0cea024c20903be2024135804f1092011c024884f0126215c330804306761af44ec83d7108a124c361426b812629844134209808e010c5be8808812f178c425404f8aee024c34182bd041220bc02380970aee024c04a804310120cb45be833b104e1af47aa8475048e07cc41c86d5108a213c42b80fd0b9a17d441a804f06fe13ac5e1420981260cac40441ad86120c1c6a940978aee025c04a86088353317c6fd409390aa1b1425f80930d1d064e2e684d68317172c2f7861483130d245a7418789e2284a0c2c6490c8a192c2cc85b5140d06061e4859882ff17941d184f7223905f61ce84b51de61a9c354904082d719e478d416989f211c20aac3f10c2905463208643096a3b9a0a7c54f039615ba0a2c783206a08e2089c4ab143d043e43a8488821b18343098e4081cb13c422940d797e6122206ac2d507f1034e33286611671032e2d68964818f0d2c19b40c58dfa1d3c1c440a5814a23c202dc5e30a5d010625884f108e1001e5598b370656255a001c003039600a40218007024a031402d804101aa0b3417882110a22026414f8aff0241031609281cb0052010c8a5811510de3f7c0634007818a001a063cbe90e39031600181cb0052010c02d80c7018a04bc0208a070776131a062c003018a0f3c0e58029018a282c2c8858b0776277409c40c7818a000c2c783ce818b072c001805b00520f2c0998041059a281c14f8210818703ec23640c1859a0c7a059c445163502c65968497163902be33284d8815311ec22788168147138c58d406395722d6c195895c80bb2234459832b11a1016e01481ff0a961c7202cc6471841010606282f90d6a435201ec5e91d81000e00180078396171c84a802900762bbc0fc400380c601541e683c9039600a402180030cfa001c01e838f0732433425d805b03f201041318faf01ce01645f8813880b3039c107867d063e04e40cb87f28083016405180410396010c01e90cd018200a400183c9000e0e3c1cc83e50976162433e83010aee018c02a8a0b063e3b0c0bf89dd00ba44c47178e27022638e202cc0a30052072c02183cd00b2015403180030cfa0f24003803d071e433425d805b01820e641f2858902f215dc1bd8a0b02fe0fdc4ee805d04660c7c761887d091202a43448b151312260c28683fa815339c47308d95028a39ea052c8d709de2dea051c041000605e401e839d0086072c1e6805900aa018c33e80290792001c1c790cd0976016c0fc80c10ad60e641f285570b1215dc50580a3025e05fc18f80db06aa3b0c547819708a210545f69131014a02a4309823312c502a605481b708b202bc0c48689086e2c52057cd5d1b2238a471881451c7902a624688d0814b30040a681bd0a4202943098a550ed21d2c11985b2814b0294344883716da053431885ed04f608dc43e8489014a1a2462d85c30f2a429c3fd862b208502966c88d1702aa3372051c0430052072c001803d071e12ec8668063079a034409c4041800600f402181cb079a0154031867d00520f24003838f219a12ec02d81f90b12282c35586b706a62774020407d892e126c4be405d80c60294679404180820c7a02dcf15176a03a418f86ab0d6e010609c8ec30a66065c0de403d808600a41e48003000e162433e8a0b03963e340ff886f069e0bcc62b40078cfa072c89a85931f1a07fc2a8834f1769000e0018f290052074c06540038792018c1e681cb00863a4c5dc8211053e0a0404e80991e523c9c0e9857700b200a450585570ad2))) (q (q (ReplayFast.packedGroup 6 0x2fb42a5867d076210343058557006207e47b38bab037e053c13591010bfe0f2409d8119013e028433e857706020c7409f8a7f067616cc3d4874b0e921c7c39986e5007e014464a8c8b192e0a0c12682ac806b00ac50480350bbe43542a5867d0762103432c8493078e44041068319022a06d434186cf063e216c100c355034e1224341866108b221d410043b1975e153432086470732262c32c83b107b2000c2be886487632ebc4c589df0bbe0d8c2578baf0a9e15344ef8399022a04b400d8385999a00bc1b7840a86ef207c2b686470a9e030a1b1c6490c820c8418f814f0b8d05fe40f83a302fe15b42a780fa864b17e40a787b2862f024404d81bc862b00c441183d8854713ac46e42798b9e0f748ba424f80060f520fec4e509ce2dda0d1c34501c22f420abc4410a0e1394127904f0402037453540eb8bc60c44313402b805602a60548b550b522572007c019001e07f2054c5a10b5e257a036c7d50b25010e27284eb12d500ae0d187d1034614a461c802b008606941d881a505460c92021c02b034612dc2948c3904f2010c106858910e60c4c03683cf032e0e3407d8138808714a40d1802b04f217fc2fe84b70152111c1eb878514060fc402a811501d6010c04f40a98a52068c0158279096e196c1dd858700da065c05483c907c203ec232878a815314a40d1802b04f2161c0368119077612dc33e83d900a6123a036c529034630e401582790bfa02a42ff85ed0d7a12dc32d867d013e015416a806d02ae0f643268e950ab20e7c23282bd027e30041aa86830c9e0c5461e833d046e090418b87fb0d7e122218bc2030b2e236c397883284f312dc33e831706c60234310912d0c3a1aa4352827904d610d21b1c4b7062e19f43108363064b12dc18b86210cb619f43028595062a296c32385530aa20f645e9842501f604da18bc67d041e0a4c2ca860f0d4900ae0d18529187200ac18b85fd064a147a18bc31705460c960cc81870a2d0a8e10783848057068c25b8c39064a114c08c837700560f3c43c838d041a162415144538a52068c61c83250bfa17fc25b865b013e01541eb83d9077621cc1bb839f06c21092223c4b700a60e7c1ea4377877621cc4f1864b17a60d9a192c1a3096e19f42948325041e08341bb808d0c4244b430e86a90d4a09e421ac59307760a8a1bbc325041e12dc33e862106c70d8c2c983cf07ae0e5c52d837708690d8e106820f07760ef42c580fb06223ddc52d82a303f60e7c01c43258cfa16546278647064a2f4c08a83f08547196c15e83e484f30e7c1ec802708e1068e294803504f20a8c0d181a50762068c0d2851f077a18ac30241a3859a19f4060831d0346121428f85fd0c550a8e13c8529006a0d8c0d282a3076317f428f42a38a520a8c107827906c6069401a8385870a147a1b1c2790a5200d433e83630bfa0ec428f43638a5200d4151820f04f20d8c1c2c68f0a2d0d8e29480350546083c13c86830a3e0234310912d066a0e1428284890d86111c22c42a384f20a8c0d285290c0a00d428f42a38a52181413c80350546147a18bc67d170109e629480350cfa09e418b820d090a18ac2c48363059a197402a8edb07a60d2422d43638cfa09e418b820f0a5200d4242862b0bfa1b140608119013e01541b143178a5209e4166865d006a19f418e83210afa1b9c35883bb0b0e114c18b46ef80060f4a373c67d0b2a3fbc2a98551082d18ae106867d0b2615443154485841a0eec439862a86c70454166865d07a60f5c5568127200d09e629480350dce1af42bb8683060212141aa850509121b0c220836308b2141c4d384e5209e1b0442f820101061fec3fe87030ede1de43ad860704f211f2242c4850a5200d4373868306c6116428284890d86111c0ab8434888f1104283867d0a520b545a0831f088e04242f681b88dbf21ec3fd410b8d2a1394283864f0fa61fa43f590c71d2e1ddc3ba81830216302a2cbc70908ae1e52223cfef0dbe1882036c06d000110d62fe843480db06bc04f831100d90d8e36484bd0b2d042e50b84410c0e111c23e847f02163b741b146eb8776114c3db46e789260e143648597815217f44f644858a5218140548683091200d434184590a0a165c3614385890a18342d78385179118364b9849912e912165fb849709362a8a054c6c9097a2b6c4f68a1f0c1900d633e83bf023a12bc2c88fd508f6443422884850f0a450c7a6820d203a0664054805307c20f5407980348dbf0cdc18888aa8daf06d478946c586b60d7404f46bd8cc21af2361c9570b5e2cba35ec665180a16bc4c246b18f0a154c2a8858f8692105a082c1050b1d0e9627b844b057a03ec1d284708d4b154c352441989f2191c20c846a8d4b191c2a880fb08d51a3e36480911231121632384850b2518ae7f78416826b06bc079813480870674021461f93e6013c47340678d92019a0d9c1b30279185636485e10c27240420a84cc8c1f1acc354861e8c1b17fc04f46058bfa0ef42cd45fb86ce0c722f5c4ed115117161df867f023a12bc23d8fd5221a22c48a185928a5314a42d580648b6b06dc5e240658d0601922cbc4410a0e126433e85970c922a4419083550212269a2cbc6610cfa1e142ca83ad0bda11f43bd91048b23047423d83bf0c8e3f543c285150a26083c04f805510a109762ee825c8b1f03c400d4481875a) (ReplayFast.packedGroup 6 0xb3c1a48edb1f920cda2b1c92f149a2d5a2afc2ff05a206141dd81048ab303841a2873703461cec8d244138bc213dc1cb855908263cec77083d28817102c56284ef116d102e27684eb11690fd620584ed07e9153e33d8ae68a1723ac2858bc8890b121450e897487c3077c1f0453d889a0bc229cc9cf06862902294cb1309de233a288c6831781139e27784e3158d071e0e382f8898b0d1c4e444a98d06018a251c6610d7d124627684eb11c1123e319845c890b13b4272889489070d1c490446fa132206c22080e1144511a627688ba88cb19740f1835101ea120a22dc3291475114e26f8ae888a300ac02b42838bbe0a0a223c39d07c110ee411817a886b0e4c4fd41bfa12a06fa212c02f006605ea20fc5eb114a13a452e43d5953a0f5220bc64913fd00c60188c690b9e2e721f2c34513e50f862b885750c8e15342a786b301f611ba1aecaf701d20f3212dc4eb161d04d62758b1282572d9c2e78b1280cf0b545c340318b9617545cd402b806200ac01bc13506b900ae015854b0cfa00dc166806700622bdc0f781f702561a9c35986b5140a0be41d9837110ba14e40d7c1310a6504ae01b802b0a962bdc0fb81ef0cfa019c2b684bd035e02c4074843a806f00dc2d8803114820cb401b4051a086267c35f403780620d741f2802b006e15ac018812b04b6019a01bc3e500ce12f401590d5071e00dc1b3854b0cfa00c432c83e100a2107a1f0d0d5071e00dc1b3854b07c207e2085d10f0d661a9c0e1853d021614e2205c96909de22421fac4eb111d0f960158031221e1ad42a589d7038619f432c85b9071e0f941b383e1063215f406c88ab06790f8633e820d04d61444150831c86ef049405540678062019c09a837687ab24d42d28938876315c42ba864708d10dde018806706bb07f44b143018ae22cec137c54d0a9e0412100c5e7083d07f62d2895e806b07d401a856c837f084c1488276826b16c42d48b6080cf00c40158067073a04ac25b83d880cf00c401581bf00ce02ee5db85b100fb01f43064067805602ec1d0838f06ce00c4033867d2202152c2ca83bd0e8e1a6a033c02b041a019c4ec867d0056152c32c80bb07420e3c00d81b507ca277c3678115006206fc341885b040222c2033c02b01760e841c7820d026a019c0fc4135805602ec1d0838f003619642a5836707ca03642b786b5150d02ee018802b02560f6424980ba8257152c2b8867d00a6000c8808595077a0eec3a385fa817700ac2a580310cfa0f4c1de80bb0b2a1d1c8ad40bb8056152c2b8820d0ada179c35a83d30776105c0fc802f041e0ef41ec803101760464095809f057202fa05dc3d30056152c2b685e70ae21ad41dd820d082e00c40df81f9041e0ef44ef8301026a115c05d41bf8a9619f41df9101041a058418c885d0e590586377857082170f1c42e40bb8d0a042a033c1ef0b1d00c601580bb087a005c26c80310056177c19a80bb087a005c0fe81bf086212f41e7837b022a14bc3648f6517b6019c50786830d121224282831b0e4e0d54275816083fb00ac01880bb087a103433e881d0a9600ac32c84bd00a106fe36485df094e114408f83f50a2620ea05dc02b0bbe02ec01881bd866a14bc3648f6521fa0ada05dc02b0bbe00c429786c91eca0adc05d8ef5037a196486a867d103a152c1c782f1037e18d429c86b70dad06fe2538142837b00ac2ef8031066a1b247b2852f081a0adc77a90fd0d92177c86a867d103a0e841c785c103f2053c8808a05077e0f1c072853c82c3128c3b7856280cf1b242ef865900ce12a40de81611d8e09bc5a741bd8cb231145a74043938a0d1c4624031805600c402185df037a07dc0f780351c0e0e3c1a483b2837b15bc5818034835f0c641e6856c808706bc0158b8d035e00ac34183b100620f840de8001087a039c08a81f5037e010c2ef850508b2155401a810f0882381c1bd885b08ba069c783410b8d061224282845910fa155408589a90b9e33f2021c04303fa139427385a912d1010e1ea804309d616a45c74325823e27fa0d7c02b0bbe06bc141c39d096e0dda0d7c031035e06f40dfc1bf06ba12641ea41bf8936125c5fc85a912f906f60188325005506be018802b035e0f8419283b1081a102c1bd81bf013602440de86391756188442d85ed0505102e2ef856d0a9a00d402981f507a618e42188620864b10342ef832487c300ac01885df0aea15bc1d08034835f0f841bd802b035e0ec4018840d0bbe0c940dfc34b11b21a0c32784890a0a1c9c43e8695037e173c3b9876d0eea1fa43d78e97170e28f4196834511190f8601581af087a045401885df06c615b20dfd11f0c0e2caa0d7c02b0062177c0d783a1006a06fc12a43d5979616a44ba435d976616a44b942ad82320d7418d428382121414341848908b2157c2aa41bf83f21704018802b0bbe20ec0df86ab0296073a0dfc0990d1a12420d7c0310056177c20683250cb215b43dc86470c8215342e086d110ca0f4a01ac363022a0f32018c02b0bbe43541c7881d00620bc407486d4806300ac2a581bf0bbe435433e881d01622fb401a8031035e093420f8000849b039c26241bf8cfa17fc107859481630f24001910081432a2405840318056177c206867d0cb2152c018841f006a2074028c1150642000c01fc1b5027500c60158035141220742ef90d50742)) (q (ReplayFast.packedGroup 6 0x10b64e188c3165a10962e889ee84df1bdc13789f4820b192c08244218002115a1f2c65507c9106678a8464880f12cc2da40478936011a0a9c5cb02a50cfe1fe833e84d7154c13541138a2a044a1b5c36b0e450ff62a68434861f0c3c60942538896094a1fdc4e510c50fa624d8be6878319ec1e043d587f607fa1c6c5d90f810e262fa85f686fb13945ba42a58cba0a920d2c1a5080d0bb627084d082a716a40a9425984e6096417643798d921eea1b8c80f0f3e18b4374433383260ac2180c8b3068e26ba16ec9c3068e230a0c9c54303250b1e5a68b23010a2cca0c9c4411106064a158c9c1068e2302154c8bf068e26fa14fc8d3068e274a13cc9cd068e233212bc0d90455082674a881283fb22f42718ae8820b0b440828b0506d10776272825681db2c6448d88c2816702cc58c40d9873e0e34082806b857a211a032c4710d6e0bfa02dc44b020900de032806b068200ac34181fd00d6016c01b85390b62026e4958343124100de02d806b03ba00ac0328341059e3b6c36a8ee505ba0e2407683cd006e10d41c780d90776026c1bc41fd8412040a0eec7ab0b62120c246410d821a31620d1c739147906068b08a3282c3227c54f84190c86060207fc0f709f22c0205dc6a106820cca04dc54b07d20584216859a80d7019403580bb01fe2e3404d40ff817603fc1ce81c303ba07bc15e84208177114401580ff03ba03ec03581e3017503fe0d185b103f901ae228806b01e30e743e5822b060203c422582f080d7016c015806b006e0d4427a81b701ea05d47d880ff097a277c0a789d900fe419c1be406b80b601ac01b42638d4e1aac13b421190562d9c58986f116862dbc13c8b60826303f438840d981b20bc400c8371056103fe1d0842501fe2cea035c45100b600ac327806513b2277c3eb814f034616c409883f50e6e1a24035414f83ba03ec0a741859b3e068409e40bb88a200ac03281dd01f602ec0a7c323029e153a07dc65d030902ee02d845100ca02ec0d185b113be27643eb80fb0c9e01ac098873680d725543b881dd0cba00ac34180070882181c1bd90d503861ad40f782a900d60eca0a7c29f042207bc524814e83bb07dc2dc41a380b600ac05cc0b912c50196015868300ca16ac031406580b601920c2c18507760da20bfc24103b904c634c8697130d026e02d84390b6204c404d81a302fe0f54420859282ff026c02d83d50872026c51f85cb0d2e04c40d1817f1016193c3f487630b622104498892d11120ff448f41a38136016c3418932813710e42d885a50056243404d813110ee1acc4ef84390b6200ac66a8a0d0b6200ac3448329127e250c4a682c7128904c609884390b6224aa098c131068a10e42d8802b0652222a098c05b006e068c4ef81308347016c01b813101f610e42d885a500560ca413186830c9e251c49f894d1116253c4a084370d2e1fc423781a309fe10fc2579180826300ac21c85b10b5604c20bfc5e502fd157e2718b7281f7016c46c855f01f6277c2d5850a87fb28fc01583fd0b5f0f7439e455f81f616942af84e509da24122afcbcb09d223b2151c5fd14320a8a2acc559114a13ac451455989da13bc5234491892223bc27588de892313b42778b78814b1244052451981c2285a288c49b092e29b2237c64f0fd21dd423780e10ab20dec50b81df03862b8221cc02b00b6144215acaed09d222f2131c5cb11f504c6194894881f703ec47884e9179d03ee27284ed121103ae51e8345119503261a58812817f1464464409b80b600ac3418bc10b56032202dc43900b6026c228405b8872016c228834f017e07ac0f882bd07660e3421040bf8cb600ac2af82f681230e7c019847080e30af425b846b096e2f1c07d405b88a2078402d406b8776061202dc4390bc6016c046809101d61aa4035807115bd01ae02d8439056a0244046808f0c4218242288ffd00560d7c61e85e300d600ec76d826300aa02a405f81310da901ae0f8806b04fd02a61eb83d907760eaa02dc43908a2016c04dcffd0151016e02d84510056026c04e835f0c0a074c01d44fb84be00ea02dc02b0872016c02b8297887a0d3c30642439672125c594405b88721144121863f00b5090e0548243087211441a7802b059e1a142f685ff013e13ec11b8c350b5e0b3c30e802b0d06018c0038c0b0ff61ff410182970e5e25ea342c6210c7f0b3c18884fb15063b6a2d7c02b0d06018c2d7895a8487114421c834b048610f4306c1f30c1a03a417e4243887200ac1a58451048602a22c5c1f101f22a3226bc2cf09ae1b52121c4af0cba0efc0c2863f0b16027c12185ff0b36074c063463f8cba061415881eb05ed18ae1df84af0b16192c313c11b04a2454a229c45315a9187647585af14390f8e32c83e28c1f2b3c28188028c1b192416882d30b2f0c6470343e38bbe0f8a21cc4390b2d182e31f83348bfb286447644c5898a23222fdc69707da126c62845eb97c2126c6254577890622322b5c6d50ad63b6c04c85768b67232c2d0c3471395165e01580570b2b1b542b582cf069202645c988128b2722241a3891e8987130c558458fa25613943f2458b8cf60efc7c545898b1223d427588e48b1313b42778b7e8b0f22cc2768ab088d311a456984e9116d15de5c98ee48adf15bc4da85cd136d15be2e885db15e515ae16783491db615ac3908ee48ad7) (q (ReplayFast.packedGroup 6 0x10c0e882110502015c34b834f03e6226417f837b01ba0a5c5698c4115910a5e44c837b008600dc34b8aaf1562173c1f4428183a2010c02b826f84de3ff4180426f8872000210ccab709362ac2108c1d100ca015a104cbff11590746021803704de0742045c0fd0c4a1abc0ef837b0db20bec35b808a83a32adc5578ab9008e2ac20c9c0fd032505ee07e891c8087010c7e741758ac218dc230407f892e0a1a02ec5e100fd010e02b82cf06920ca42b5804300ae0d2c02e814f83e6032407c80e908060e4c1b440c983e617a417e80c90c923482064c1f305fa10143248866817f13b4160405d80ae010c02e8037017e053c08982cf0daa2e4c064414f8d06018c01b805d0086015c07a82af065608640ba40f589ee1b3205fc0bf03e605ea05fc68305123c04333832b00c60e044ad895503be126c407407f895613cc266890103760a0403a404d9f4a28da021c32b12a600dc02e81d100ae0e8c05f802f067e199c3eb8697009a0cac32787d31d2e1f343d787a7008604c40a78211052e410c1838b8512bd0136021805d03a2015c1d180bf005e19741a082cf00fe19ec2a5862b04121932021c683074601740e88057017e00bc19f87d702621a5c01b864f06fa0aa402183dd009901fe3d5829f0b66054c2bb404d85620aa43d5829f098a0dfc868402f836e03d41a88fb1151a00bc03f808f0b9201321d1c0bf03a2015c20c8594872b15142fa8670871b173c30f433f826244f205fc0571ffa015c19f80bf0d2e00dc341864f21fe078489e837d8e6e0cac3cd806312aa27ac4a9433f80ae3ff402b86a1017e00dc341832b00c625544a9895908860cce36a80dd07190ca60f08056852f2d1c5b7881916c902fe05f81d100ba127c1bd8f01026200dc1ce8296860713bc27088c4852f0ca4386845b114213bc35740bf83a2017424f837b09e23c04098865b006e15944348297073a02fa178cf7b14810a5e1948379148216bc86841d180ae07443e8832b12aa086624d895a83a3017434b8667006e0a5c1788a99060627dc199833f14e21964333803706820aa4158868b059e1f6c3f0876f0f021e9c1be82fd03a2037407c80e90bbe117c1e6863b04310df616783411dca05046c68042867f0ccc14b805d094a03f436690190d6e0e541d4848a86670c0c4fb82f115321a5c3338037084229c2181c2f100010b4653882d11ab10bc614b8ffd00ad0b6e65b8a3885a3193c3ca837d09d62c2a14bc057006e1a0c03181758cce1d14407403980a600e209bc1b701ea0d440ba9067026d0a260db828883a32a3406e80f901d2118c1e6881082f717941a882f70c920b4c168857307260e9c00d409589e212cc07e81b706a205ec0ba8095104607420b4c0fd04a604140f141018bca12f44ef83990a7e3b041b78f3b07a102ce2888a590932297202ec6970cce00dc3418169020202cc14b805701e20cac4b1800700ba25542e584ed092e29c47fe84828583137c46242198432142434b82c112361eac24188210b410b065928b211042255214bc1010166015c14b85df0d9212f42978f650d1a18e477a8a5b1b3d02ce34180b300c50abe195895481db1e6415740b3865609bc02b81690cce00dc34180b305b60bc42a185cd0d2e1e6407682c122210b6e195826f12a902ce341864f069e02cc4aa82db05e31f6c3458497000d0b6e2a186970f321f3c88882c305b50b060ef86670c9e11043e782c306920bda147c36f07a102ce16080b284df1f4402b42598d2e150c2b083030da5064e1d1826f04a614f4891410182d2015c333832b0326019405080370d161f6c7fe810080cb03f425b839d08da1d4429e806483271a5c01b864f04b202841ff868b0fb61f640c98563051e10b20c9c0a10d06001c1a780370d161f6c3ec83ff0d2e1a0c3278192851f1e541a083330989064e031819312a9096607e84b7123a09643ed8e890d1509663cc878109a21e0c888837b03be019210cc88d119e2084465416982d206dc27a805701ea0d440ba9067097a04e20cfc3fd05e20cfa09bc0f509ea06dc1a8817502f612f428a8137104614fc29d80d9833e3cda02cc6ab00b1025602080d903d602520b4c32b12b60cac0b480a10d2e199c01b86830d161f6c3cc876f043213e412c895506fa174408185151241096634b86670d0609641be85cd00c509668958b1f06a20a3c17f42198cce05a405080370d161f6c3b786830a7208640008007010a037428a81028433199c0b480a1006e1a2c3ed82030f320864254911104b2077c1c084208433199c0b480a1006e1a2c3ed821909ce2cba10cc68302d214e435083410cce028401b868b0fb61dbc3ec83290d2e193c2548193043114e60f0912a8a2b07cc5548ae50c920b4418c8aa489f3037407a83291466021451a44e7960e18f458c41699d1203dc33380370d161f6c3c084b702d20dec485880d171a13465868b49165e42ec59e448d8cf61ef2237c98d0ba62662212c1df03e6444455c436986d20bda024c049017a09ca080c6970c9e22344ad8425124103be08080ef07990fce2ad8a1b03ca268210cca3514622a84519418b84320fcc0c542598b9a0962232c5cf1599114634b840b0f2a112e2e885cf1361096640785431216077c1bd825881db0b740764439955210f21bac22b0d563edc1ba8bb0886b139c45a804f1171) (ReplayFast.packedGroup 6 0x3b43eb88d908ae035a076c0a511b2004c0a9803704aa1ee43b0837b01da07641c684570d161f6c3b78261032a29c2130c9d51352181c44288c281db19242fc40a582a603b41c680ed006e054c009845707221f5c34384bd0c9e300405287cd0fa61e9c74b80518d06122443e82b506aa014435f832d04c10ad61da8829040a13fc5c28bcd16c103b61c887d702a6115c01b8c01056a03b21c8c5df0c160cfa06bc68301ad0e2689e8388871b141424b855487131a0c282855509121f8c30340ef8c8e03bc4b64323823a0c8c1df899522a50e06323841686fb00c42e585d519822e9a1bac3f5065a15621b4c449094a19fc08e851a85bb0da419682dc86e3179c887436986d226ac2ee8a5286df0dec3dc40c3896e030a1b4c5d50bae268a0cac63308ba0fb2090c13f027606540904311891e1e5213ed095041609f217ec3df06221882151c293057d054e1b48012814b0a8c2c483f5014a054c24842a7854e25920fbc1f705f90bbe33282ee835706ac2374369a00e0d76581835c868f003c764834686a31aac17c43478cba3af219fc5df0a5d0a9e1538b6c867b03a407c801a8667131c8884329962a2da41ee8b44854f0a9c4e8430381962db2180c30111fe1384471430189de138c5c442ff86de0f3a17ec1ef05f90b7616e89270bba25ba17ec3cd0b2d0bde0098964808b011429842dd8bae175449142d38e32173444042d1873a0ec2076c64f14e21a2c24888d70fb61f7407642c38d161f6c3b78799101e416c6038b9b152e2f720d7c1af1c250b065ce8c0915422f7a158c2b1092e0b7215ac6630cc22d9212dc25b14210ace2a08582851f0a3c20442af85a21f6a127c24f13a10916543824517250a5e19e82971725091604c8245052d05be128816f10250aa67e4829f866e0d7c14bc337033a0cf2144c4bd0d6e1aac4f241e18d2a121a0eec1e103b90a061b683d084ef094450f42718d322d1a137c3b90c4d095e4838276817f174c2ec8b12812b02fc04a4093896603f40494253897211ac3548ef2849f0d1c468423b8bb6174c4e74239857a095a049c09305f10866328880484231a542fd4209813e0ef41eb41fd87760db4127859883c3183c6198501181907763078c4a83a3119c5c18c110a02306209bce01044238fa098c137026106f61ee8388835717342e5898e833f143413641438a2e3a0a09bc221044a050a098c131046204da0c9c193044208946544193993a08c46f6417382e60c2c1838d6682e741746fb416984be08ea0a7cf330491050e7cc8caf0b7a328a09bcde71be637aa098c1ab193504360868e851c7e184473e4105820a04c209ac9950a6904c65fe8c550a1a2b2a082c83d15a22b2a07ac135072103c62b48f3c81db1a841c6855f11a902e605c8b1e819313c482486c914960f3c56b8f208173125c59740a386062c2427188be812b028c460408b8f32080c3c1855d047101761cb83748087198c33085ea805f199424c8a708027010c55e8095008601742c38013005e179407a8399011614fc66c8cbf0322144c7688ce5003215cc0f081f8812b03d402b802f002617941948043012a1a5c32789df073214fc76083db01720c044dc87cd0f5e30a205cc34f019201dc0748402805f010c04a802f0652015c02e8013006e193c05c8ffd060211443e18c350be2185c4d782a71279025607a8013011602542ef84ab037a19ec52f881d0162050a045c05d002603d4021805701da022c2058101029e102a076c05d0d2e010c01b808b184a025418082090325025602b8ffd0025022e02b801301ea13d409b405d802603d40788056805f172c232401381ea010c02e80570116114c07a805700ba010c0458587012a004c01740958512130a045c4db0d3a1a8401b864f096603f4238837b011607f43c1879b123a10d2045c1310566025202ec043157203d4076805701161a5c02180370b9a150c0b486af0c4a0dec0ef8381020a067c02e81d102e60b0c0ee8661186907763278ba914e105ce17b82fb0d6a1aac07c8ec102e621820e8c9b315ba149c56c419f8c4a077c357864f0b9a1a5c3e98543069e0bdc1618ab1053e115434386d2820b00dc0b4864f0b9a1a5c3e6879d0116010c082416981ea03b402b865d0116010c1a0819f02d20c040c482cf0b161b5426b80b9158624f407484d302a62aea0cfc043006e2ac4557833308862ad2076c68300c6015c04580ec832729c45588497156503b66128043006e2ac455980ed092e21b20b4c2890025041655789eb1561022e07a803700ae03f4423864b05f20d04341808b00c503d6021868303a2084407a810508d2163c0f182d3033d04160c9810281eb0744021826f01ea05ec10c40f58422010c07a81dd052d03d6137821103a2010c01b80f501fa30941298169056a203c082827084df08440e880430d06163c3f284e9101a22ca108c1d10086015c10881930432074402b8211029e010c1378037135e17445f98ac2829f0d3c0a7421180861a5c01b864f050215bc10887370f3612a48888043135e079449e429780862ac2140c04300ae0a0401b8296853f1a5c2e6862514e2077c31682ff01ba2f4214bcab1156e126c55c8edb0daa077c21280dd06e10a0602b817b03a108460008300841317444d741d1808608240218211043200dc021828103a2112c5f98c3483a3))))) (q (q (q (ReplayFast.packedGroup 6 0x6fe1a58fff076a0b5c0df42718d06116478585050936076c08e834b005612bc61b81a7062e1224330879109fe20a41c3819705f9071607581ab1e16155c2f481c484c3000c05541c5869612bc61b823f093a0c5c3e4817f04fe0ed40cb830c835700ac2ab8047005e129411f4199805e26744dd842f094a0da48a08199076a000c38540eb80561a0c22c85550932076434587d91d2e21f42448c0b0bea06f206bc87d0d461e0a045c1d90bc6077c07480fd01ba0d3c32e80d7011612f41bc833904ee269206bc1d90dba0b0c407869d038a2c8a045c3550d92077c07e8243049644443cb8e9709463bfc2f684ff0c4614ec5c8913080ef1a0c24486950d16141414380f50fb619442ab81ab10fa150c045880f0f9e0bc417180eb01ad00f603b839b0079096e3e3832084b3034c050868b101e1f6c3b782c6838b071450b8b2a847f04740788afd07ce0d9c3e387b2832b076c03e802b0d06155422c85050cca1a2c3ed876f142e06542448bf30a0e0bc41748c47147d076e242832d083d06ae0d5832d0dd9075e1aa836083631a0c01581b1008e3c54435834f0d96075c13288c683af0d3c78a865d09fa1ae2023c68301ea11640238504836302bc07e886a815f1a0c0ef802b0aaa1164057887c811717c404541a3884e0ee414e4181814206020cac3ff0ba629044678b350a322c920accb3309322d320a2cb1b09ba2c72059c73702b2086203ec07d065a02ca078c019047d03b611086e281d722bc2768a64819319442ed81e91d4d02961cb84b1019101be00b84d28063416c60f8796805f3b6c018802f009b29e451d402f802600bc1a0804d1eda1592026c02f0682004c7b68013005e0b543508341005601bc052866500fe21c402682db0932242c345838310d21f6474b87db0406126428383050d82243c1b2835520c23f92026c869005601fc429865b08ae13c41bc82f110e2150c2f8804d014f1434076407f8cca01fa052ca35068a230a037c02f002600ac05282db008e01bc42940a5805e115c009802b10e221a4253804d07ba0294429865b09e2127c1bc837b21a20bc2052c3dd06fe029c0a28a7d09fe17b424680ea805f3b6c39380a513ee3b6c017819480df30e4037402f814a1764009802b0d061a5407881a303b600bc2aa41a3947200bc51a40f18c9e176434a87950f46004c0158bf3092604740788449137626741d684ff0fbe0d541da82050b0a42c40de40f18d2a02942ec8013005614141bf80f0814b029476d81958d061222052cedb014905f64e089e1164505861bf8460814b028c0b084f10cc21a542ec801300561a0c3278bf30f2a1cdc3e984930f861e6c3d0887d0a861abc3128259014a0dec17180c91481058600985d9227a00ac34a864f0e6e1e6c341850513d621f20a3c147093d057e2a0879b0f4a309c82d41579bc2370c6438ced02be221a07dc2cd01f505460a8817c82ab19ac0ab40d1877e1baa067c0cf01a1043e087845882a712dc0b041498baa2f620a3c1d7137504ae2a58362815f173405740f58e4e2c52079c2d7083903b622282ec814b17c40aa406f8cb6112433f811d13762f4c4ff83b906cd00c60188371006d00e631a9136806f00c450a80130062054c341887d0d2e207416e80390cfa00dc0e1806f06f61084078406f903a06dc08540398062070c018881d0fae054c22b8013006e0dec89e850500720e340764039823a0e3c1d0832307cd00c601c803100de03bc2b8406f873a00e601c806f0026054c32c838d0cfe04741c08570807301bc01880130f7202942f38353154a00e40bf86410afa0f32052c01302a600dc03787b90a0a00c4341887d02560b541a684890cc2435c0d187db0fb202941018e9709d62e1c587406f802600c403780f313ae192432383530e7e0522079c2550ec2191c324873f063101be018806f000103c6341850507d21162037c06f0062004c07a849309ea0e840a981b701b60c641e680f303620e32037c195002600c41a680f509ea0e840a98a9b06f600dc0db84bd01b60c641e680f309fe06c40ec868b0fb23a5c0788fb100de03740a341b1897a06dc3ae870b0a26082c02a90e8832b0f8c0184181855e1a2a0a3c68b0fb61dbc0ca8463030229c207ac34d09ea02340d881471e7a05da079c1b709ea160429b406f80de096c80180f4807301cc079803882ff09f40df41498bce0b541d08319079a09f40bf40db869a0b540a480e7022a3a6c06d41a38fb23a5c3ed82030ce62e1c0d14223894a0b42018c447006106f64af832d147902965388bf304e1010e1118a408063054c0188037002644f40ec804302560e34033c68b0fb61f641018e9700ce035a021c153006200dc1b780a4806300dc0a9801300860b5410880310d0e124c0de832d0d0621f4446895307ca01420dec03702a6004c02182d5042200c40958687037901463fd87a300a106f651f8a45147a28c43ae8a37040a06f2095c12b0baa172c588403185aa44f413080d70c9e00c487387db0fb23a5c7ff835506fa19dc5b389f31625098643880eb05e221a455385231a1d03b632780ed0fb61a2c3148d3a84231d842fc40ed8ede0c42052c38d0711019e1a0869f10e221a403380ea8087054c22b80130c9e029446c80ed0fae0984249804304221f343e987a71d2e02840a9803700a1098601b8153014a) (ReplayFast.packedGroup 6 0x5e4244869508b2032400486510a1e03b407587970eda034c0f3887d0b9a08741bd8a9f15262c9c03887d281db0004064c0d702f2002406480d992ca05e400480d881930b540bc84890012234422c84e90b86035c328850f0cd6141c06480d30b462d8c33e887d0b9a1fac1aa8aab0ebd0326283866b0d2a13a432889d10bb607843f585ed06aa25942d6823316da032411b8fef066d03662d185c516c5035e0bc8009148603640bc84590012122434a80d710fa0b540768e971df203ac2878fff06aa2d142818eff0c5a1fbc1ed83dd078603d2076c5cd0ca21e5c88881e705ce1f4c26e898881d70b540bc80091d2e3be436083550a921d7a06bc17908b2002446884e90b86035a06cc1790012290c000800902f21efc68d845911a213a4312887c81af21f488c862481a705e40048964818305e400480bf8aae07ec3df82b9054e375a03fc5d900fd02ee166825b018101fe1bf807e816723e451e40ab8ba602aa057c967209e255a055c5ad0cd217cc0af87c50c2e08a407640a1859a05ac07e8350806317d434f83410062418c199409f85b220c204ac6c90123061c20a8a4a811719442e9806c80ff194476a873705d61e6c3b8817480ef1b7c605406d8cde17cc036407185d2021459b406d8a0e0782035c50712c1017e08c81b2803b07a400e857b005d01760f4802f8ca202ca00ec5db00bd002600e80090aae00bc02acaeb007b0d245d1402f8012007401e802b00ba300402a8457012a00bc0b685db04321504035405580ba0074255811d036e133c3858139004e01540d18113013d01ae2c881bc80bb002400e803d0a0a1a0c22c84e5093600ac017816d0bb611cc1a182d5148a435c05d8a3680a324440a2403d9e163c040a38198803b00f400e80090aae01ac02e805103120572028c03d00d6034c78a800900561944028824305621a5403680950f9a1e740be849713862784599406d92aa125c4ab4051801200ac04a805080bb034c78a82cd001200ac050868b0fb61f643b78e970eee01b434e85db1382271c4e189d3010a141c220805d01ba1e4423f82fb034e0424264406d805600241ff80518e8a0142035c03d02f6007201ec02b001200f41c686830aaa1994017880f10f9017601586c10a0e0d5416582ee807b0074004803d0826002401e8457003a00ac3418557047607ec2aa8665096e24741cb83d91e7604bc0ab849908b221843538ec0807b203400e402f8aae0fca00ec0090056007401e8f15227a00bc0ef8c4901a60144158862504950146407827908e500f600e802b0079011e88587971d2e2e940c8403d8d06155407a807f0a0900763e8801d0012155c01e804103f600ba020c4f1036e03dc21d8406807b00740048059005e13c4259809101d6072c15682d5039a005414481df0682312401580a318020fe476a86c506f630ec1e7401d8fa200240158c49003a077c210800113ee0104239401d801200040174009808e00741a78f6d03d621ac01982cd0cba03a426c803d001213cc25e838b00d60172004c02b003a21ac1a78f6d03d600f426c80e900a2011c0ef8033059a197425e806b011607642ab8b970586090c004824a80d719f41f881fc801344443cf87750f2e1e8474b8557172e2e1c160881500122e7a028c047003a0d3c7b681eb10d600cc11c40498cfa07f2023c01d10d603f41a78f6d03d6077c06e802b04b200f60748033059a197423a83f707d5007600e803d0b2200f42e2801c807b011c01e80bf0aa9011e341801d0912155401584590932141c74c87f70bda0d5402480470a09012601586650d161f643bb867d0882226c17783ad021201b2023c4b7028500f602385550cca00740158683097a01242f484f3007a01441c685050d1611043ed879910fa01dc626878280a30e5c03883d9041a0532024c047097a155400e802b0d06155c07a807f0a0a13c42c68049005e06dc54f80f7080e04e41cf806b02a60c4c120801080931a9433e80f101220f541b3826b041a0c8418e8785054216fa023c02b0aaa1994341845909321a2c3ec87770fb61dbc00e804700a202bc2828195009223f4042405189ee12dc78e86a5087e0e9410680ab09021e12023c02b0aaa1994341845909321a2c3ed8799008e06c406b802e808318940ac401d8aae0074020834b095608fc02882c5076e2d3c0174051837a198c2a08557003a0104255823f00561a0c06c8f01037e141407a8b170f32014206cc34b005e17a40bf875c8083155400e8041017f1b242f1802b097a0edc30980be81ab105448040bf8d0603d403f850509e20de2020c555003a01040db84f506a6076425e80bf00f205dc1ab80d9078502fe00e84bd037a06dc015868301ea02fc03f8505153e0a3407f837b073e113415e8ea1221609041ab84890f2e035427f8e97113901062aa81d9003a00ac0d585e909e601041c68505088201da02ec2ff1f35010601e85e9097a0e5c075804100ba082c848817e835712f42aa802b0d0603d401780bf00fe077c28284f1012201c40e584890d2a01041bd81bd047a0bc42948ed4808308ac020837707b105365d6837708e103ae2788070803b00ac34180eb03563c0422c80470a0a17a403c849b0912435c1fd843f00f2053412384af003a26b41e4821e837f17a41a58273037e05fc19887b2835703ac0d582710389)) (q (ReplayFast.packedGroup 6 0x137c06e80e70fd21dd4230837b081d007601c80310afe0b1468d89d109122cdc5b685d700c200743188b27088203d42758b450a1a0ca413640618062011c25e89df0a7e0e6417f4039806200e42c88031008e018436485df067e01fc0494061807219f401880470afe122434a88d113a20ae4153806d00e203d403084bd02160c540ef8c7904b901b6018857f13a22db42eb82a70572122434a88d108ae069c03680718062040402340398062011c32c80790cfe12ac08e841b070209540238659006201e408e867f070200e4255857f09120ae41538b6d00e201d43858139004e06d408340798062011c2bf80810d9227445b685d700f20222040c031008e15fc0408091012714ec19f868d0c72147a048c9d116da175c044c2a70572122430d88d108ae040407a806109de12f429d831509fe31e45de81e08103011c018857f00f2177c19f807f9eca3bd203cc48905720a9c5b6810100eb27442eb81a70d2a234422b806d810203d403084ef18f21fa412e870f02c60bac52140478062001425f8b5a806300140bc8031005601340b680550aaa1994023828300ba01b407a85dd08420602023c03102f20014026805508b2010c03a850509ca011a03ac03102f21164002804d00aa155424c802b0cca1a2c3ee864f009e2e3407a84570af218ba023c16d0086175c22c8555093200ac332868b09122fcc1a1804680ab12bc038841b006d00c60bc800500622d6c257841b00aa103440e821080ab05e4018800516b600e431889d100e203d42ee80551a3611641538b6d086e308c3e686db0c3217145dd40718732277c2f286590cfe04742578381083615ca018c179000a116468d89d116b60154018840d050618c4593805d01ea17740368a430fd21dd42ef850f092a0b942dd866f140a2d8a036c6950911017632c89df0732262c5d783fd0b82191c32083cd10ca0e1202ac459144a139406f403182f22db468d845900aa18c4593803101ea290c2878495168a1a64280814880632c9c31889d116da175c22c805d148600145ad85e51a36143c5a284950a0200c202ecb2713a22db42eb84591486234468d850f01c2110424a8c2317a101560bc89d105720a9c0028b5b073a2e3425b804f11a203d418a806118f231ec1f0825c809f12dc1ce85e5137a247427b89df1ec205341474047868228d416a8305146d01060368b6c8073088c252841a8063110c3d6826d06f60222017c179000a2d6a004c5070a5641448014005800a155c01880091db60f0423a4009800a00c4004802f1e2a21ac07e84d9069e3db433e82cd0cba10043f38373097a0f440928260805f002401880050082155c5b5800f0cfa19741a48093009e3c4a004c0051e2a00c41668041005e21ac1a780090bc616342978a83052d00260bc8009000a0104017834f03be0b342ab878905a62da488887971d2e1e8402a402f8082001478a803102f219740048557001e011c17a80f901fa00bc01c808f0132027479583c500ba13cc1d5851f00e101762ab80750756017203ac6c9035e178403a40398aae00bc36480390c1210c421981af09e60eac038c4bd0d0214ea01cc557005e2d3c3648557075612f402e86b30c4600e415b405d897a1b2402e8f5b0a65017625e83ce808f155c0bc800500620b3417c8009085600be3c482a7057200ba018c0050cba011c435834f1eda07c40f5803107ee1364200847480ab1cac5b84031800a011c1a78f6d03be21ac0bc82cd0cba0024018867d1e2a13642a8896516d2145c0e88055046a08cc14b837302d21e140018caa80ab154414b8373046e4594199403180e20014023834f1eda077c4358179059a002478a80fd11e62da43128b6300622dc2023c0050aae0154002865d0aae017433e804116d6003c023405d80ba01c6004817912ca168c5b1405d80ba077c0bc8009000a3c5412787d111e618940bc800916d101760bc80051e2a002425d88f3049e25944e881e50c4a2da202cc11d00aa0d3c26c8f6d089e11ec23a402f8c0200ba023c04701fa013e7648478808f1b5400240419db60012017cbbb1c8500160048179148601c40bc8009000a0b145b680cb02f200240388005058a2db42e984890d2a00bc0208b27009e03d4275837f00fe011c17382e916c6159c2c8879f0a1e1dd42208160809f12f42f4807900ea0d5a020c2c516da06dc4068f0101fe03d42878141168a21f428684d4805f05e40048071058a02fa00ec059008100160388179001219442e188d1000a12f400e85e30c2a03d45a283010bb2013c3b88095164e03841bf87b0803b05e400e80090605007603884bd000a00240bc88d10b86122434a801d164e13b403f80f509e617a40178b6d0d920354164402f89da038434a81790012174c88c802e803b00140048179091201c400e8b6d0d92178c048401d80e213c425e800902f223442e186950ca2174c00e80f509de0174017857b1dad01760bc80092231007627884bd072e3c2c78e8f9b168a143c21f83db09c6067a002c00902f22344038855703f61efc4e880c1097a007430a831501ea01844b28233044e08d46658cc719121a3431c8004803b27442ed88d10b86122434a805d0bb6122434a84f1014a007427780f4818300240bc8b6d0196030202ecb2701c213b402e407182f201c40048a4280e3035c0bc800901b2) (ReplayFast.packedGroup 6 0x18402e805f0006074c00c81d50022031c490800d07960924355807b1de6023c33a821680c70174762821480c30174762914a80bb074c02e400383a6000c02ec10300b7016c01d400380be0174001405fa29e0a4433a8fa1016e3bcc15c86a70d562a02001c05f000608bc1148e3e8007000c6ea82331bc1017e654823319650176118822d046a38fc7938de080b73ca476d40598536010a02bc6510ba61f4a02ac11b0d59013e002806280570b3c015404d835a06a2024c5f30cda3a5c3c68cc1060e0aca00ec0fd003a094a023c5c9054500763258643003a0be2022c00500ad010e00281028083089c11a8c98807f00140094023888219a42728507092a302c03b81b90ff61ff4400876f0ef21e4c042847d0a5a008c04183af0189009e32c8026807b1b540e781fe8073026404682be806f05bc29a8b910e5100d604e876480570a7c149803a804f1794751401d8d563bca002c027000a0074015854b05c22bda015c00500b20072013c005003a11d476d4005804e00ac00e82cd000a297c502836b0da900ae00e8027000a1aec78a82cd0cba00e406e80f901d203f41f882a5007e10ac25e8f6d169e012405480e5025e0b22002c039000a009c33e801d059a197401a833d06da0dcc0e19101000600aa01ac1ef1db500ae33e854b059a19741068a05036a016c1b580d107a5001600e803901d2009c07c83f101fa037478a867d059a001426c802b007e00d48cb831d024e048c1dd81350b3900d600e8f15007203f406e802b007e009c002834f1eda083c001803500be163410440359e2a03f406e84bd007d001600e803901fa037478a8027059a001415c802b006a00fc25e803d232e049401b403d807a007201bc037032500ae47c8027803a3c5401c801d00820bd401381ef00560b341224041807200741ae80268063194c12e88d0805f267c2f88fc080570d3c0f98f6c804f00bc002803901ba009c0158030804f00140138b5a806b26440158034807f00142858b5b00562d7459784cb163d00e636a801c806323245ae8b2f00622c7a01bc0b916b500d64bf8897132626444bb803189da132a017c7d10039009e00e8679004e0d3c7b680bb09b21974166886b024e0dcc0928280804f028433c84c11de61aac7898f6d01f20d1a00ec005003a00bc2bf8031097a009c0db80350bce19f486a910f0a9602c41268200806b00bc2bf80050062009c00e8035036e13d437a80db0631009e01784bd003a00142bf80310072009c01b40398bce19f486a910f0a961bd41d080b104020454067813a806f00bc2bf803701ea00fc00e800500621224020803900690106017857f00aa007400280310bce0cd42f6804110fa15140534039805e15fc01b80f5000a00c41ce806709d600fc22083a1071e0d9c1bd848900aa0074021834b00721bd418c804f022a216c18d80dd06aa34442304039803a00bc2bf803f00aa00dc07a8489000a00c41ce8043069617cc2ea806709d60e841c783670c621a5433784bd0bce06ec05a803903da0c640278115063618041aa835b214a0afc2e1838d021900e60238256806f00bc2bf8005006200741cc8034806301345ad402f803a00bc01885c5004f1bd42f380270aea15b40fa8036804f0e841c78027063100c600e802f0bce00c401c854b02f2116401f856d06f601144ef806700c203d402080510c0e14043b68ef9132e21f201cc01d005e179c01886f5006a0dec0bc8459008a0e841c7831900ce018401c80e7022a2094020810f0282072201ac5e7006a15d2023c0bd04fd01161ce80ef0ad900c602285c5008a00bc018801d081a1bd42fc4045805e00c48238459003a179c01f8283081a10f40308067022a04ac7038255008a19f4058831f00ba1222022c02f0062411c141806100ce011c01f801d0bce10f408a812b1c0e0dec303876d1d2e116402a84890a0e201c43e403f8aaa2cda018c01d005e1bd400e802f0bce1964018867d0a9605e442089df221e435422c80430c6203d42e282010162018408a803f00820f1c34c91350bda06d442d81a7095a011401585c280cf141459340418c5e2d1201fc115007d00c600e802f0bce00c407985f8806305e4018804100c3116403e8725166d01060bc8031008101761aa81548083122430d804700aa010c43e85cb008200ac0334041808e18c422c8b370b860102018c02f003a179c018839d103e030a02ac1bd16c5010e0218b6c809f42542e3833680730d9c01c40378cb2191c2a68036808f076c4794039803604542be85c7063d00de33f8367064a006a013c11f004e109c10940318c8e27c415e402f800a013401740278cfe027a00ec005003a009c02a804c804f00c401382c5003a00e40188683091205b439385dd006d00e60138005003a01740264027803a15543328005009a00ac01884bd004e1c9c01c84f5171a06dc282838d09d6110443f868b01ba1f6409f81390eee208c08486e10f0e11fa01cc01d004e00c40b680430bae1a0c244803788ae15540158037071a0dd45f9403788ae00140268037097a193c2788be5073a3d84051862f2092075c83e4027806212f400e8043000a013401586830202013c4ef8357071a06f427f8c910911007601c80470062007400f8c231a36274416284ab023a106c0db8f0116da1c2c5a281390c622c9c2eb80270886))) (q (q (ReplayFast.packedGroup 6 0x291451a8a390972269c519400b801200341858221044e001400a800b0daa0cec0928d60802b0d3c004800d060e088411380070656013400e8e25024a44cc17c812d052a191472a8c4f0d222eea006c00d00960cec003800500720fbc006804b149e0cec00382b904be09a4004832b0042001400a802b14850056006804b001208d4026833b000e00d401c82b9149e008414d84bf002e28d428e8a39148a141c702400d8042003400a8043053612fc5228a351472141c28b8e04802b003464f800700120cac002801b003e01346a98a77033a0fbc1af86d51db637c4150812f026600047048da1002a0a6c25f8a951f2a381200acb6d16e20a9c00a8c5d05e5007e006801f193d006e0068c9f0036007e09286d48037003464f8009065600146a98349059e1b5476d81cf0e52204c07c80e90266000400d8da104a209bc70284770a4a2cdc25f8b2c801f12bc07183bf022e0fc2006c00d001e00241958233045e001c0108a4316da16b42d38b71009e2d8c34a806500a63ff44ef80fb164e274458a81e30061003e0038021003e3b6c11984bf0536001c0048005098223e43488ebf0c8a1aac17c8125025e00040078039006a002c28e802f1125003e00380091a9a36741848de9034a3e546f7400d8012293c19d800d003a0c24646800f000e008415c8039002e007e52085a70165005e134800503d607c414d89130765003e006833b149e001c004832b00420ae427d8a42801b0cec0038005008d001e00b865d001a0024195800517ae001c25e86c906920b3c36a8edb00d200dc35c80f9003e0b2404b805516d204bc154800f1da200ec01582a10261001e00b8bd700120cac5a887d1164e2dc4336800d16b6001436a8edb00d2037407c80e9008a2d8c1f880e3000e11042838495232a413a022c2cf06922dc42d18b690b9a0122005c5c90015005e5eb8042801b00241958021001a2f5c521400d9db607bc006833d0da9003600b81f68013002401f800c80470e644fd86410d21002600284c10012004c25f829b22520002004c021000a011451688f9098228a43fa8a2f145602ac2f98a2702a20a6c25f80511442288c51c8495001210dc01140138972004c07e86430c8a071a010c02100ae14841938005158600142db88f909822aec14d87f504ce2afc05585a715723a0c0a8912880af0b7c25f801880ab09948974049872a1e8c3d382030ffe2e1a020c4a111ed00f607e8042805f04142d381dc805b021c17386950092015a013c5ef0b96151434b85830f461e9410187950f8a062a003c005000d009600288e880430014208401f8d9206ba00ec041196208946fd401992b600142148ab6802712e400e400d800a2b02000c00100763b6c0b48001000600347108ded060e24f4000800d1c42000c6f6828b060e1b5406e82cf05be064c00c812f024a369c6ae8ac303060d643a187d103c61bfc3a08ab10b0e0444265832e801b003411086d50002451c06682cf000624f40b9819b03c6052a006c6d51db600cc00091470076073416782df000637dc142801f0026003200fc0030d060084092801f0326259a010c001000637dc0b98d4f031a0d643a18741065d007e066801b0006195c092819b1d96064c872806f005e1804701400d92ca2b040c9812502e5000600185c900023b6c005800d026e006611982271bd900562f985f116bd00364b38001059e1b540068125024606848a2834903c60152006c00d0fea0bda006c2f70b92000476d8a77001623e474e802f0006380c6bf8f971c81002e1a48a830055000602187f500020d34005829b03420c3c83388128017010c47c8a770086002c3fa8e9d11d2000c0064001801623a40218a770006000409288f91d3a003600a801f001a17cc01083271575005647480030032257c2f98e031afe0c2c49e40018002002c47480430006009c01280190272180c14c829311f200542f9895e804b010c005802700060094006402794ee3b1474e4025803e23a402185f300420c9c7628aba804323a400f85f300863b1451e401f9cb2290200ace031b8a387c7208015015a070479d82470555006672c8938802b380c6e28d3919de387c720815b0042063a006c00d00230a4c8994001808617240cb80011f51003670182211c810006000834b001629dc4fc819706be0a4c094812f008600342f3827b0d22059c32088250401003653b800b13f200040cb835f052600340218027069604bc01e816704f61a9c75f40018b92065c021869300023ea2006c025005209d4124892113420c9c4d7400b8086000c02e82990526064c0068015002200640058121205a007c35386ab093a0004039827a80330054006805d05260a6404c804300320d2c01381ff0bce00b466c849d09e63f9a016c05d052600641a58299001a010c04c8015004e07fc2f3827b0006064c008813b17e2204c14d830e804f0d2c13a82630e623bcc5f886451025006602e82990526000c0c9800d002a17240fc89210492151c03d40118086004400c81f9029e248200cc34b003207fc13a8731171500662f3827b02e22e2c24e86c7004d005602e809900860a6c6cf4011806600b413a8010801b005402e804300b206140908ebf0032003404c86ab0d8e108c0b2849c80bb0d7c30181970279000e02e80031d8a2f52001c00300c5004612489208007) (ReplayFast.packedGroup 4 0xd5401d81cd228e03340058319079a29d475f400b802e0d5476d803b0fea077c0e9914711ee1a44833865f003a01340038349059e258c4a6895d0016254200ec01706aa451c47b90671d8a00ec3fa81d3005200740b9800712c625742cf801716622d2c24a801312f100a625f8016804f054400b40219d8a005a00dc37b0035007e0208016803b00744a58af90b5a2bc200ec01d0b4e168c57a401d92c6167c4a44003800a000a00dc49509ca01da00bc007007e259200ac00712ad0046003895a801f003c25a885921c1003e01e891c801717c4888879b00150036003895880171ed43fe9185173d00264aa8007800a002c0e9805b0086001c25c8ebf001600140e986ab11f22f546848214800f00240108a450cda001c60d8a410656290c0058205000a23e42608215147a169c0558a3b004628c437a8a3f097e1084013400b800e0024006822704420c1c005800f05723892007c007001a089c10d8009060e002c008830b0442005419d8d61024a003c36a85c0801f0034113822100120c2c00a8d61000e086c183800b00220cec014820706560014534829b001e2d8a00ac00700160ae2008c92516fa376c14982ba8017002400683070436089c003800b124a2df40088dda80170024006830b060e081c010800b008628f414d84bf1d8a)) (q (ReplayFast.packedGroup 3 0x260008025002a007401385e70016004c00486410032006c2b6402b800e257a014c92b000e24f4016895e8047001c4ae40178046005a012c8f7002d007e3fa801680271a4c00b40118982005a005c691002d000e00b84c1002e23e4008800b000e0014000895f127a00944b180030be637fc73f830b060e35dc72681a10ff1004600b84bf002e0a6c015801711f2002c000801f02a20054003895f12ba00944b1806b0031002e5eb80168003001400b829b0002005c36a80dd0052001c00584b5002202bc0044001802e00a400080130057001c0048015092a256a00ec00712cd002e00280170982005c76d86d50066) (q (ReplayFast.packedGroup 1 0x10dc004800f002e014404580228013001c4a94005800a007c00080210056001c00e89630be6002401180130032002c26e800c801700ac2cf80070051) (ReplayFast.packedGroup 0 0x880210026007c0018005004a00740008007002a00ac00c809b12c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30455 : (runProg 6 (evenMask 217) (s30455,get4 s30455 0) p30455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h76 h84 h93 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s30455 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z915,(R Z5290 u109 109),Z915,Z915⟩,⟨Z1955,Z5802,Z1955,Z1955⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7628 u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4711 u117 117),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1129,(R Z5395 u109 109),Z1129,Z1129⟩,⟨Z2213,Z6159,Z2213,Z2213⟩,⟨(R Z3069 u127 127),(R (R Z7848 u104 104) u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z484,(R (R Z5035 u109 109) u127 127),Z484,Z484⟩,⟨Z1341,(R Z5507 u127 127),Z1341,Z1341⟩,⟨Z2402,(R Z7080 u116 116),Z2402,Z2402⟩,Z3427⟩,⟨⟨(R u7 Z710 7),(R Z5162 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1730,Z5723,Z1730,Z1730⟩,⟨Z2634,(R Z7290 u116 116),Z2634,Z2634⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4243,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z975 28),Z5317,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1992 7),(R Z5821 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2927 u104 104) u116 116),Z7701,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨Z334,(R (R Z4939 u32 32) u96 96),Z334,Z334⟩,⟨(R u71 Z1175 71),(R Z5411 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2270 100),Z6817,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u62 Z3193 62)⟩,⟨⟨Z545,(R (R (R Z5060 u32 32) u84 84) u96 96),Z545,Z545⟩,⟨(R Z1391 u92 92),(R (R Z5612 u32 32) u96 96),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2454,Z7149,Z2454,Z2454⟩,Z3519⟩,⟨⟨(R u71 Z748 71),(R (R Z5195 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1754 100),(R Z5746 u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2668,(R Z7421 u116 116),Z2668,Z2668⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4442 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u93 Z1054 93),(R (R Z5349 u32 32) u96 96),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u57 Z2086 57),(R Z5839 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),Z7729,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z387,(R (R Z4981 u32 32) u96 96),Z387,Z387⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5441 u32 32) u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6926,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,(R Z3234 u64 64)⟩,⟨⟨Z599,(R Z5092 u84 84),Z599,Z599⟩,⟨Z1500,(R (R (R (R Z5628 u32 32) u96 96) u109 109) u117 117),Z1500,Z1500⟩,⟨(R u57 Z2509 57),(R Z7183 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3583⟩,⟨⟨(R u1 Z823 1),(R (R Z5237 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1805,(R (R Z5764 u109 109) u117 117),Z1805,Z1805⟩,⟨Z2741,(R Z7482 u104 104),Z2741,Z2741⟩,Z3826⟩⟩,⟨⟨⟨Z267,(R Z4575 u117 117),Z267,Z267⟩,⟨Z1105,Z5377,Z1105,Z1105⟩,⟨Z2161,(R (R Z5859 u117 117) u127 127),Z2161,Z2161⟩,⟨(R u57 Z3019 57),(R Z7823 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z459,Z5009,Z459,Z459⟩,⟨(R u28 Z1289 28),Z5476,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u62 Z2356 62),(R Z7020 u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3353⟩,⟨⟨Z677,(R (R (R (R Z5123 u32 32) u84 84) u96 96) u117 117),Z677,Z677⟩,⟨Z1659,(R (R Z5644 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2581,(R Z7246 u116 116),Z2581,Z2581⟩,Z3675⟩,⟨⟨Z869,Z5265,Z869,Z869⟩,⟨Z1893,(R Z5782 u127 127),Z1893,Z1893⟩,⟨(R u126 Z2812 126),(R Z7562 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4138 u32 32) u84 84) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,Z5296,Z941,Z941⟩,⟨(R Z1971 u104 104),Z5808,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7632 u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4905 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R Z5399 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2237,Z6717,Z2237,Z2237⟩,(R u28 Z3091 28)⟩,⟨⟨Z493,Z5039,Z493,Z493⟩,⟨(R u28 Z1347 28),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2409,Z7089,Z2409,Z2409⟩,Z3445⟩,⟨⟨(R u7 Z719 7),(R (R Z5170 u84 84) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1735 u36 36),(R Z5730 u109 109),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2652,Z7314,Z2652,Z2652⟩,Z3755⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4263 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z981 28),Z5322,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2016 71),(R Z5826 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2938 57),Z7714,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4945,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1198,Z5415,Z1198,Z1198⟩,⟨Z2274,Z6835,Z2274,Z2274⟩,(R u126 Z3202 126)⟩,⟨⟨(R u76 Z577 76),(R Z5071 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 Z1398 28),(R (R (R Z5616 u32 32) u96 96) u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2472,Z7157,Z2472,Z2472⟩,Z3530⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5204 u117 117),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1758,Z5750,Z1758,Z1758⟩,⟨Z2675,(R Z7442 u116 116),Z2675,Z2675⟩,Z3793⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4450 u32 32) u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R Z5365 u109 109),Z1077,Z1077⟩,⟨(R u121 Z2112 121),Z5845,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2962 121),Z7783,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4985 u32 32) u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1245 57),Z5457,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2304,Z6947,Z2304,Z2304⟩,(R u126 Z3304 126)⟩,⟨⟨(R u93 Z631 93),(R Z5096 u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5632 u32 32) u96 96),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u57 Z2525 57),Z7198,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3613⟩,⟨⟨Z833,(R (R Z5241 u32 32) u96 96),Z833,Z833⟩,⟨(R u100 Z1848 100),Z5768,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2772,Z7490,Z2772,Z2772⟩,Z3830⟩⟩,⟨⟨⟨Z284,Z4594,Z284,Z284⟩,⟨Z1113,(R Z5381 u127 127),Z1113,Z1113⟩,⟨Z2183,(R Z5863 u117 117),Z2183,Z2183⟩,⟨(R u57 Z3029 57),Z7829,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z469 76),Z5014,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 Z1300 28),(R Z5482 u109 109),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u62 Z2364 62),(R (R Z7029 u104 104) u116 116),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3375⟩,⟨⟨Z681,(R Z5138 u84 84),Z681,Z681⟩,⟨(R u65 Z1692 65),(R (R (R Z5648 u32 32) u96 96) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,Z7262,Z2596,Z2596⟩,Z3691⟩,⟨⟨Z882,Z5270,Z882,Z882⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z5786,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨(R u126 Z2818 126),Z7579,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4211,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R Z5302 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1975,(R Z5812 u117 117),Z1975,Z1975⟩,⟨Z2888,(R Z7671 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z322 71),(R Z4911 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),Z5403,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2241,Z6800,Z2241,Z2241⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨(R Z518 u12 12),Z5044,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1381,(R (R (R Z5604 u32 32) u96 96) u117 117),Z1381,Z1381⟩,⟨Z2423,Z7112,Z2423,Z2423⟩,Z3458⟩,⟨⟨(R u7 Z725 7),(R Z5181 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,(R Z5734 u117 117),Z1743,Z1743⟩,⟨Z2659,Z7349,Z2659,Z2659⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4365 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z987 28),(R (R Z5341 u32 32) u96 96),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2022 71),(R Z5830 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2942 57),Z7719,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4951 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1207 u32 32),(R (R Z5433 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u100 Z2279 100),(R Z6854 u116 116),(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u76 Z585 76),(R Z5081 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u93 Z1484 93),(R (R Z5620 u32 32) u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2480 u64 64),(R Z7164 u104 104),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3546⟩,⟨⟨Z788,Z5211,Z788,Z788⟩,⟨(R Z1787 u36 36),Z5755,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2684,(R Z7463 u104 104),Z2684,Z2684⟩,Z3801⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R (R Z4455 u32 32) u96 96) u117 117),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1082,(R Z5369 u117 117),Z1082,Z1082⟩,⟨(R u121 Z2125 121),(R (R Z5849 u117 117) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7792 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4989 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),(R Z5463 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2316,Z6965,Z2316,Z2316⟩,Z3321⟩,⟨⟨Z654,(R (R Z5101 u84 84) u127 127),Z654,Z654⟩,⟨(R u126 Z1545 126),(R (R Z5636 u32 32) u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2547 121),Z7224,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3635⟩,⟨⟨(R u65 Z847 65),(R (R Z5245 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5772,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u62 Z2781 62),Z7508,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3837⟩⟩,⟨⟨⟨Z289,(R Z4639 u109 109),Z289,Z289⟩,⟨Z1119,(R Z5386 u117 117),Z1119,Z1119⟩,⟨Z2188,(R Z5869 u117 117),Z2188,Z2188⟩,⟨(R u57 Z3033 57),(R Z7833 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z476,Z5018,Z476,Z476⟩,⟨Z1319,Z5494,Z1319,Z1319⟩,⟨(R u126 Z2386 126),(R Z7036 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3382⟩,⟨⟨Z689,(R Z5146 u84 84),Z689,Z689⟩,⟨(R u65 Z1700 65),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2610 u116 116),(R Z7278 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3710⟩,⟨⟨Z907,Z5275,Z907,Z907⟩,⟨Z1925,(R Z5791 u109 109),Z1925,Z1925⟩,⟨Z2827,(R Z7586 u116 116),Z2827,Z2827⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4226,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z971,(R (R Z5309 u117 117) u127 127),Z971,Z971⟩,⟨(R u7 Z1984 7),(R Z5816 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2902 u64 64),(R Z7676 u116 116),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4921,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),(R Z5407 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2248,Z6809,Z2248,Z2248⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u76 Z525 76),(R (R Z5053 u117 117) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1387,(R (R Z5608 u32 32) u96 96),Z1387,Z1387⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z7126 u116 116),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3472⟩,⟨⟨(R u71 Z740 71),(R (R Z5187 u84 84) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1750 100),Z5741,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2663 u116 116),(R Z7393 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3776⟩⟩,⟨⟨⟨Z87,(R (R Z4434 u32 32) u96 96),Z87,Z87⟩,⟨Z1027,(R (R Z5345 u32 32) u96 96),Z1027,Z1027⟩,⟨(R Z2052 u36 36),(R (R (R Z5834 u109 109) u117 117) u127 127),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z2946 57),(R Z7724 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4958 u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5437 u32 32) u96 96),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u76 Z2284 76),Z6893,(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5085 u84 84),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R (R u93 Z1496 93) u125 125),(R (R (R Z5624 u32 32) u96 96) u127 127),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R Z2504 u104 104),Z7169,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3563⟩,⟨⟨Z799,Z5219,Z799,Z799⟩,⟨(R u100 Z1793 100),Z5759,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2722,(R Z7472 u116 116),Z2722,Z2722⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4521 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1100,Z5373,Z1100,Z1100⟩,⟨Z2147,Z5854,Z2147,Z2147⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7812,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z5005,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),Z5470,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2321,Z6979,Z2321,Z2321⟩,Z3333⟩,⟨⟨Z660,(R (R (R (R Z5119 u32 32) u84 84) u96 96) u109 109),Z660,Z660⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R Z5640 u32 32) u96 96),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2563,Z7239,Z2563,Z2563⟩,Z3649⟩,⟨⟨(R u65 Z854 65),(R Z5260 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z5777,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u62 Z2789 62),Z7533,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3858⟩⟩,⟨⟨⟨Z293,(R Z4659 u117 117),Z293,Z293⟩,⟨Z1125,(R Z5391 u109 109),Z1125,Z1125⟩,⟨Z2198,Z6057,Z2198,Z2198⟩,⟨(R u121 Z3048 121),Z7839,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z480 76),(R Z5030 u109 109),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1337 u92 92),Z5500,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u126 Z2393 126),(R Z7066 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3390⟩,⟨⟨Z703,(R Z5152 u84 84),Z703,Z703⟩,⟨Z1706,(R Z5713 u117 117),Z1706,Z1706⟩,⟨Z2619,(R (R Z7285 u104 104) u116 116),Z2619,Z2619⟩,Z3719⟩,⟨⟨(R Z911 u84 84),(R Z5281 u117 117),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1936,Z5797,Z1936,Z1936⟩,⟨Z2840,Z7602,Z2840,Z2840⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4055,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z916 u84 84),Z5292,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1956,Z5804,Z1956,Z1956⟩,⟨(R (R Z2873 u117 117) u127 127),Z7629,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4715 u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1132 7),(R (R Z5396 u109 109) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2222,Z6386,Z2222,Z2222⟩,⟨Z3071,(R Z7849 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z485,Z5036,Z485,Z485⟩,⟨(R u28 Z1342 28),(R Z5508 u127 127),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2404,Z7081,Z2404,Z2404⟩,Z3430⟩,⟨⟨(R u7 Z713 7),(R Z5163 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1731,(R Z5724 u127 127),Z1731,Z1731⟩,⟨Z2635,(R Z7292 u116 116),Z2635,Z2635⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4247,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z976,Z5318,Z976,Z976⟩,⟨(R u7 Z1993 7),(R (R Z5822 u109 109) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2928 u104 104),Z7702,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u7 Z335 7),Z4941,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,(R Z5412 u117 117),Z1182,Z1182⟩,⟨Z2271,Z6818,Z2271,Z2271⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u76 Z573 76),(R Z5062 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1392 u92 92),(R (R (R Z5613 u32 32) u96 96) u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2459,Z7151,Z2459,Z2459⟩,Z3522⟩,⟨⟨(R u71 Z749 71),Z5197,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1755,(R Z5747 u117 117),Z1755,Z1755⟩,⟨Z2670,Z7428,Z2670,Z2670⟩,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4443 u32 32) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1060 93),(R (R Z5350 u32 32) u96 96),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u57 Z2089 57),Z5840,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),(R Z7732 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4982 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,(R (R (R Z5442 u32 32) u96 96) u127 127),Z1235,Z1235⟩,⟨Z2296,Z6934,Z2296,Z2296⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z620 u29 29),(R Z5093 u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u62 Z1518 62),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u57 Z2512 57),(R Z7186 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3609⟩,⟨⟨(R u1 Z825 1),(R (R Z5238 u32 32) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1808,(R Z5765 u109 109),Z1808,Z1808⟩,⟨Z2743,(R Z7484 u116 116),Z2743,Z2743⟩,Z3827⟩⟩,⟨⟨⟨Z268,Z4579,Z268,Z268⟩,⟨Z1108,(R Z5378 u117 117),Z1108,Z1108⟩,⟨Z2162,Z5860,Z2162,Z2162⟩,⟨(R u57 Z3020 57),(R (R Z7825 u104 104) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z460,Z5010,Z460,Z460⟩,⟨(R u28 Z1290 28),Z5478,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u62 Z2358 62),(R Z7025 u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3355⟩,⟨⟨Z678,(R (R (R Z5124 u32 32) u84 84) u96 96),Z678,Z678⟩,⟨(R u1 Z1663 1),(R (R Z5645 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,Z7247,Z2582,Z2582⟩,Z3677⟩,⟨⟨Z875,Z5266,Z875,Z875⟩,⟨Z1898,(R Z5783 u117 117),Z1898,Z1898⟩,⟨(R u126 Z2813 126),Z7563,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4167 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,(R Z5299 u117 117),Z954,Z954⟩,⟨(R Z1972 u104 104),Z5809,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2878,Z7639,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z319 71),(R Z4906 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),Z5400,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2238,Z6718,Z2238,Z2238⟩,(R Z3092 u64 64)⟩,⟨⟨(R Z514 u12 12),Z5040,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 Z1349 28),(R (R Z5601 u32 32) u96 96),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2411,(R Z7090 u104 104),Z2411,Z2411⟩,Z3447⟩,⟨⟨(R u7 Z720 7),(R Z5178 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1739 100),(R (R Z5731 u109 109) u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2655,Z7326,Z2655,Z2655⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4286,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z982,Z5324,Z982,Z982⟩,⟨(R u71 Z2018 71),(R (R Z5827 u109 109) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2939 57),(R Z7716 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4946,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1203 u32 32),(R Z5416 u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u76 Z2275 76),Z6836,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u76 Z579 76),(R (R (R Z5075 u32 32) u84 84) u96 96),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 Z1403 28),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2475 u64 64),Z7160,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3531⟩,⟨⟨(R Z780 u12 12),Z5205,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1763,(R Z5751 u127 127),Z1763,Z1763⟩,⟨Z2677,Z7443,Z2677,Z2677⟩,Z3795⟩⟩,⟨⟨⟨Z141,(R (R Z4451 u32 32) u96 96),Z141,Z141⟩,⟨Z1078,Z5366,Z1078,Z1078⟩,⟨(R u121 Z2117 121),(R Z5846 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2963 121),(R Z7785 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4986 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1256 u29 29),(R Z5460 u117 117),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨Z2306,Z6948,Z2306,Z2306⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z5097 u84 84),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5633 u32 32) u96 96),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u121 Z2535 121),(R Z7200 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3620⟩,⟨⟨(R u65 Z840 65),(R (R Z5242 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1853 100),Z5769,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u62 Z2774 62),Z7495,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3831⟩⟩,⟨⟨⟨Z285,(R Z4606 u117 117),Z285,Z285⟩,⟨Z1114,(R Z5382 u109 109),Z1114,Z1114⟩,⟨Z2185,(R Z5864 u117 117),Z2185,Z2185⟩,⟨(R u57 Z3030 57),(R Z7830 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z470 76),Z5015,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1302 28),(R Z5483 u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u62 Z2365 62),(R Z7030 u104 104),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3376⟩,⟨⟨Z682,(R Z5141 u84 84),Z682,Z682⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2605,(R Z7263 u116 116),Z2605,Z2605⟩,Z3696⟩,⟨⟨Z895,Z5272,Z895,Z895⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z5787 u127 127),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R Z2821 u117 117),Z7582,(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4214,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),Z5305,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1976 u104 104),(R (R Z5813 u117 117) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2897,(R Z7673 u104 104),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4913 u84 84) u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),(R Z5404 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2242,(R Z6804 u116 116),Z2242,Z2242⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨Z519,(R Z5046 u127 127),Z519,Z519⟩,⟨Z1384,(R (R Z5605 u32 32) u96 96),Z1384,Z1384⟩,⟨Z2432,(R Z7116 u116 116),Z2432,Z2432⟩,Z3469⟩,⟨⟨(R u71 Z733 71),(R (R Z5182 u84 84) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1744,Z5736,Z1744,Z1744⟩,⟨(R Z2660 u116 116),(R Z7381 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4427 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z988 28),(R (R Z5342 u32 32) u96 96),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u71 Z2023 71),(R (R Z5831 u109 109) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2943 57),(R Z7721 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4953 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1212,(R (R Z5434 u32 32) u96 96),Z1212,Z1212⟩,⟨(R u76 Z2281 76),(R Z6879 u116 116),(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u76 Z587 76),(R Z5082 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u93 Z1487 93),(R (R (R Z5621 u32 32) u96 96) u117 117),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2501 u104 104),(R (R Z7165 u104 104) u116 116),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3547⟩,⟨⟨(R u76 Z791 76),Z5212,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1788 u36 36),Z5756,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2689 u36 36),Z7464,(R Z2689 u36 36),(R Z2689 u36 36)⟩,Z3803⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R (R Z4459 u32 32) u96 96),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1087,Z5370,Z1087,Z1087⟩,⟨(R Z2131 u109 109),Z5850,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7793,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4990 u32 32) u96 96) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),Z5466,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2318,Z6976,Z2318,Z2318⟩,Z3323⟩,⟨⟨Z655,(R (R (R Z5116 u32 32) u84 84) u96 96),Z655,Z655⟩,⟨(R u126 Z1546 126),(R (R (R Z5637 u32 32) u96 96) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2548 121),(R Z7225 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3644⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5246 u32 32) u96 96) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z5773 u127 127),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u62 Z2783 62),Z7516,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3839⟩⟩,⟨⟨⟨Z290,(R Z4642 u109 109),Z290,Z290⟩,⟨Z1121,Z5388,Z1121,Z1121⟩,⟨Z2190,(R (R Z5870 u117 117) u127 127),Z2190,Z2190⟩,⟨(R u57 Z3034 57),(R (R Z7835 u104 104) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z477 76),Z5019,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1322,(R Z5495 u117 117),Z1322,Z1322⟩,⟨(R u126 Z2388 126),(R Z7048 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3385⟩,⟨⟨Z692,(R Z5148 u84 84),Z692,Z692⟩,⟨(R u65 Z1701 65),(R Z5709 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2611,Z7279,Z2611,Z2611⟩,Z3712⟩,⟨⟨Z908,(R Z5276 u127 127),Z908,Z908⟩,⟨Z1926,(R Z5793 u109 109),Z1926,Z1926⟩,⟨Z2830,Z7587,Z2830,Z2830⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4227,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u28 Z972 28),Z5310,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1986 7),(R Z5818 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2908,(R Z7678 u104 104),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4924 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),(R Z5408 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2254,Z6812,Z2254,Z2254⟩,(R u62 Z3190 62)⟩,⟨⟨(R u76 Z526 76),(R Z5055 u127 127),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1388 u92 92),(R (R (R Z5609 u32 32) u96 96) u109 109),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2451 u109 109) u127 127),Z7137,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3475⟩,⟨⟨(R u71 Z742 71),(R (R Z5188 u84 84) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1751 100),(R Z5743 u117 117),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2664 u116 116),Z7405,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4437 u32 32) u96 96) u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1030,(R (R Z5346 u32 32) u96 96),Z1030,Z1030⟩,⟨(R Z2053 u36 36),(R (R Z5836 u109 109) u127 127),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z2947 57),(R (R Z7725 u104 104) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4959,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1231 u84 84),(R (R Z5438 u32 32) u96 96),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u100 Z2285 100),Z6900,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3231⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5086 u84 84),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R (R Z5625 u32 32) u96 96) u109 109),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R Z2505 u104 104),Z7171,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3566⟩,⟨⟨(R u76 Z802 76),Z5220,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u100 Z1794 100),(R Z5760 u127 127),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2731,Z7475,Z2731,Z2731⟩,Z3809⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4539 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1101,(R Z5374 u109 109),Z1101,Z1101⟩,⟨Z2151,Z5855,Z2151,Z2151⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7819,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z436,Z5006,Z436,Z436⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5471,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2348,Z6986,Z2348,Z2348⟩,Z3335⟩,⟨⟨Z663,(R (R (R Z5120 u32 32) u84 84) u96 96),Z663,Z663⟩,⟨(R u93 Z1590 93),(R (R Z5641 u32 32) u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2572,(R Z7243 u104 104),Z2572,Z2572⟩,Z3651⟩,⟨⟨(R u65 Z856 65),Z5261,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R Z5778 u127 127),Z1871,Z1871⟩,⟨(R u62 Z2790 62),(R Z7537 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3859⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4666,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1126,(R Z5392 u109 109),Z1126,Z1126⟩,⟨Z2207,Z6059,Z2207,Z2207⟩,⟨(R u121 Z3058 121),(R Z7843 u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5032 u109 109) u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1338 u92 92),(R Z5502 u127 127),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u126 Z2394 126),Z7067,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3413⟩,⟨⟨Z704,(R (R Z5153 u84 84) u117 117),Z704,Z704⟩,⟨Z1712,Z5714,Z1712,Z1712⟩,⟨Z2620,(R Z7286 u104 104),Z2620,Z2620⟩,Z3722⟩,⟨⟨(R Z912 u84 84),Z5283,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1945,(R Z5798 u117 117),Z1945,Z1945⟩,⟨Z2848,(R Z7603 u116 116),Z2848,Z2848⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4107 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,(R Z5294 u117 117),Z917,Z917⟩,⟨Z1957,(R Z5806 u127 127),Z1957,Z1957⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7630 u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4718 u117 117) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1137 7),Z5397,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2226,Z6661,Z2226,Z2226⟩,⟨(R u28 Z3080 28),(R Z7851 u116 116),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z486,Z5037,Z486,Z486⟩,⟨(R u28 Z1344 28),(R (R Z5598 u32 32) u96 96),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2405,Z7087,Z2405,Z2405⟩,Z3441⟩,⟨⟨(R u7 Z714 7),(R (R Z5164 u84 84) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1732,(R Z5725 u109 109),Z1732,Z1732⟩,⟨Z2637,Z7298,Z2637,Z2637⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4261 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z978 28),Z5320,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1995 7),(R (R Z5824 u109 109) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7703 u116 116),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4942,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1189,(R Z5413 u117 117),Z1189,Z1189⟩,⟨(R u76 Z2272 76),Z6823,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u76 Z574 76),(R (R Z5069 u84 84) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1393,(R (R Z5614 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2461,(R Z7153 u104 104),Z2461,Z2461⟩,Z3524⟩,⟨⟨(R u71 Z751 71),Z5198,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1756,(R Z5748 u117 117),Z1756,Z1756⟩,⟨Z2671,(R Z7439 u104 104),Z2671,Z2671⟩,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4446 u32 32) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R (R Z5351 u32 32) u96 96) u127 127),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u57 Z2095 57),Z5841,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2957 121),Z7778,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4983 u32 32) u96 96) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),Z5454,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2297,(R Z6944 u116 116),Z2297,Z2297⟩,(R u126 Z3301 126)⟩,⟨⟨(R Z625 u29 29),(R (R Z5094 u84 84) u109 109),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u62 Z1519 62),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u57 Z2518 57),Z7193,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3610⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1817,(R Z5766 u109 109),Z1817,Z1817⟩,⟨Z2744,Z7485,Z2744,Z2744⟩,Z3828⟩⟩,⟨⟨⟨Z269,Z4582,Z269,Z269⟩,⟨Z1109,Z5379,Z1109,Z1109⟩,⟨Z2171,(R Z5861 u127 127),Z2171,Z2171⟩,⟨(R u57 Z3021 57),(R Z7826 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z461 u12 12),(R Z5011 u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1291 28),(R Z5480 u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u62 Z2360 62),Z7026,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3359⟩,⟨⟨Z679,(R (R (R Z5125 u32 32) u84 84) u96 96),Z679,Z679⟩,⟨(R u1 Z1666 1),(R (R (R Z5646 u32 32) u96 96) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2585,(R Z7260 u104 104),Z2585,Z2585⟩,Z3689⟩,⟨⟨Z877,(R Z5267 u127 127),Z877,Z877⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z5784 u117 117),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R u126 Z2815 126),Z7565,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4202 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,Z5300,Z958,Z958⟩,⟨(R Z1973 u104 104),(R Z5810 u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2884,Z7656,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4908 u32 32) u84 84) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),Z5401,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2239,Z6751,Z2239,Z2239⟩,(R Z3118 u116 116)⟩,⟨⟨(R Z515 u12 12),(R Z5041 u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1378,(R (R Z5602 u32 32) u96 96),Z1378,Z1378⟩,⟨Z2413,Z7092,Z2413,Z2413⟩,Z3451⟩,⟨⟨(R u7 Z722 7),(R (R Z5179 u84 84) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1740 100),Z5732,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2657,Z7337,Z2657,Z2657⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4299 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z984 28),Z5325,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2019 71),(R (R Z5828 u109 109) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2940 57),Z7717,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4948 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1205,(R Z5417 u127 127),Z1205,Z1205⟩,⟨(R u100 Z2276 100),(R Z6837 u116 116),(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u76 Z581 76),(R Z5077 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1409 28),(R (R Z5618 u32 32) u96 96),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2477 u64 64),(R Z7161 u116 116),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3533⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z5206,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1765,(R Z5752 u127 127),Z1765,Z1765⟩,⟨Z2679,Z7457,Z2679,Z2679⟩,Z3799⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4453 u32 32) u96 96) u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1079,Z5367,Z1079,Z1079⟩,⟨(R u121 Z2119 121),(R Z5847 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7787 u104 104),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4987 u32 32) u96 96) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),Z5461,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2310,Z6953,Z2310,Z2310⟩,Z3317⟩,⟨⟨Z652,(R (R Z5098 u84 84) u117 117),Z652,Z652⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R (R Z5634 u32 32) u96 96) u117 117),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u121 Z2541 121),Z7216,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3632⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5243 u32 32) u96 96) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1859 100),(R Z5770 u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u62 Z2777 62),(R Z7499 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3833⟩⟩,⟨⟨⟨Z287,(R Z4607 u117 117),Z287,Z287⟩,⟨Z1115,Z5383,Z1115,Z1115⟩,⟨Z2186,Z5866,Z2186,Z2186⟩,⟨(R u57 Z3031 57),Z7831,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z472,Z5016,Z472,Z472⟩,⟨Z1305,Z5488,Z1305,Z1305⟩,⟨(R u62 Z2367 62),(R Z7032 u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3378⟩,⟨⟨Z683,(R (R Z5144 u84 84) u117 117),Z683,Z683⟩,⟨(R u65 Z1695 65),(R (R Z5650 u32 32) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2607 u116 116),Z7274,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3707⟩,⟨⟨Z897,(R Z5273 u117 117),Z897,Z897⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),(R Z5788 u127 127),(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨Z2825,Z7584,Z2825,Z2825⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4215,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z967 u84 84),(R Z5307 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1977,Z5814,Z1977,Z1977⟩,⟨(R Z2899 u64 64),Z7674,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4914 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),Z5405,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2243,Z6806,Z2243,Z2243⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u76 Z522 76),(R Z5051 u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1385,(R (R Z5606 u32 32) u96 96),Z1385,Z1385⟩,⟨Z2434,(R Z7123 u104 104),Z2434,Z2434⟩,Z3470⟩,⟨⟨(R u71 Z736 71),(R Z5184 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1746,(R Z5739 u117 117),Z1746,Z1746⟩,⟨(R Z2661 u116 116),(R Z7388 u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4430 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z990 28),(R (R Z5343 u32 32) u96 96),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z2024 u104 104),(R (R Z5832 u109 109) u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z2944 57),Z7722,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4955,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1224,(R (R (R Z5435 u32 32) u96 96) u109 109),Z1224,Z1224⟩,⟨(R u100 Z2282 100),(R Z6883 u116 116),(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u126 Z3208 126)⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5083 u84 84),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u93 Z1490 93),(R (R Z5622 u32 32) u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2502 u104 104),(R Z7166 u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3550⟩,⟨⟨(R u76 Z795 76),Z5216,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1790 u36 36),(R Z5757 u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2690 u36 36),Z7465,(R Z2690 u36 36),(R Z2690 u36 36)⟩,Z3805⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z4462 u32 32) u96 96),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1088,Z5371,Z1088,Z1088⟩,⟨Z2138,(R Z5851 u127 127),Z2138,Z2138⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7796 u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),Z5002,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5467,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2319,(R Z6977 u104 104),Z2319,Z2319⟩,Z3326⟩,⟨⟨Z657,(R (R (R Z5117 u32 32) u84 84) u96 96),Z657,Z657⟩,⟨Z1553,(R (R Z5638 u32 32) u96 96),Z1553,Z1553⟩,⟨(R Z2556 u117 117),(R Z7233 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3645⟩,⟨⟨(R u65 Z851 65),Z5258,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5775 u117 117),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u62 Z2786 62),Z7518,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3840⟩⟩,⟨⟨⟨Z291,(R (R Z4646 u109 109) u127 127),Z291,Z291⟩,⟨Z1123,(R Z5389 u127 127),Z1123,Z1123⟩,⟨Z2194,(R (R Z5871 u117 117) u127 127),Z2194,Z2194⟩,⟨(R u121 Z3046 121),Z7837,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z478 76),(R Z5020 u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1331,Z5496,Z1331,Z1331⟩,⟨(R u126 Z2390 126),(R Z7051 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3386⟩,⟨⟨Z701,(R Z5150 u84 84),Z701,Z701⟩,⟨(R u65 Z1703 65),Z5710,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2612 u116 116),(R Z7281 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3713⟩,⟨⟨Z909,Z5278,Z909,Z909⟩,⟨Z1928,(R Z5794 u109 109),Z1928,Z1928⟩,⟨Z2836,Z7599,Z2836,Z2836⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4231,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z973,(R Z5312 u127 127),Z973,Z973⟩,⟨(R u7 Z1987 7),(R (R Z5819 u109 109) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7683 u116 116),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4931,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),Z5409,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2267 u12 12) u36 36),Z6814,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u76 Z529 76),(R Z5056 u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1389 u92 92),(R (R Z5610 u32 32) u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2452 u127 127),(R Z7140 u104 104),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3481⟩,⟨⟨(R u71 Z745 71),(R Z5190 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1752 100),Z5744,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2665,Z7412,Z2665,Z2665⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4438 u32 32) u96 96) u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1044 u29 29),(R (R Z5347 u32 32) u96 96),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2055 u36 36),(R (R Z5837 u109 109) u127 127),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z2948 57),Z7727,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4960,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1232 u96 96),(R (R (R Z5439 u32 32) u96 96) u117 117),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z6915 u116 116),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R (R Z5089 u32 32) u84 84) u96 96),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R (R Z5626 u32 32) u96 96) u109 109),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R Z2506 u104 104),Z7173,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3569⟩,⟨⟨(R Z808 u96 96),(R Z5221 u127 127),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1797 100),(R Z5761 u109 109),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2735,(R Z7477 u116 116),Z2735,Z2735⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4543,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1102,Z5375,Z1102,Z1102⟩,⟨Z2157,(R Z5857 u117 117),Z2157,Z2157⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7821 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z440,Z5007,Z440,Z440⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5472 u127 127),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u62 Z2351 62),Z6988,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3337⟩,⟨⟨Z664,(R (R (R Z5121 u32 32) u84 84) u96 96),Z664,Z664⟩,⟨(R u93 Z1591 93),(R (R (R Z5642 u32 32) u96 96) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2573,Z7244,Z2573,Z2573⟩,Z3663⟩,⟨⟨Z859,Z5262,Z859,Z859⟩,⟨Z1879,(R Z5779 u117 117),Z1879,Z1879⟩,⟨(R u62 Z2792 62),Z7543,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3860⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4679 u117 117),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1127,(R (R Z5393 u109 109) u117 117),Z1127,Z1127⟩,⟨Z2210,Z6111,Z2210,Z2210⟩,⟨(R u121 Z3059 121),(R (R Z7844 u104 104) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z482 76),(R Z5033 u109 109),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1339,(R Z5503 u117 117),Z1339,Z1339⟩,⟨(R Z2396 u109 109),(R Z7077 u104 104),(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3424⟩,⟨⟨Z705,(R Z5158 u84 84),Z705,Z705⟩,⟨Z1717,Z5715,Z1717,Z1717⟩,⟨Z2623,(R Z7288 u116 116),Z2623,Z2623⟩,Z3732⟩,⟨⟨(R Z913 u84 84),(R Z5286 u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1948,Z5799,Z1948,Z1948⟩,⟨Z2857,Z7615,Z2857,Z2857⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4123 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,Z5295,Z926,Z926⟩,⟨Z1959,(R Z5807 u117 117),Z1959,Z1959⟩,⟨(R Z2876 u127 127),Z7631,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4904 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),Z5398,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2236,(R Z6695 u116 116),Z2236,Z2236⟩,⟨(R u28 Z3081 28),(R Z7852 u116 116),(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z491,(R Z5038 u117 117),Z491,Z491⟩,⟨(R u28 Z1346 28),(R (R Z5599 u32 32) u96 96),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2407,Z7088,Z2407,Z2407⟩,Z3443⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1734 u36 36),(R (R Z5728 u109 109) u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2651,(R Z7305 u116 116),Z2651,Z2651⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4262 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z979 28),Z5321,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1996 7),(R Z5825 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z7713 u104 104),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4944 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1195,(R (R Z5414 u117 117) u127 127),Z1195,Z1195⟩,⟨(R u100 Z2273 100),Z6833,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u76 Z576 76),(R Z5070 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1396 28),(R (R Z5615 u32 32) u96 96),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2463,(R Z7156 u116 116),Z2463,Z2463⟩,Z3527⟩,⟨⟨Z758,Z5202,Z758,Z758⟩,⟨Z1757,(R (R Z5749 u117 117) u127 127),Z1757,Z1757⟩,⟨Z2673,Z7440,Z2673,Z2673⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4447 u32 32) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,Z5363,Z1076,Z1076⟩,⟨(R u57 Z2099 57),(R Z5842 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2961 121),(R Z7780 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4984 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1244 57),(R Z5456 u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2300,Z6946,Z2300,Z2300⟩,(R u126 Z3302 126)⟩,⟨⟨(R u93 Z628 93),(R Z5095 u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u62 Z1520 62),(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u57 Z2524 57),(R Z7197 u104 104),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3611⟩,⟨⟨(R u1 Z828 1),(R (R Z5240 u32 32) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1846 100),(R (R Z5767 u109 109) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2745,(R Z7488 u116 116),Z2745,Z2745⟩,Z3829⟩⟩,⟨⟨⟨Z270,(R Z4590 u109 109),Z270,Z270⟩,⟨Z1112,Z5380,Z1112,Z1112⟩,⟨Z2177,(R Z5862 u127 127),Z2177,Z2177⟩,⟨(R u57 Z3022 57),(R Z7828 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z5013 u109 109),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u28 Z1299 28),(R Z5481 u109 109),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u62 Z2362 62),(R Z7027 u104 104),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3373⟩,⟨⟨Z680,(R (R (R (R Z5126 u32 32) u84 84) u96 96) u127 127),Z680,Z680⟩,⟨(R u1 Z1672 1),(R (R (R Z5647 u32 32) u96 96) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2586,Z7261,Z2586,Z2586⟩,Z3690⟩,⟨⟨Z879,Z5268,Z879,Z879⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z5785 u117 117) u127 127),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u126 Z2816 126),Z7567,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4203 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z961,Z5301,Z961,Z961⟩,⟨(R Z1974 u104 104),(R Z5811 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2885,Z7669,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z321 71),(R Z4910 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R Z5402 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2240,Z6793,Z2240,Z2240⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R Z517 u12 12),(R Z5043 u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1379,(R (R Z5603 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2415,Z7101,Z2415,Z2415⟩,Z3456⟩,⟨⟨(R u7 Z723 7),(R Z5180 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1741 100),Z5733,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2658,(R Z7341 u116 116),Z2658,Z2658⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4318 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z985 28),(R Z5326 u127 127),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u71 Z2021 71),(R Z5829 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2941 57),(R Z7718 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4949,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1206 u32 32),(R (R Z5432 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6838,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u76 Z583 76),(R (R Z5080 u84 84) u109 109),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R Z5619 u32 32) u96 96),(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R u28 (R Z1417 u12 12) 28) u32 32)⟩,⟨(R Z2478 u64 64),(R Z7163 u104 104),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3534⟩,⟨⟨(R u76 Z785 76),(R (R Z5209 u32 32) u96 96),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1779,Z5754,Z1779,Z1779⟩,⟨Z2681,(R Z7459 u116 116),Z2681,Z2681⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R (R Z4454 u32 32) u96 96) u117 117),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1081,Z5368,Z1081,Z1081⟩,⟨(R u121 Z2123 121),(R Z5848 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7789 u104 104) u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4988 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5462,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2313,Z6955,Z2313,Z2313⟩,Z3319⟩,⟨⟨Z653,(R Z5100 u84 84),Z653,Z653⟩,⟨(R u126 Z1544 126),(R (R Z5635 u32 32) u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2542 121),Z7223,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3633⟩,⟨⟨(R u65 Z845 65),(R (R Z5244 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z5771,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u62 Z2780 62),Z7506,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3835⟩⟩,⟨⟨⟨Z288,(R (R Z4635 u109 109) u117 117),Z288,Z288⟩,⟨Z1116,Z5384,Z1116,Z1116⟩,⟨Z2187,(R Z5868 u127 127),Z2187,Z2187⟩,⟨(R u57 Z3032 57),(R Z7832 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z473,(R Z5017 u117 117),Z473,Z473⟩,⟨Z1313,(R Z5490 u117 117),Z1313,Z1313⟩,⟨(R u62 Z2368 62),Z7033,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3380⟩,⟨⟨Z685,(R Z5145 u84 84),Z685,Z685⟩,⟨(R u65 Z1698 65),(R (R (R Z5651 u32 32) u96 96) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2608 u116 116),(R Z7276 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3708⟩,⟨⟨Z899,Z5274,Z899,Z899⟩,⟨Z1924,(R Z5790 u109 109),Z1924,Z1924⟩,⟨Z2826,Z7585,Z2826,Z2826⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4223 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z968 u84 84),(R Z5308 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1981 7),(R Z5815 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2900 u64 64),Z7675,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4915 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),Z5406,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2245,Z6807,Z2245,Z2245⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u76 Z523 76),(R Z5052 u117 117),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1386,(R (R (R Z5607 u32 32) u96 96) u127 127),Z1386,Z1386⟩,⟨(R (R Z2448 u109 109) u127 127),Z7124,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3471⟩,⟨⟨(R u71 Z739 71),(R Z5185 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1749 100),Z5740,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2662 u116 116),(R (R Z7390 u104 104) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4431 u32 32) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1023,Z1023⟩,⟨Z2044,(R (R Z5833 u109 109) u117 117),Z2044,Z2044⟩,⟨(R u57 Z2945 57),(R Z7723 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4956,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5436 u32 32) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6889,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u76 Z594 76),(R (R Z5084 u84 84) u117 117),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5623 u32 32) u96 96),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2503,(R Z7168 u116 116),Z2503,Z2503⟩,Z3560⟩,⟨⟨(R u76 Z797 76),(R Z5218 u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1791,Z5758,Z1791,Z1791⟩,⟨Z2720,Z7470,Z2720,Z2720⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4466 u32 32) u96 96) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1098,(R Z5372 u127 127),Z1098,Z1098⟩,⟨Z2145,(R Z5852 u127 127),Z2145,Z2145⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7809 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5004 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),(R Z5469 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2320,Z6978,Z2320,Z2320⟩,Z3328⟩,⟨⟨Z658,(R (R (R Z5118 u32 32) u84 84) u96 96),Z658,Z658⟩,⟨Z1571,(R (R (R Z5639 u32 32) u96 96) u117 117),Z1571,Z1571⟩,⟨Z2560,(R Z7236 u116 116),Z2560,Z2560⟩,Z3647⟩,⟨⟨(R u65 Z853 65),Z5259,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z5776,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u62 Z2787 62),(R Z7520 u116 116),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3854⟩⟩,⟨⟨⟨Z292,Z4651,Z292,Z292⟩,⟨Z1124,(R Z5390 u109 109),Z1124,Z1124⟩,⟨Z2196,(R Z5872 u127 127),Z2196,Z2196⟩,⟨(R u121 Z3047 121),(R Z7838 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z5029 u109 109),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1336 u92 92),(R Z5499 u117 117),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u126 Z2391 126),Z7052,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3388⟩,⟨⟨Z702,(R Z5151 u84 84),Z702,Z702⟩,⟨(R u65 Z1704 65),Z5712,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,(R Z7283 u104 104),Z2613,Z2613⟩,Z3716⟩,⟨⟨Z910,Z5279,Z910,Z910⟩,⟨Z1931,Z5796,Z1931,Z1931⟩,⟨Z2839,Z7601,Z2839,Z2839⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4239 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z974,(R (R Z5314 u32 32) u96 96),Z974,Z974⟩,⟨(R u7 Z1990 7),(R Z5820 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2926 u116 116),Z7684,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4933 u117 117),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1174 71),Z5410,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2269,(R Z6816 u116 116),Z2269,Z2269⟩,(R u62 Z3192 62)⟩,⟨⟨Z535,(R Z5057 u84 84),Z535,Z535⟩,⟨(R Z1390 u92 92),(R (R Z5611 u32 32) u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z7143 u116 116),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3498⟩,⟨⟨(R u71 Z746 71),(R (R Z5191 u84 84) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1753 100),Z5745,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2667,Z7417,Z2667,Z2667⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4439 u32 32) u96 96) u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u93 Z1051 93),(R (R (R Z5348 u32 32) u96 96) u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2083,Z5838,Z2083,Z2083⟩,⟨(R u121 Z2953 121),(R Z7728 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4980 u32 32) u96 96),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5440 u32 32) u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u76 Z2287 76),Z6920,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5091 u84 84),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z5627 u32 32) u96 96) u109 109),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2507,Z7179,Z2507,Z2507⟩,Z3570⟩,⟨⟨Z811,(R (R Z5236 u32 32) u96 96),Z811,Z811⟩,⟨(R u100 Z1799 100),(R Z5763 u109 109),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2740,(R (R Z7481 u104 104) u116 116),Z2740,Z2740⟩,Z3824⟩⟩,⟨⟨⟨Z247,Z4562,Z247,Z247⟩,⟨Z1103,Z5376,Z1103,Z1103⟩,⟨Z2159,(R Z5858 u117 117),Z2159,Z2159⟩,⟨Z3018,Z7822,Z3018,Z3018⟩⟩,⟨⟨Z450,(R Z5008 u117 117),Z450,Z450⟩,⟨Z1288,(R Z5473 u109 109),Z1288,Z1288⟩,⟨(R u62 Z2354 62),Z6991,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3341⟩,⟨⟨Z667,(R (R (R Z5122 u32 32) u84 84) u96 96),Z667,Z667⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R (R Z5643 u32 32) u96 96) u117 117),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2576,Z7245,Z2576,Z2576⟩,Z3665⟩,⟨⟨Z864,(R Z5264 u117 117),Z864,Z864⟩,⟨Z1885,Z5780,Z1885,Z1885⟩,⟨(R u126 Z2809 126),Z7553,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3861⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4683,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1128,(R Z5394 u109 109),Z1128,Z1128⟩,⟨Z2212,(R Z6151 u104 104),Z2212,Z2212⟩,⟨(R u121 Z3060 121),(R Z7845 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z483,(R Z5034 u109 109),Z483,Z483⟩,⟨(R Z1340 u92 92),(R (R Z5505 u117 117) u127 127),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2401,Z7079,Z2401,Z2401⟩,Z3425⟩,⟨⟨(R u7 Z707 7),(R Z5159 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R Z5716 u127 127),Z1729,Z1729⟩,⟨Z2632,Z7289,Z2632,Z2632⟩,Z3733⟩,⟨⟨(R Z914 u84 84),(R (R Z5288 u109 109) u117 117),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1949,Z5800,Z1949,Z1949⟩,⟨Z2858,(R Z7623 u104 104),Z2858,Z2858⟩,Z3884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30455 ok30455)
