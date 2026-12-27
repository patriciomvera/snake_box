import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s12180 : Store4 := (node (node (node (node (node (lf 1335431) (lf 5302214727) (lf 3260715) (lf 8412679184486756958292)) (node (lf 1237015) (lf 14899888330) (lf 112159514787864) (lf 1237015)) (node (lf 90067113590792198824411146) (lf 135805726941351) (lf 94566053412904) (lf 90067113590792198824411146)) (node (lf 104466155454634) (lf 811091) (lf 12080578612) (lf 104466155454634))) (node (node (lf 1155211) (lf 15101206673) (lf 3244383) (lf 1080990362460094566)) (node (lf 87971467526284) (lf 140202833862863) (lf 327704) (lf 87971467526284)) (node (lf 1062946280693858444) (lf 1062978719843958954) (lf 117655797940264) (lf 1062946280693858444)) (node (lf 1144019321196232862) (lf 2007253) (lf 117659958689846) (lf 1144019321196232862))) (node (node (lf 1695889) (lf 119311307530389) (lf 3359083) (lf 8781442887394336833544)) (node (lf 3422904355) (lf 1153045214564909264) (lf 15704342552) (lf 3422904355)) (node (lf 3691421747) (lf 16175177957) (lf 139649520484396) (lf 3691421747)) (node (lf 117111747289283) (lf 16577650871) (lf 126458065109076) (lf 117111747289283))) (node (node (lf 14027202705) (lf 53332287348821) (lf 3473785) (lf 14027202705)) (node (lf 125906229502117) (lf 15772442787) (lf 102265050841116) (lf 125906229502117)) (node (lf 855784546461073558) (lf 9372026984762366017742) (lf 1026915281094344748) (lf 855784546461073558)) (node (lf 972891882010476680) (lf 141304358953183) (lf 15301804132) (lf 972891882010476680)))) (node (node (node (lf 1335443) (lf 13893198023) (lf 3277119) (lf 1035944470581657684)) (node (lf 7896026205551422750854) (lf 6510321749) (lf 1105960) (lf 7896026205551422750854)) (node (lf 6862972516324592599178) (lf 1974501) (lf 13690830888) (lf 6862972516324592599178)) (node (lf 4094124077) (lf 2023651) (lf 8634031088580233429044) (lf 4094124077))) (node (node (lf 1155085) (lf 14430150867) (lf 3490145) (lf 1144046255204139120)) (node (lf 12819112095) (lf 14967038111) (lf 1080958476085461016) (lf 12819112095)) (node (lf 11745452199) (lf 7315742797) (lf 139646433427496) (lf 11745452199)) (node (lf 13624713411) (lf 8121147495) (lf 131953610063926) (lf 13624713411))) (node (node (lf 1302663) (lf 1098995421161226388) (lf 3408241) (lf 7453277330577507614758)) (node (lf 15235063971) (lf 1859683) (lf 963886874261880856) (lf 15235063971)) (node (lf 12148170899) (lf 15906480301) (lf 8855355984270085161004) (lf 12148170899)) (node (lf 125908377247941) (lf 1007675) (lf 139652204838996) (lf 125908377247941))) (node (node (lf 14161191059) (lf 53332287348761) (lf 3391869) (lf 14161191059)) (node (lf 56627600613411) (lf 107598678076771388835266596) (lf 125354795368476) (lf 56627600613411)) (node (lf 1107989974220062870) (lf 9372026984762097385646) (lf 1080958476622889004) (lf 1107989974220062870)) (node (lf 13758980291) (lf 1153061708850118878) (lf 139653681234026) (lf 13758980291)))) (node (node (node (lf 581639) (lf 62128917192781) (lf 3227975) (lf 9371981935014948159574)) (node (lf 12550643867) (lf 6241820701) (lf 125353654517800) (lf 12550643867)) (node (lf 90673421238059478307651620) (lf 109412288176133265261609002) (lf 15301640232) (lf 90673421238059478307651620)) (node (lf 1564735) (lf 1859763) (lf 963869284357554228) (lf 1564735))) (node (node (lf 774704907479523466) (lf 1761491) (lf 3424613) (lf 747685507328426016)) (node (lf 14966841503) (lf 53332690051161) (lf 98964099989528) (lf 14966841503)) (node (lf 16040452263) (lf 7584194605) (lf 112161729380396) (lf 16040452263)) (node (lf 14161633475) (lf 8523800663) (lf 116561923440716) (lf 14161633475))) (node (node (lf 1695903) (lf 103367511432038939215151126) (lf 3359091) (lf 1695903)) (node (lf 12013887651) (lf 15504023779) (lf 117655797940248) (lf 12013887651)) (node (lf 12550824099) (lf 69826572574823) (lf 954857687056285740) (lf 12550824099)) (node (lf 15503777987) (lf 14020074998952721350716) (lf 131955757547606) (lf 15503777987))) (node (node (lf 1220629) (lf 66526426865689) (lf 3506557) (lf 1220629)) (node (lf 1035923583015338118) (lf 9003074083391570215076) (lf 918820093944234012) (lf 1035923583015338118)) (node (lf 8120623145) (lf 17248952559) (lf 112162266251316) (lf 8120623145)) (node (lf 15772246211) (lf 17249067249) (lf 954875279242330188) (lf 15772246211)))) (node (node (node (lf 1630343) (lf 16174948557) (lf 3473749) (lf 1144037459111116896)) (node (lf 85837127663781805736230924) (lf 12913153249393488019486) (lf 1106040) (lf 85837127663781805736230924)) (node (lf 95119232770189) (lf 131407411765419) (lf 17046683688) (lf 95119232770189)) (node (lf 140200551866551) (lf 958565) (lf 9371999930721760002100) (lf 140200551866551))) (node (node (lf 1187979) (lf 1728659) (lf 3359079) (lf 8781397851398063046664)) (node (lf 123705863938193) (lf 12986944728738600452128) (lf 14362001432) (lf 123705863938193)) (node (lf 131953275027628) (lf 16175177963) (lf 125355869110316) (lf 131953275027628)) (node (lf 55531042086981) (lf 17114783959) (lf 13691191372) (lf 55531042086981))) (node (node (lf 10805715085) (lf 9076798002144061571222) (lf 3252619) (lf 10805715085)) (node (lf 55528357437477) (lf 15772475619) (lf 139646433427480) (lf 55528357437477)) (node (lf 1098977826827436180) (lf 140203907735783) (lf 963864886311043116) (lf 1098977826827436180)) (node (lf 1630345) (lf 14093884496544902529118) (lf 128657893703776) (lf 1630345))) (node (node (lf 117110136283283) (lf 15101272279) (lf 3441023) (lf 117110136283283)) (node (lf 3288670245) (lf 16040911015) (lf 1144000075715772444) (lf 3288670245)) (node (lf 8120606745) (lf 1007735) (lf 125356405981236) (lf 8120606745)) (node (lf 1062963875027697860) (lf 3449251) (lf 1053954471044661324) (lf 1062963875027697860))))) (node (node (node (node (lf 1204363) (lf 6375989323) (lf 3457325) (lf 963886876543598676)) (node (lf 47832447000599) (lf 14899888282) (lf 116557561364504) (lf 47832447000599)) (node (lf 129205167038635) (lf 9076870067985174806694) (lf 12080021544) (lf 129205167038635)) (node (lf 104466155454618) (lf 111830139851395718072385586) (lf 139650057355316) (lf 104466155454618))) (node (node (lf 1269899) (lf 8855446076609906966672) (lf 3293535) (lf 1144040757646000230)) (node (lf 6375858207) (lf 140202833862815) (lf 8053391384) (lf 6375858207)) (node (lf 4228243499) (lf 1941613) (lf 123153356161064) (lf 4228243499)) (node (lf 1144019320927797406) (lf 2007221) (lf 123157516910646) (lf 1144019320927797406))) (node (node (lf 1302667) (lf 1098997070630109380) (lf 3391851) (lf 8781587010278994346006)) (node (lf 11208532131) (lf 1153045214564909216) (lf 16107044888) (lf 11208532131)) (node (lf 12282405043) (lf 16175177933) (lf 8265060173910305767468) (lf 12282405043)) (node (lf 14295867589) (lf 1693419988264583256) (lf 128657088397396) (lf 14295867589))) (node (node (lf 10134659219) (lf 66526426882133) (lf 3506553) (lf 10134659219)) (node (lf 98967590576290) (lf 1876069) (lf 112160655638556) (lf 98967590576290)) (node (lf 1107989974220161190) (lf 9372026984762366017710) (lf 9371972904725949218860) (lf 1107989974220161190)) (node (lf 1663051) (lf 141304358756543) (lf 128658296356966) (lf 1663051)))) (node (node (node (lf 1597587) (lf 14966972619) (lf 3309887) (lf 8412724221582542372950)) (node (lf 2214797321) (lf 6510321741) (lf 1138728) (lf 2214797321)) (node (lf 8633859947400709554314) (lf 16108011748) (lf 14227767336) (lf 8633859947400709554314)) (node (lf 4094124061) (lf 2023635) (lf 8855392017465150701620) (lf 4094124061))) (node (node (lf 42334217805837) (lf 1745107) (lf 3514795) (lf 720652914045222924)) (node (lf 10671579287) (lf 17114587343) (lf 94566053412888) (lf 10671579287)) (node (lf 12819226795) (lf 7315742765) (lf 98967589650476) (lf 12819226795)) (node (lf 14161584323) (lf 8121147479) (lf 12214796342) (lf 14161584323))) (node (node (lf 1433735) (lf 1761367) (lf 3441009) (lf 7969786164642314584102)) (node (lf 11476983971) (lf 6913040483) (lf 1008922871206674456) (lf 11476983971)) (node (lf 12550856883) (lf 8855504637150434525356) (lf 918828890037256236) (lf 12550856883)) (node (lf 1026937276964839618) (lf 1007709) (lf 123159664394326) (lf 1026937276964839618))) (node (node (lf 10403111059) (lf 66526426882073) (lf 3416479) (lf 10403111059)) (node (lf 127005875298467) (lf 13134604257418382180388) (lf 128653330300956) (lf 127005875298467)) (node (lf 3691421721) (lf 1657386792662171728) (lf 100067638165556) (lf 3691421721)) (node (lf 129206375243971) (lf 1153061708850118846) (lf 16107110512) (lf 129206375243971)))) (node (node (node (lf 1122439) (lf 123709085573325) (lf 3195211) (lf 1053959968602800214)) (node (lf 12550660251) (lf 6241755165) (lf 128652189450280) (lf 12550660251)) (node (lf 90673421238057828838834188) (lf 109412288167125515646877738) (lf 15435874344) (lf 90673421238057828838834188)) (node (lf 11732412989545260630046) (lf 1728691) (lf 1008905280631341108) (lf 11732412989545260630046))) (node (node (lf 918820095555379338) (lf 14430134467) (lf 3457381) (lf 6272640657369000624136)) (node (lf 1318945) (lf 53332690018385) (lf 12214255640) (lf 1318945)) (node (lf 16040583343) (lf 7315693645) (lf 116559775957036) (lf 16040583343)) (node (lf 15235375299) (lf 7986798679) (lf 117661435084876) (lf 15235375299))) (node (node (lf 1695919) (lf 119311441748119) (lf 3391859) (lf 1695919)) (node (lf 15235113123) (lf 15772459235) (lf 123153356161048) (lf 15235113123)) (node (lf 12550824083) (lf 69826438324327) (lf 8412679162496524402732) (lf 12550824083)) (node (lf 15503909063) (lf 2105589) (lf 14362280022) (lf 15503909063))) (node (node (lf 46731190542357) (lf 66526963769369) (lf 3359103) (lf 46731190542357)) (node (lf 2751782949) (lf 13208400242012121219142) (lf 954848890963263516) (lf 2751782949)) (node (lf 8120623129) (lf 16175177937) (lf 116560312827956) (lf 8120623129)) (node (lf 8634004080183119200394) (lf 17249067233) (lf 8634085144969901506636) (lf 8634004080183119200394)))) (node (node (node (lf 9664798854) (lf 14027432081) (lf 3490133) (lf 8855491123045232099428)) (node (lf 87971467575444) (lf 15101321431) (lf 1138808) (lf 87971467575444)) (node (lf 792728653582860428) (lf 1071986469458690250) (lf 1080976068271767592) (lf 792728653582860428)) (node (lf 140200551866527) (lf 958549) (lf 1080962874669400116) (lf 140200551866527))) (node (node (lf 1187975) (lf 102762974726248130400632900) (lf 3408231) (lf 6494019600652427411464)) (node (lf 123156108132508) (lf 12986944727638820388896) (lf 15033171992) (lf 123156108132508)) (node (lf 131953275027600) (lf 15906726117) (lf 128654404042796) (lf 131953275027600)) (node (lf 13758931139) (lf 17114783927) (lf 139651667968076) (lf 13758931139))) (node (node (lf 10805715081) (lf 9076770979996205891734) (lf 3375481) (lf 10805715081)) (node (lf 55528894341157) (lf 15504007363) (lf 10469310492) (lf 55528894341157)) (node (lf 134152566636692) (lf 140203907735727) (lf 8634085127377715462188) (lf 134152566636692)) (node (lf 1712325) (lf 14093884496544902529086) (lf 15033368672) (lf 1712325))) (node (node (lf 117110136348821) (lf 15101272277) (lf 3506559) (lf 117110136348821)) (node (lf 3288670217) (lf 16577781927) (lf 11543085096) (lf 3288670217)) (node (lf 8120508441) (lf 974947) (lf 126455917625396) (lf 8120508441)) (node (lf 1062963875027697804) (lf 3482023) (lf 1080976068808933452) (lf 1062963875027697804))))) (node (node (node (node (lf 1335435) (lf 14966989007) (lf 3522861) (lf 1008922872817385556)) (node (lf 118209782145171) (lf 14899822746) (lf 123154631229464) (lf 118209782145171)) (node (lf 102816082649251) (lf 1892581) (lf 12214255656) (lf 102816082649251)) (node (lf 104466155389082) (lf 2023669) (lf 7822338320538517733428) (lf 104466155389082))) (node (node (lf 1400971) (lf 1728595) (lf 3318163) (lf 1080992561483350122)) (node (lf 10805829787) (lf 14967038159) (lf 11543085080) (lf 10805829787)) (node (lf 11879702699) (lf 7584194667) (lf 126451891093544) (lf 11879702699)) (node (lf 5033746499) (lf 2023543) (lf 125356540198966) (lf 5033746499))) (node (node (lf 1433739) (lf 1098997070630109332) (lf 3285391) (lf 8781442900588476366880)) (node (lf 11476967587) (lf 1153045214564843680) (lf 983064) (lf 11476967587)) (node (lf 12550840499) (lf 16175177901) (lf 8412634126500250615852) (lf 12550840499)) (node (lf 15369609413) (lf 1040507) (lf 131955623329876) (lf 15369609413))) (node (node (lf 10403094675) (lf 48934106603545) (lf 3219847) (lf 10403094675)) (node (lf 125355869642914) (lf 13134604257418382426180) (lf 116558702215196) (lf 125355869642914)) (node (lf 1107989974220161174) (lf 8855513644349823500462) (lf 8855491092258906521644) (lf 1107989974220161174)) (node (lf 12175202411205714526218) (lf 140204310257855) (lf 15436021862) (lf 12175202411205714526218)))) (node (node (node (lf 1597603) (lf 16040714443) (lf 3547567) (lf 1008923972329013334)) (node (lf 102814874558611) (lf 6510321693) (lf 112159514787880) (lf 102814874558611)) (node (lf 8633913990596238000266) (lf 61030076604459) (lf 14362001448) (lf 8633913990596238000266)) (node (lf 4094074925) (lf 2023603) (lf 954862085102796852) (lf 4094074925))) (node (node (lf 112710479126669) (lf 14295916739) (lf 3375461) (lf 720652914447876108)) (node (lf 14966579355) (lf 17114587295) (lf 12080021528) (lf 14966579355)) (node (lf 16040452267) (lf 7584194661) (lf 100067101294636) (lf 16040452267)) (node (lf 15235326147) (lf 8121147447) (lf 12483231802) (lf 15235326147))) (node (node (lf 1695879) (lf 52232775721043) (lf 3457393) (lf 8781442903887011250214)) (node (lf 12013854883) (lf 7181475939) (lf 116556286296088) (lf 12013854883)) (node (lf 12282388643) (lf 62129856929895) (lf 7896161321232462676012) (lf 12282388643)) (node (lf 12027664488512300269574) (lf 893021) (lf 126458199326806) (lf 12027664488512300269574))) (node (node (lf 14161207443) (lf 66526963769429) (lf 3441021) (lf 14161207443)) (node (lf 127005875364007) (lf 130307497681061) (lf 131951865233436) (lf 127005875364007)) (node (lf 8120623157) (lf 1657386792662171696) (lf 7896026217641687826484) (lf 8120623157)) (node (lf 15772262603) (lf 1153061708849987774) (lf 139654083887216) (lf 15772262603)))) (node (node (node (lf 1237127) (lf 15101206735) (lf 3391829) (lf 1035951067651424352)) (node (lf 12550627475) (lf 1826911) (lf 12080701492) (lf 12550627475)) (node (lf 90673421238059478307602444) (lf 131407411962059) (lf 15704342568) (lf 90673421238059478307602444)) (node (lf 105015911309487) (lf 1108019663920054450) (lf 1035926878395613236) (lf 105015911309487))) (node (node (lf 918828891648401546) (lf 14430134419) (lf 3506533) (lf 7453232278088559411208)) (node (lf 53328528777241) (lf 12986944728738600517712) (lf 13690830872) (lf 53328528777241)) (node (lf 62125695688745) (lf 7315693613) (lf 117659287601196) (lf 62125695688745)) (node (lf 8338874188302428700867) (lf 7986667575) (lf 123158993305676) (lf 8338874188302428700867))) (node (node (lf 7600842271574581133446) (lf 135804653084887) (lf 3424627) (lf 7600842271574581133446)) (node (lf 8338730055520019054755) (lf 15369789635) (lf 126451891093528) (lf 8338730055520019054755)) (node (lf 134152566751396) (lf 132507192090855) (lf 8486466138791496826924) (lf 134152566751396)) (node (lf 8486466157489704943750) (lf 2105581) (lf 139652339056726) (lf 8486466157489704943750))) (node (node (lf 99516339626131) (lf 123709622509781) (lf 3383707) (lf 99516339626131)) (node (lf 3288670247) (lf 13208400242012121219110) (lf 1008892086491807772) (lf 3288670247)) (node (lf 3557105689) (lf 16175177905) (lf 117659824472116) (lf 3557105689)) (node (lf 51132727140427) (lf 17248952545) (lf 8634103159368411021388) (lf 51132727140427)))) (node (node (node (lf 352267) (lf 123709085556881) (lf 3424599) (lf 1053967665184194660)) (node (lf 87971467575436) (lf 17114603743) (lf 10469212184) (lf 87971467575436)) (node (lf 1062946280693907596) (lf 1071986469458690218) (lf 112158239719464) (lf 1062946280693907596)) (node (lf 140200551833775) (lf 958517) (lf 112162400469046) (lf 140200551833775))) (node (node (lf 1302673) (lf 102762974726248130400632852) (lf 3424615) (lf 7453277314084833198088)) (node (lf 123156108132496) (lf 141302345490649) (lf 15301640216) (lf 123156108132496)) (node (lf 131953275011216) (lf 15906726093) (lf 131952938975276) (lf 131953275011216)) (node (lf 14295802051) (lf 16577781975) (lf 117661971955796) (lf 14295802051))) (node (node (lf 11879587985) (lf 9076798001593970114710) (lf 3408249) (lf 11879587985)) (node (lf 99517413499043) (lf 15504007331) (lf 85769960357916) (lf 99517413499043)) (node (lf 105015642841255) (lf 140203773452495) (lf 8634103141776224976940) (lf 105015642841255)) (node (lf 1777873) (lf 14093884496544902398014) (lf 139653010145376) (lf 1777873))) (node (node (lf 116558702747794) (lf 123159866687700) (lf 1105944) (lf 116558702747794)) (node (lf 1400875) (lf 15503777959) (lf 918828887084204072) (lf 1400875)) (node (lf 34638710399019) (lf 974931) (lf 128654940913716) (lf 34638710399019)) (node (lf 1062962225558880396) (lf 3383707) (lf 1144026463994839116) (lf 1062962225558880396))))) (node (node (node (node (lf 1597579) (lf 16040730831) (lf 3244351) (lf 9371972926716181774420)) (node (lf 963857191810515078) (lf 14094516378) (lf 125353654517784) (lf 963857191810515078)) (node (lf 129205167022243) (lf 1974503) (lf 1144016568389681192) (lf 129205167022243)) (node (lf 102816283967642) (lf 2007219) (lf 918833288083767348) (lf 102816283967642))) (node (node (lf 1663115) (lf 5839167571) (lf 3408225) (lf 1144042956669255786)) (node (lf 10805829783) (lf 17114587351) (lf 954857684640038936) (lf 10805829783)) (node (lf 11879702695) (lf 7315742821) (lf 1144042956669141032) (lf 11879702695)) (node (lf 5570650179) (lf 8523817079) (lf 128655075131446) (lf 5570650179))) (node (node (lf 1695883) (lf 9002984002601856041108) (lf 3375473) (lf 6494019617145101828134)) (node (lf 12013838499) (lf 1153045214162190496) (lf 17046683672) (lf 12013838499)) (node (lf 12148170915) (lf 15906676941) (lf 8633995055385167888428) (lf 12148170915)) (node (lf 15369674949) (lf 1007723) (lf 14228062292) (lf 15369674949))) (node (node (lf 12013707411) (lf 66526963769431) (lf 3375485) (lf 12013707411)) (node (lf 125356406513826) (lf 13134604257418382426148) (lf 117658213859356) (lf 125356406513826)) (node (lf 1107986125593821334) (lf 9372026984762365821102) (lf 1053936878858616876) (lf 1107986125593821334)) (node (lf 13893214411) (lf 140203773386943) (lf 15704457322) (lf 13893214411)))) (node (node (node (lf 873787397950750854) (lf 16040845519) (lf 3211591) (lf 1035945570093285462)) (node (lf 10537361555) (lf 6241820749) (lf 116557561364520) (lf 10537361555)) (node (lf 33538124898341) (lf 109412288176133265261609034) (lf 15033172008) (lf 33538124898341)) (node (lf 4094009373) (lf 1859795) (lf 9371900851529957670964) (lf 4094009373))) (node (node (lf 112711552966797) (lf 14295916691) (lf 3391845) (lf 792710508485935116)) (node (lf 12819095703) (lf 9371954918370892693662) (lf 963869282075574296) (lf 12819095703)) (node (lf 12819226791) (lf 7584194637) (lf 102266124582956) (lf 12819226791)) (node (lf 13624729795) (lf 8523800679) (lf 1144016568390189114) (lf 13624729795))) (node (node (lf 1433759) (lf 52232775721031) (lf 3482023) (lf 8781623053369664536624)) (node (lf 15235080355) (lf 7181492323) (lf 1008923970718318616) (lf 15235080355)) (node (lf 12282388627) (lf 69826572574827) (lf 8412670155297269645356) (lf 12282388627)) (node (lf 13893165251) (lf 761917) (lf 128657222615126) (lf 13893165251))) (node (node (lf 14161240211) (lf 53332287332377) (lf 3473789) (lf 14161240211)) (node (lf 819750800901554310) (lf 15906676901) (lf 10469965852) (lf 819750800901554310)) (node (lf 3691323417) (lf 16175194349) (lf 819754096281436212) (lf 3691323417)) (node (lf 13893198019) (lf 1148553160883421374) (lf 17046683768) (lf 13893198019)))) (node (node (node (lf 1368199) (lf 15101206733) (lf 3424597) (lf 1053965466160939104)) (node (lf 6862900449933387776138) (lf 69825498701911) (lf 12080734260) (lf 6862900449933387776138)) (node (lf 97318390292645) (lf 131407411962027) (lf 983080) (lf 97318390292645)) (node (lf 105015911309471) (lf 991349) (lf 1053941276905127988) (lf 105015911309471))) (node (node (lf 918828892453707914) (lf 1728707) (lf 3539301) (lf 7969741112153366380552)) (node (lf 123705863954589) (lf 12986944728738600517664) (lf 14227767320) (lf 123705863954589)) (node (lf 62125695672361) (lf 7315497005) (lf 123156845821996) (lf 62125695672361)) (node (lf 1613893) (lf 17114783975) (lf 126457528238156) (lf 1613893))) (node (node (lf 9731940489) (lf 9076798002144061571270) (lf 3473779) (lf 9731940489)) (node (lf 1351717) (lf 15369789603) (lf 128650914381848) (lf 1351717)) (node (lf 134152566751380) (lf 132507192090831) (lf 8855401020266358947884) (lf 134152566751380)) (node (lf 1777863) (lf 17181868268) (lf 125359358771296) (lf 1777863))) (node (node (lf 117108525670547) (lf 14564384981) (lf 3408255) (lf 117108525670547)) (node (lf 2751782921) (lf 15504007335) (lf 1035913684256079900) (lf 2751782921)) (node (lf 8120606761) (lf 17248952529) (lf 123157382692916) (lf 8120606761)) (node (lf 112713566560397) (lf 141304291786976) (lf 8855491109851092566092) (lf 112713566560397)))) (node (node (node (lf 614411) (lf 16175079633) (lf 3211615) (lf 1053968764695822438)) (node (lf 86321998758028) (lf 140202833862871) (lf 85769960259608) (lf 86321998758028)) (node (lf 1062944631225090188) (lf 1071986469458493610) (lf 116556286296104) (lf 1062944631225090188)) (node (lf 140200551833759) (lf 2007269) (lf 116560447045686) (lf 140200551833759))) (node (node (lf 1433745) (lf 102762974726248130400518164) (lf 3457383) (lf 7969786148149640167432)) (node (lf 123156108116112) (lf 141302345441441) (lf 15435874328) (lf 123156108116112)) (node (lf 1466419) (lf 15906726061) (lf 11543707692) (lf 1466419)) (node (lf 15369543875) (lf 16577781943) (lf 123159530176596) (lf 15369543875))) (node (node (lf 14027071633) (lf 1777753) (lf 3449251) (lf 14027071633)) (node (lf 125906229436579) (lf 15772442819) (lf 94568469331996) (lf 125906229436579)) (node (lf 100617327796375) (lf 140203773452463) (lf 8855464070661142249516) (lf 100617327796375)) (node (lf 1777801) (lf 14093884496544365527102) (lf 128658162139236) (lf 1777801))) (node (node (lf 116560313360530) (lf 14161633435) (lf 1138712) (lf 116560313360530)) (node (lf 58827831877675) (lf 131407143526567) (lf 1080958476085461032) (lf 58827831877675)) (node (lf 34638576115755) (lf 1007715) (lf 131953475846196) (lf 34638576115755)) (node (lf 1062963875027648652) (lf 3490077) (lf 8265105231896812109908) (lf 1062963875027648652))))))
set_option maxRecDepth 524288 in
private def p12180 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1c8613d86a48e3f036419a86b485cb0cb4172471d8726059a18cc20d025a0c641b246ab854e1aaa38dc3f307d907360dc81cc87670ecc1d583b10c45045e0c381170cc51c6606280e48e2f08ac1414709815a025a381c2dd001d11be144826d0da9032e065846e8d6f0fd435b46c583521c0c0a1870886c70d8c2df82630bb50d8e13082670b8d0d861b0805306c51ac616586c506a21ac238ac26504d209ac30246bf86660b9215dc6bf0575116e1f883d688a3114422d4713859a0c9c17343d9874e0f62388c1ed06351c3e1a4802f03fd1c360d2801e8e17105421382b785120ada375c3350dd51c26121807e8e0f0eec1f54705819a005a381c2330e0306cc1ca4315841a0c540d981f28dff02dc162435986b21bf61db83e88df70ea41e146f984521bde1e083948deb0b3417246bd81521af2379c3a707851ab614486ac8de300d404e46ef83da07f212bc3c104ad1bb61a682cf03c906fe0df800e88bf009c012845e8c9b0c3432646eb81b20baa374c02700460a12200c21108011b9e35f82b68d431a8435946e5883608ea12dc3bd04b51a4e13a86928dc70b3417346e1804e008c14e82848dbb009c01186dc8dbf089c132823c8dbb08ac14342b988f610a415c4425804e008c21246db87460f5a36cc02100460272343c68708ad1b5e350823a8dab0e5c1e1845d06ff100c206837f05cd1b4e09480cb01e11b4606880d307290f4e1e981510d9f0e5406981868d9b030c07846cb855e00f411146c981520152363c00b0d7208bc03e46c5865a1ad2239c47308b51b0e1188688839b0b340e646c18d7a0154011818687f70db41fd84608d7f10a41e846bd804a04ac02a46bb87e60fa235cc2db027b0efc1ca4139827a00fc09c40a1805e028235bc34507ad1ad616582e68d67089c130823c8d630bd421cc43908591ab611386ac8d5f10a423d46ad84c20f7411e841708f11aae1188282812f019404b43db869e0f6a354c22b0cf51a9e09581a28d4b08ac12146a386720f5a350c41b07a11a7e11580888d3b05140c3469b882a100c172838104751a460db86908d3305140ab425d8782097234bc3c102c9091e0e38229048d1a561fa83d6858f0fd4163469384520222077c14301dd1a4610b86648d1f09ec121468d83920bc2081c103030d1a2e0f6828087ff0ffc1e8468981220a0a343c41704791a1616b82d5001d02e61158280816f02e405b80548d0704cc1b2468184f60b02024c04907850c3e166830e8cff008402c805487070bd421f83828cd30b6418d4667854a08c41404657815601ac04b4653869207f231ec23105360a021bbc33b06ed13b6170863c88eb050c0aa447187720fcc14f83ec88db0cf41904469834211a40d1446b86860f5a234c14b030d117e16c832088b309dc114867a802b018c00a437785a60c821b9c37706e60f5a0d6c0c701c906ae0d681ab072911561f983b9053e0fa202dc05b089910061e88429056905a604383c102c505860b0838d02d10406200810103250ff61e2845886270f1432b4311878a0ff2187c3c706250ba61e3831083cb0f1c18741cd87320ba2008c0110399007e00f81e4847f0e6c11f423d873608f21ecc3c507b108ee1cd823a87b70f141ed43df878a0f7a227c65309d90bae1cc82ea85cb0e6417242e787320b9a21ec45f08a910c622f843c883b117c20e442b88be10c2206c46b08d110162068404885310ac214441b8856106a1ffc42b07fd10fe227843e8867113c219445188ea1142220c475088110e623a843887a311c41e8446988d20f42233c46707a1115e23683d08707115c1c1445188a20e0a02bc05708990f761e283dc88df00943334159804a19a201bc021006d00d6010803481df0e8c0ac4017802e03ba0f9c02703e503c600b80f082130094084410b804a042a122c02508dd0436012810c81130e841224015802a0222019c0210065021e00a808685e30e7c17842478742091a121c3a1048509261d0824882af0e8c0ab415b8746056a0aac3a302a9025e01180968cc30e8c330465987e60f5a31ec2df001d07561fb83d6803300640ea4465855e1096118828688171094205445381ea03dc31e44458186039212dc1d304b50b1e10f82c6881f103c209c465082510262358453070504062228408803b0074080404987a211742358468803700f4024801a882b11ac20a43dd87620a5c1ee447388ea11cc33a445988b20f7232bc3970cea11661e8865908e500c6010803088231164208444d8026006a221c46b0885111e00b812f018603c21fdc3fb08990ff61d383db0cae0f0a1fcc47308f20ff41fc8447087a0db407a82f48cfb098c29a467b8742070c12140cd819a033c1ca4679851a02d415b4677805a07fa33ac3a70cdd19ce1d1814302ad19c6063800e8cdf0f141ee445588aa0e0a20bc45f082d19b60c1818502a2042a335c02d01720272334c12b0211199e094810a8ccb0cf40f681f88cc7060c0c38025018a04ac0854661828a0552026c047009a003a32fc39905d619761e8843108be11b2063c0c701920e5205fc06300f902ee05f803d0175196e06f800e8cb311d4233446f81960422217c45d080711ac2174111822208861e88403089e11ba10ac2150442015232bc45b0cab11d42394653831e14f2117c22d045e003a328c50d04ce143a1e1c3970785) (ReplayFast.packedGroup 6 0x61613884ba8153198c3304077830e1a9c0c14059801202a2026c1c503f1005602c858100b2005404887010ad500560c28015012201dc1848059009a0a542c68547040a02cc0e383cf0b0615f42b8857f04220ae42a441c78b32071c144826d0dcd0816058809d0de2008401f80410cda11a43968464838f16642c285890b1e162c1458204830b15dc02cc39d002a01dc184809100b217e43aa81c7030a1aac2e382890bd6179c2dc85d3078e0844130840d084e024415d82b501660a5404e872f0e5a0a120c2c0770bf20054184804d052a171c14481f7081a11dc2f785e70bd60d3c1ef81910309068e0d1866c83ef0f141e38626838f01642ed416d841607ca02cc09100ee00540e386ab06821c0402c859f03ee09b41448547073a0ffc2ce821102da1be41e382bb0166026c29680710b4101660e3809100b1071e1ce8077002a013414a8309038e151c0c2819105a20a2413683130a8217a42dd85ed078e1002189c3130cea063423d85310a7a10a439442d18a8e1d5c19483130b91061604880b1030a060c01283930e7e0a1a0e3c2d10b6a0a3c2ee8759038e024418981910306052c2d1404d812201341424329851616c2168c0150b7d0926230843f05e908161a784670caa0f620fbc18d07f9016638085a2806b026c04f8059006904f61cf82d10279071e0e383290656150a0e3c5f3066e156a03bc1c700ee043615386c280ef1cc41fb81c500ed02a603f80a881c705dc2504077868e0e7c04886af06e600840fc810d00ee061c1c8815101c5071e39880150122071c0fb83e3030606141c98153004a0f4c14341f7812200540e380b1068e0abc0e281dc8163010c05841dd840a079c0fc41c7868e07dc399410584160aba06ac00101aa041402a40c580460014085408380be19da03bc0c5009604143af4015838e1d843b183410e4608ac36e872701220ab4153824304920a541438701002a15b403b83d30e7e0f9c2bb81dd060a164c2cb856f0b36161c2c884b10b2a0d3410880830c85164e1d6857105160f0c2318429056a08442bf456d88b6164c2c8826909610eb61d683ab0ad91d8e11586dd0e4e024412182870162082c13b82ae8ec30514257c07b02ad116e2bb827304ce12ba054c45b030602a404d46d98072010c05e86d88ebf1d74007808d811a042a3aec15102a6003a3a0c0230042027a391c72301221c040b5473f8cda061401f872d017a027222dc09b013e016405e416b8e7e16ac0b584c487a7024439881e907c20f8c1e987410cd90d061cf834108b51c8e11586dd0e4e0244143820b01620abc3ae872281c70d04071475d839206a40f94549869e0f622a0c18d0a81151e2a3832906560c942a445f98bf20ca4195854a8bf3159c19b85f886d70d441b5475b8bb6168e0b685a28163013c058866c8e630e7c1a383d68cff027c04d872d03ce19fa385c0710166026a380c14b0332060a33cc14b0332060230dc14b03320eec38045f784c21c2a026c731009a0d1c0fb4565852e19e22a3c5470bee0cdc2b24547865e0cc42a3455d8c360cc4196855c8c37186c19a85648eb3063429b47018e0206023aac18d0a7d1d461df82dd85ba0e52350c10b071a0c0c35080cb025e0612085c187030604ac085473f82da05e42594735885e0f0a024c39700911b962ed828d09dd04361a0810c818b031408546bd8dca10d2350c0170605031616b80c48c1706e434d41e5831a079220cc1b90c16106411d423f847e10d21fec16d0a590bc614b83fc83ef1d440f380910e620a0c1c783930cc6060c178812b03ee042c04e872500021af22d3c3bf02cd16861cd85a70b420cac35042b7852e0ada12bc23104ad1b5e1cd86d68e4b00b43aa470181961c92305c4330de915160d8870083df098c136860a83cb036c3a541b3864e1512086c00d03650346167835303c9029e0dc86be80a7115c21586be809b1cd439680cb004e043404886c3013a014c02881ef009a0a0c33680d10716029c39f4757831a14ca2fac5f5066a0ccc2a345f58aba0cdc2fa454586560ca42a2475580fe027a089c22102251cd6004800b0e6906ce0d981a901c7038c178411d823a1d522f8c4f3052617c23aac5b10526139208ec28f0522138a019c03302391d4e0bc84bc847f106c11f459d82da16722b5c56b02e2140a3a8c239012a0a0a385c2970e160d623a7c2970dcd1d360d7820903e51d2e1e382cd064e197632e82e68e731ce4274459f82da167a3a4c3ad0b4d1bf6119800e861f0c9c18743ef83320fba2d4c3f30df90fbe1dd83ee81e703cc17a431186a20c421ffc16d0b5102661ff809880c3018409d4747846a0e523a2c06302cd097611a808504b91abe1b981fe87bb0c9c2eb40c5818a0bc215bc3dd0d5e0ada3a1c263047a106c23186f28e83012c007473f82ce068a2c6c3970736163239ec3c5081a1174379473b88ba0f0a39cc0b509791cde0b685a4870b0e141eb44c984ce132237cc16d0b4d16661e283c70b311b2e10286ca839b0c9c0e646ed87421be2053c0a7010d1ace19286ec86b30a24359424587e20d62094c12904891cb63968034821b07cc00681b10d12043239ac10b00a607ca399c09105091cc6048872f85060e4c0c3472d807e0104085800d03e51cae107812d00a91ca610882b48e4f024438b47258296058a391c2770485)) (q (ReplayFast.packedGroup 6 0x4bc38241a9833e021a0d3c067001d069614387090501064e34d873a82ff0724121417d87420f5a055c20f015505ae16c816a82e30194034828282df0d54334416d87360a4420640ab82660d9a044c27b0111005e00b803f089901ae03580aa803308240d78018826b06a40b6412386760a5a080c1ed050d03fe10f83f50d0103a61138742811b0e6436a837b06f2197203dc07b0ce501fe046807e81830e8c0b740a3845e090a02cc1f10501007e0c5840c803b0b3c1a783a7078e0e5c0b883f900b20f6c2a480a3003e0db4224844b088610c435982e905e60bd4091824f01d2007407f81930182101a00ec12301460404206817d00390406127820305620a6421080c18822004200fc3a7069e0b3c1fc83db0a92028c02c8171078e0e5c09b813501ea0bd421d84310886112c35982e906d6080c15980c1070609340d38299083e108c20584130326007c0be81f5081903060bf80c1003b040400e4059859e0d3c1d38059078603d412440178186005a008c201034a004214bc2d30639014e165833300a509461f88706844b0ebc358416b867205aa10ec02f0ca5084e19386f4840b0d1c34641f9867a1bba0f7c00d0d8d079e0d886c483670e641bf419787e6065a0d1c3b706be0faa0cbc29d0589065623986f282530c740948302831b008401381fc82f30e441c4816482eb0c041ca409b8766026a059c0a9016505ce0ba850502e612820bac17b040905be0a186b882d70d5418e4169877a1d1a0a6c0270299054e03a808f013d054611886f6815702ac043414d8352003a0a5c16702c602bc043410d873e05141cf810d0569052609780f0815302a4256817b0a05051e0a1812a828b050c37b413183d207e2095c16902c1043e32d80e3021d01b60b3806d0729043e03a8156821b0f043a3410b80ea003a071c1470292003a065c14d029e003a040c13101e101de0408076818b00bc0fd40b38b02145c0ba84c4816316ac28b816f0989019e0338069072902a60bc80e281370ea430840818102098c04082710971023633e854d04d6129a040c5bd04d612da03fc5510ab2099425540778b8e174c13284c480b30d3c1fd86f280970aac08a4015843a084c02a4001809600542eb8001009600542ef400183ce012c00a80c503ce012c00a80010ea615e2000c4af011a01fc0f38059000201dc144804b002a04343038601012202c41d382970306061c112838b0322032c3378479083a09440408166800301dc00a804b03ce043403f809103060644000832b0a9e158c2a986ad0e160ada000c0910216000402c8183032e06540c8807f016208940c380150096079c0868397078e02a42bc831307a20bc420d823d00e2026c33f80b303661cca086c1ef04ce180203fc07f002a012c0f380c58296051439b857880ff186c03f81e7002a012c39b407f809600542bc84af0189012e025818d02961d6c0c681450aee012e0c6804b00fe04340a586f8821b012c2f3407f809606340a2857c809706340868145009601fa086c18d029605ac0c6814b028a01fc1c980b103ce0eb422d810d051615c436e8145071a0e1c24a812a821b06340a2807f07260244344828703c60ab436e81e7064e0f1c0a5815107220e341c3849502561cfc3a683e70d4215ec37d839d00921174221830f021e14aa025c6d90296054c0a883930e4e0244143810d0552068c025803f001e02f40f486f083cf079c0c6814b02d5079e0c681450b0107961de839502830b6c38140778e4e05041538076820b1d440074077874208ac0488141020a0f0403b41cd82f612ea0cdc32701b20e720c6c19b00b1023602c80a9011a024411886c30306042c14382a9054a0654000800d03e61c943604077812201dc361405980b206343938091021a01da0d9c2950dcd066e02c83a1031a08a41e080910209063602c81418122050203bc2a900ed05060c183a104561c9c05883e5020904fe193839c80b30ae402c807f812203141c9814b02a602c434484250552068c01f807e80b30ae4048805881b706e411f81cc81ab08cc35c40d3866a0c9c2b340c581a6031400a861b0b4a05cc25e40d3818a00542f040c5821a0ae406285db0a6e17642e583b10aed031615c8015018a0ca406a81b2818b034c0cd82b901221c0413682890732031406d85350a7614b41d58227078e0b340a084510785036e144839901b6063423781e50e9103160488701073215f41d68575078e0b3411383c3083211742b88409027e03120cdc0d305120ae41cc85d30bce14fc2c08363044e0f1c19382cd031a1b5c22b81b9068216e42d5814b018903561f8846b070e0312069c2b90769031604881e7018a023433181870306042c065819b01a61c9406a43b58b8e16f42b985330b860ec61b183ab01b60cd41cec3c3085e1b8a142c27104c6133a095c091045604ac1428286811b0024046407f817a01fa1a0c141076a10f2194c55d064a0cac193855e8627063429c41058d9e042a058c0910d120a1c058810485e3181c30083b105e10aae2028436850b07a43ae40a9812202a2095c1e7018a042c0c381830002002409586d103360154115872483cf0aac0f3828480b3016408541b3836617d2168c3990e9501fe03f809a857701041574015802a0ae6048814501510ad6119865a842305ec25a420582e212ca0e3c1370a15) (ReplayFast.packedGroup 6 0x9b613c826c80df0fc4037426d80be011c1bd419f8dc20c5202fc3b900bd064e136819280770fcc0cf402d805a00ea0a7c00b029d012e19a804a820b0e8c08242b587420c3a083c6dd020d043e087836a85170a2c193873905690d8e24e818f09490d7e29a818f09cd0d662ec85c306b2173a105c533031e13920f9c4e3031e14c204bc53b031e13aa028c1a503e6014404b820a85cb06ac0e54141876e0502033c0670d1d07961d182290d2601e40f242bb86c617120a0c1410575069e02281a6830b109411881e48113061425b4067837a089c1178088806b0e540338034830b09b40c2422d845a0b9218ac29d03de0fcc2d4835f06290d761e2835c86f711c4341845486f3089c0ab409381260a1a1bbc5d504c6172211dc23b0b990d6e1ad84e885530aa426d436b81c605521b4c0e30216055a1b3c15502ae0b6c03e428187120a0211fc3a1047d0d6e0c785388553063c27d4281871e0a7414082a884a3019c03e419d833a0d6c128436384c6174215bc63d0e9a095a057c38907220e3c1cf80cd00c6021c02780af056d0d761e38526869f16c419b853285af1b4c040831c810b021406642b785ae03c415b434d82f6136a151c2e505aa04320eec1dd055d067e1dd819f05460fb21a1c33504050bd617a818b031e14ba006c00d01c901ae035816084171c5c10581a58456069215dc22f072900f601e82ba853f0e84115839485370cd43a7405f853e017a12bc29b04ad045619b8114844f01e40074073844e01ca02fc3f300bd01b6036814a846708cc0f2434180ca01f218dc1f106350cae1a186da864b0fdc36d40998056026211fc22903c9017e02f83e882770edc0a08394823704ec08d415f833a057a0ecc1d9047d006e0ec801a802f076400b405f83b2017a162c1d905890c860ec8670859b076416642f183b20bc218ac1d90dfd05060ec814083cb07640f2410583b20412156c1d905590c060ec868481470764051414d83b20532087c1d9021d04360ec810c81c70764071401583b20052065c1d9019506fe0ec81be816f076405b42e583b2196a02ac1d900a908560ec8214801f0764007422f83b208ba163c70100d60592161c3cf0372081c1bd837d0d7a0b920c9c28f0372064c1bd837d0d7a1afa103c2070e7504a616c8128823f0d24017811e820f0764083405983b2005c02c800e857b0e54159c1d909d90aa614e86ba82170764085405d80ba0aca142c063010d08e61a1817c824300bc1a4812083270ccc0c941e787ea01ba0ecc489093205ec23e406f868a1b6a01ac06f006906c61d583a70ba9069e02182490341068e1638284803b0c9400e415f87e6068a00dc395002f08e418040138552030c00b844d007200fc36683bf0026057c18282f7057a006c06a81a6818306c406040e785b20e52009c017089a00fc36683bf00720aa4061801303ce076418282f705f2039c0a182c302ca01940ae8301846e003a0f3c017089a00fc366805700b60aa40618013060a039c0a18673060202740f34301802e113401f86cd077e00e415480c305ee069a161c30505790b061a481fe857b030c0ab80e68037018c00d808680bf0fcc38d82c300be0b0212ac3c5079216ba020c2bd008200f412a83e1055d08fe012872a834f004c0d342218be20a4414784f0826306ec098420186020882008c201081e0042053c28f037208fc05340d381a61584195861c85c30cd41998530840b05fc1c78204858b032c00782e10dd904be162812f06410ad61ee85d884b308c415386ab0772195c12c428b85161762140c3150501081e19982b480bf017c103420184021c32150c3490db502ae1f380aa848f09dc12341ef87e60a820b7c33902dd079e00381ee829f0f040f3406d829e01b2194c3970e79036e14780da828b0e8c0a2409b874e026a190c38b0e3901361a3821700990a2e26080b509d5064e14581b904da064a189c39b0d0d0ad6147860a80e70e6c0394207840e0ad2187c22b03590c0e201841505ce0f3436f4301860218841a9862486030d3c1a8861e8443188c314834d0c4d04560c7802b0526088408a41a98776058c0d4816685ff0c8418d812d06d103360b28167025e0332086c14302190a861db82a106ba0fa217ac4df03121382004c00900f9007e1e4801e85e301a437e41058286030408242e987ea1a8a16ec33d0e210b6e00480e48097012c17342cf86861a52166c1430d2e02140074073852201cc34342c78e2a0b1c13882730bfd0b1e38a82c70c1907fe10b81fe858f1c541378602850b0a1426984cd04c21342142c2c7050a132a163c26d09910b161c5839302c90ae602780f0813318ac31680988227063c19b802b0526044a11dc263044e06e4147823a841f01d401a410783f2070400782e1020e07ee0f6846c8107083c148828d0c0900ee01d808300be05340fd40c58692031215bc3910712058a15ac1330d9108361b08369041a0c82159c1250275033606680f082eb0bfc0ba42b185fa03c2156c1ab001d0aae03e867285530e7c1d180c301cd0a961138263047907261a381c8853309ec16341c98392063214bc08702c9093e1a381c503190936319830d0c71092601280230d39090e1db82dc84271cd4109420f89e60a2427a4209804a009c1bb4203831e0a3420641f584f20a6c160415d860607d40ae839483eb))) (q (q (ReplayFast.packedGroup 6 0xd3424e4053878a0ccc1cb84570856014c299850b0e3e1702029c3c506660e5c22b841700a608ea036c2cb085610c407986b480cb09c419440618596050202fc275056d01461fa805080bb0b7c186405584ca01ca028c21f03e9009601280b28077125c0bb848a805f195c066402d8792141a012c47502e500760bd84c1097e00742614023802a146400a817b098d008619c8128803709a42b24015802a009436c802500460c3c00d80b10776050c1d18021005a01d409d802f006b01d40a183a301ba042c15680c1043900be017805d0242047c04e812500c209fc062402d80460094010802f069200540ad80a1013e037405280bd02a600b2010c0b10036050c1d180350042061201ac01b016200941dd8143056601d400b80eb0295008e00a80250db202c400d802500460acc03a8143074604ec11b81688067121424184810326121a011c025011e008c00d80b102860e8c0c24023804a02c400a86d9011e006c0a18023006a046a011c143027a08dc08740218162006c01283bb028601d411a805102b500561f980b10776050c1d180150542008406e824c80430e8c01280150d6e006c0f780b102be00ec01080b7042a065a00ac033003607bc058815f0076009402f811b00aa008c00a819e80ab19ac072800500a9017e1d1865908ea017c1a5829d048900ce1d1865905de046a00dc03300360c3c1854035888a06a2019c0250036046c058824f056601d4019401b803601bc159802501620eec0a180350236006c0ce86cd00ea052c118812e806b0c2400dc30b023602c4012801b056601d436c803381be03841dd814307460a8c06381a90572019200dc11b01be038401280b10776050c00d83a30cb200ec1768395006a00cc1368065850a01b2019c7410065006e03280b102360c2c1dd81430746037c16982090035017e1dd81430746196419f833b05b60394222812f000a059c0a5825300bd01a609b851680cb0e8c0c14051827a04ba00bc017020900ce180801a804b02c4012803303320144153831480a300cc05882490e0200940a182b300ca014411f809480a319e40a183a302a20a9c1f7812d062e0c643338364806701a41d180b1004a00cc15983bb00a201f617b825080a3050c17b86ec807f0cfc07d4033804a02c403480330236030c3668447008a0acc00582cc806701a4369802501620eec0a186ed0452033c04080f10292011401f812707d60f5403e805108b200ca028c0b1004a050c37680cf088a02c401281430dda0b54113805080fb02c41dd8143004a1bb406780f1008a056c13b80a280d301a412c802480d3009405883bb0286059c13b815680a3091c012c0b1077600940a18199058d009615980b10776050c1d1802500a201f4128815700d2059c17b80cc80a30fc41dd8143074608e417f805080b7016c14c4025856602c41dd8143074602bc012817584a2055c17b85a6823711d4058402581620acc05780090776050c01280f10292013c1428164804b0acc05883bb02860e8c012806900c60332012c0b10776050c0a54021804a008401c804502350506149831e815f08ac05780b1056601e40a183a3028102be18580af056601e40ba817f040a07241164175856601e405883bb02860e8c1608050815f02c4159807902860e8c12080af0283090c36e8140815f02bc185412f874606b2057c0b10746050c1dd82b3048202bc1ca406d871e050c1d1806d025e03c2040c3a302ea0202159c6730161083e32884a30a4209a42914137826e17aa047c08f041d04de09b853e837b1b7435281bd0d3d014e0dc8052855f055406e80e28513142c28781930a110a0614084ff066e146a049c0930a960cbc2b4428186620cbc27e40b182e602c20c5c4ef031616b2130c2890bb5073e0e7800e834b183c30482610c29014602885450349093614086e1003507c60db868e83070fc435140a78bca16e405385c681270cdc19885fa80d701ac0c14059867206ac02c81f101260d5c15741cf802e073a0d5c24d004a0acc18d800e814701e41d1800f0356028a1adc2cb0bc50cae105826306bd0b9e173843308c20cac1e143558656012217fc07905831b7416040958e02025415542f38d6a17020c7c18f0a7d0b06159829e816b131405a84ee850f127c14684d2837700bc0dd82c0837b06f41134189831214fa12dc27904b506260c485ac8123024411b81f1050d0b0e16582f308720b9a0e7c1f1036906be0d781cf05fd00ae01584f883e7113c1ad81f30586082a0c7c18f09dd02d605a85da845f0b2c26a4067845e019a190c2930cbd0c7e1cc865c841b08041b6410982120832186c1eb08d90b6626a860904de185204cc4f906fa17f40c7809884671234248849301b6123a0b4c36b01ba0da207dc45f02d103de07b80fa82d30b640b48233001d04a61aa812881c7038c1bc420d841a0c72126c31d063e009c15940c7818e0e5419082d501c903de07a80f7061903ee12680fb06fd0e0e1c180f501ee18fa1c1c63701f6192a005c00b00f90c362298641061a18ea1bfc6470c9a1922126c24d0c690df626c8619016a13e20abc0bf02ad029e16580a6856f1aa415b437b8b6609ac25a432b87520eac2e6431587760c52044c08904e609c42df431587e20fb202ec12100ba047a0a6c70f029a0312152c50b054a1432187c3f10655) (ReplayFast.packedGroup 6 0x50c17186610d32035c16d836700e2111402181b3084e00bc165831f00960f140fb8029020e0262040c3cb008a0a1a021c18f01760e6405a80430a7e03d419a863100e5010e1cc85230a52010c280820f0a420f1414d4073898a01162ed85ef0ba602d437282690e9d005e05981430746005c0398475008a050c1d1816901aa018a022c2e3008a0392039c0b300c6005c032814300da01cc0598143017e169a039c14307460bdc0a8406d80f208fa00bc0b305c601b423a867300ea01cc06e8017061501ce01683bf061501b603180b30ce6050c01f83bf0ce6050c05c82f7053d00ee2f785eb0a2e00ec2f240658ce602ca01fc3bf007d018e171830a80bf0e6418f845707020b2c20b8609034a08f202ec2d906261822017c14b077e135430a84f70c46006c307400583da0014080816f07220e2401740438a460a3426e403b865a0ebc1a8806d08960db407c80a08067052c22386cd02ca013c043402d828611d43398075088a052a012c3c50059007e0048013802605243a2814a802705940b182b90509003613085c6800b1a2c16e81fb020200f405681d880070034002800305c6039423a803a801b000c0548023001a01bc009817b09f60aa419a801f0a160a44032401f8152010c00f80030152004c0bd84fb066a0034154806f0086008c1d383c5002a143413580490526023c115809d0a2a07c4109401381520034037804300460f140a183a3000612942508363066a0364009801f096e0a4418f82c902a1007e34980790065004e00184a5066a01bc01183a7004a004c03b801e804b129425080d9066a0d8c1e2814307460b8c02e825f004a0b6c222814b07161a3c33d81b706420dea02ec4a509420e9c379819b08ba1304201805d04560efc073400d8152008c0a183a300060b8c03d81550ce6035c00682db00e2042c22280c902a2000c03b814b0de60efc22e840300ba05ec285850d0a260b2c181405d894a128438f84be808702a401183c50006010c02e806f00be117437980630112129425d84a106c608a419a828d01b20c7c164814480c705ec139850e80bf0e6402f817b09f60d0c287405f873212941a184ba80bb010c05481430746000c171805382aa19cc006810b008b03240a840438152008c1e28003073200e4379845d08c610a4021806f008a0cd410181cd0a1d011629a853700361292021c0a9004600e4379845d082a100c1d3814300060b8c03d81550ce6035c00682db00e204fc0858719088a03240a583bf06b207ec17082890d6a05ec25f403f8b4e018c0a540338d2609d41d0805f0c7a053c162401f802a000c1e1845d080600cc00f83c308ba100c001803f0522137c0cd86eb0d2213aa01fc3c308ba100c001853303361bac2e181b7013d00ce28582a909b614641e2816c803f007c09f82eb011a06dc04f8096803f0e6406b80d90cc214bc00f84de8027047401280d705c200cc01f80430656004c1e2831f05960c1c02985b6807f047401280d705c20e6401f832b00260f1432f82bb008a098c0dc85b2808b139429985b1038e0452021c3a3027e02341748096807f009406b82e303e60232019c0150361009e23a80dd00cd001e06e805d01c5000e00180a905c6001c01381d304f2095a001c0a9002a00fc1df80330286000c02181a7052d00ce01f80a908ea0374339800700ce00cc04780b903760da2019c007015211d406e8067007e0efc01183a701ae19cc0a180b900ea0da40a582f9008a01dc0194045867e0304334403f8152001c171802783ce0c2a009c01506ed001e0038307000e02cc0a1815501ba004c01a8015007e000c013403f80460f040a1815501ba035c33983a305e2002c03a82bd007e08640a6403f874e023c0448033827e081c2e1400b8782050c0aa80dd0ce6002c0ab82cd088e059a013c043008a069c366812a8027001c18380b30286055406b8015000e009c00981a300460e9c09f80dd0ce60d140198219007e011e03a814c807f068c01186f308ba105403881430556055c01f8195032205840bc82d706b100fe14a81708067068c01186f308ba100c1d3808f0666081c17940278286055406e8673008601141248285034205840b282fb01e1004e00383070166050c0aa867301ba038c0038345004e008c1d380790286055406b808f00260ccc01940398ca205ec03984ba806706f40d5825f027e0d6c1734027843204c2009c37102f9001e171830b0026074c05483a3028611d433980d701ba01c401f80350102000c01382ab000e08740ed80c4800f00e42268047000e00cc0e5822302f6078412f823281030b8c1858013015219cc23a80dd006a050c1d18081015701d40c2408188ea037433982f102860e8c01f81d3077e0aac005815704ba0b342d380ab05ee057201ac2770379004e04082e306160efc054814301ba19cc05b80b900ea052c07682b1002602f40a680350692076c0c640bd84fa01d40a1801507460efc17182e503c21b2c37480168173050c1d183bf02e902de054867302860b8c18583bf00f2052c17b83bf02860a7a057c0dd002d017602e81c103d604640fe40a5802a0c92051c1d1035d028607a8224813b1aa413d809c813f19940fc821b006102760f6833d045611640e180b9020202b40ee40958a2205ec25e408f84221422040c475015101ce13384b880df)) (q (ReplayFast.packedGroup 5 0x11d40594005878a01dc04782f5001e0014197833702f612a2008c53f04aa01a42dc85c707360454277400585ea00941408005001f01bc1aa8293011d003607084748003000404a85e080171b4c0a4818080130e7c1c782d50782032c042800e8007030c16b40018002000c24d40018166050c1d180090016000405586728003002c00480010166050c006867308ea0374178802702ae096a006c00b00120004059814305c60d9c0a181e4801700241df80b305c6002c23a867300ea02bc016400b801200340598143077e19cc005803e801b02cc0a180090ce600fc075806700010016251800509b9002e1d1807c80130004004805100c5002600080b3002a0e8c001800b00f611d433980d700e2002401d82cf0bce16e42e3807701b5002e0008009000602cc00a800b03ce00ea005c003016600540fb814307460b8c0c780d306160fd423a836701ae0b6c02d84450e32052c1c282cf0016179c1ba836f01fe1c8409a80f68017137429280610a39002600080b305c60e8c174830a800f17ac034820c800b148402a851e8003005c18380b3000211d406e8673000a0bc41e080d700e2050c00a83a30006001c0058075057a092c2f38713085a110419384c50b8e176c2f785e504de0ebc1a980d101b6004416140078166000423a80dd006a00160028307002d0016059800108ea03743398071002e000c00381a3000a029c1d18373008d001600180b3002a19cc0388517034609f423a80dd0286004c1c580d7068200140818187022e1b4c1c1844d007a0a0a002c0030166005400682e304aa062c02f82d1066616e4002828b0b86184c31385f70c2d0016059801507460012003c0b3000211d406e81430ce6004c1c580d7002e0054001807b00f20abc00380590bce1c4c21a8429098a176c2f785d3003613ba003c015073209540c58007079a0202003c0d7068a00541688009066616e400385e680130e64022822f063d000600b80b302860e8c171800100a6005c00083c10166050c171800906ce0b8c15a40098006063c00b8001078202cc0a1866101de00a403680830012145c29f80d905a2179c010816b05fa05640b14029816603bc0388003002a198412a818f0052020c28b853f066a036418f838105960172014c00301660054330825501de063c00b80010782050c1d182e300f208a437682bd0592034c28b853f01b21b9418f4001816600541d1800305c600a403d84750ce600b406b807107120efc38c853f066a0034017800106720c741b883d6805f09540c4805e805302cc00a80030732063c29f83350052095403940298732000c0598015031e14fc19a80810176) (q (ReplayFast.packedGroup 4 0x4087807708ea000401181430ce601d401983a500e201ec1e1845d082a002c0478003003a0a94147850a8007050c339847500ea00cc1c483bb0002024423a833b0006037c006867300ea0424027814702b204cc091400b868e02940f4804c800f000418480b3000a01ec03b80b3000a11d40a1867300ea00cc1dd8001021e003406f83a305de06fc29f85eb066201a409c8389071607541c2801f06c20804003864f0892077c15f81d70886190432281b50116078c26c84d501a2135a002c00106120004059800f01be019400680d70026004400b811d002a0e5c03881430682023c0378023078a0014005806b030e064407e811300fe006407485570622155200bc0b3002a004404d8001001a003c00980df00ce023c037802300720fdc149817d06460cec00e8016802300041848001001e0bbc0598001001a004c007803700ca037c06b801b0021007e05181ce80230884006806902720054049818f02860d0429f80110b8e16e40c3839b01fa04441e2802b0c5d006e00a806707ee05f200cc11d04160d3c19485c8802f0aa41ae8048802701940598001002600540e28347001a050c00f834107160c2400b804d03fe085c1c2801900ae00c40f080410505004e000834700ca02cc00780df002a050c03380130612005e1fb8384801f) (ReplayFast.packedGroup 1 0x162000423f849b02f6122a000c00501660004001800f01be002408640038006001618280008007000c18480008007001c059800500f6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12180 : (runProg 5 (evenMask 217) (s12180,get4 s12180 0) p12180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h66 h76 h84 h94 h96 h100 h109 h110 h116 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s12180 := ⟨⟨⟨⟨⟨(R u65 Z26 65),(R u7 Z1990 7),Z3522,Z5755⟩,⟨Z493,(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z4008 u76 76),Z493⟩,⟨Z1044,Z2657,(R (R Z5071 u84 84) u124 124),Z1044⟩,⟨(R (R Z1495 u94 94) u125 125),(R u57 Z2945 57),(R (R (R Z5350 u32 32) u96 96) u124 124),(R (R Z1495 u94 94) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u100 Z2074 100),Z3753,(R Z5866 u124 124)⟩,⟨(R (R Z704 u94 94) u110 110),Z2435,(R (R (R (R Z4755 u32 32) u76 76) u84 84) u96 96),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1128 u94 94),(R Z2770 u125 125),(R (R Z5163 u84 84) u124 124),(R Z1128 u94 94)⟩,⟨(R Z1603 u96 96),(R u126 (R u121 Z2997 121) 126),(R (R Z5434 u32 32) u96 96),(R Z1603 u96 96)⟩⟩,⟨⟨(R u71 Z322 71),Z2166,Z3801,Z6838⟩,⟨(R u1 Z828 1),(R Z2501 u110 110),(R (R (R Z4834 u32 32) u76 76) u96 96),(R u1 Z828 1)⟩,⟨(R u57 Z1239 57),(R u126 Z2809 126),(R (R Z5246 u32 32) u96 96),(R u57 Z1239 57)⟩,⟨Z1743,(R u121 Z3060 121),(R (R Z5612 u32 32) u96 96),Z1743⟩⟩,⟨⟨(R u71 Z370 71),Z2243,Z3862,(R u71 Z370 71)⟩,⟨Z908,(R u121 Z2551 121),(R (R Z4966 u32 32) u96 96),Z908⟩,⟨(R Z1388 u92 92),Z2872,(R Z5301 u124 124),(R Z1388 u92 92)⟩,⟨(R u100 Z1866 100),Z3243,(R (R (R Z5641 u32 32) u96 96) u124 124),(R u100 Z1866 100)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z2016 71),Z3610,(R Z5781 u124 124)⟩,⟨Z545,(R u62 Z2360 62),(R (R (R Z4138 u32 32) u84 84) u96 96),Z545⟩,⟨Z1070,(R u116 (R u100 Z2704 100) 116),(R (R (R Z5116 u32 32) u84 84) u96 96),Z1070⟩,⟨(R u62 Z1509 62),(R u121 Z2955 121),Z5378,(R u62 Z1509 62)⟩⟩,⟨⟨Z247,(R u121 Z2112 121),Z3762,(R Z5872 u124 124)⟩,⟨(R u71 Z739 71),(R u109 Z2440 109),(R Z4781 u76 76),(R u71 Z739 71)⟩,⟨(R u71 Z1167 71),(R u62 Z2780 62),(R (R Z5192 u84 84) u124 124),(R u71 Z1167 71)⟩,⟨(R u65 Z1692 65),(R u57 Z3020 57),(R (R Z5440 u32 32) u96 96),(R u65 Z1692 65)⟩⟩,⟨⟨(R u71 Z327 71),(R Z2187 u110 110),Z3827,Z7582⟩,⟨(R u65 Z847 65),Z2507,(R Z4859 u76 76),(R u65 Z847 65)⟩,⟨(R u121 Z1271 121),(R u126 Z2818 126),Z5265,(R u121 Z1271 121)⟩,⟨Z1755,(R u62 (R u57 Z3131 57) 62),(R (R Z5616 u32 32) u96 96),Z1755⟩⟩,⟨⟨(R u65 Z422 65),Z2249,Z3874,(R u65 Z422 65)⟩,⟨Z921,Z2585,(R (R Z4985 u32 32) u96 96),Z921⟩,⟨(R Z1392 u92 92),Z2876,(R Z5310 u124 124),(R Z1392 u92 92)⟩,⟨(R u109 Z1902 109),(R Z3258 u125 125),(R (R Z5649 u32 32) u96 96),(R u109 Z1902 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2044,Z3645,Z5810⟩,⟨(R u109 Z635 109),(R u62 Z2367 62),(R Z4168 u84 84),(R u109 Z635 109)⟩,⟨Z1098,Z2741,(R (R (R Z5121 u32 32) u84 84) u96 96),Z1098⟩,⟨Z1553,(R u121 Z2962 121),(R Z5388 u124 124),Z1553⟩⟩,⟨⟨(R Z294 u66 66),(R u121 (R u109 Z2121 109) 121),Z3778,Z6299⟩,⟨(R u71 Z751 71),Z2455,(R (R Z4797 u76 76) u124 124),(R u71 Z751 71)⟩,⟨(R u71 Z1174 71),(R u62 Z2787 62),(R (R Z5236 u32 32) u96 96),(R u71 Z1174 71)⟩,⟨(R u65 Z1703 65),(R u57 Z3030 57),(R (R Z5598 u32 32) u96 96),(R u65 Z1703 65)⟩⟩,⟨⟨(R u71 Z331 71),Z2212,Z3833,(R u71 Z331 71)⟩,⟨(R u65 Z854 65),(R u121 Z2535 121),(R (R Z4874 u76 76) u124 124),(R u65 Z854 65)⟩,⟨(R u121 Z1279 121),Z2830,(R Z5275 u124 124),(R u121 Z1279 121)⟩,⟨(R u100 Z1794 100),(R (R u62 Z3194 62) u64 64),(R (R Z5622 u32 32) u96 96),(R u100 Z1794 100)⟩⟩,⟨⟨Z440,Z2258,Z3878,Z440⟩,⟨(R Z966 u84 84),Z2611,(R Z5010 u124 124),(R Z966 u84 84)⟩,⟨(R u28 Z1403 28),(R u116 Z2909 116),(R (R Z5341 u32 32) u96 96),(R u28 Z1403 28)⟩,⟨(R u109 Z1914 109),(R u126 Z3292 126),(R Z5715 u124 124),(R u109 Z1914 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u100 Z2068 100),Z3712,(R Z5852 u124 124)⟩,⟨Z678,(R Z2423 u45 45),(R (R (R Z4462 u32 32) u96 96) u124 124),Z678⟩,⟨Z1108,Z2761,(R (R (R Z5126 u32 32) u84 84) u96 96),Z1108⟩,⟨Z1592,(R u62 (R u57 Z2970 57) 62),Z5414,Z1592⟩⟩,⟨⟨(R u71 Z318 71),(R u121 (R u109 Z2128 109) 121),Z3784,Z6817⟩,⟨Z799,(R Z2478 u64 64),(R (R (R Z4829 u32 32) u76 76) u96 96),Z799⟩,⟨(R (R Z1230 u84 84) u96 96),(R u126 Z2800 126),(R (R Z5241 u32 32) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z1729,(R u121 Z3056 121),(R (R (R Z5606 u32 32) u96 96) u124 124),Z1729⟩⟩,⟨⟨(R u71 Z362 71),Z2238,Z3854,(R u71 Z362 71)⟩,⟨Z877,(R u121 Z2544 121),(R (R Z4903 u76 76) u124 124),Z877⟩,⟨(R Z1339 u94 94),Z2856,(R Z5283 u124 124),(R Z1339 u94 94)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z3232 u64 64),(R (R Z5634 u32 32) u96 96),(R u116 (R u100 Z1854 100) 116)⟩⟩,⟨⟨Z476,(R u100 Z2273 100),Z3883,Z476⟩,⟨(R u28 Z981 28),(R u116 Z2646 116),(R Z5056 u124 124),(R u28 Z981 28)⟩,⟨(R u28 Z1410 28),(R u57 Z2938 57),(R (R Z5346 u32 32) u96 96),(R u28 Z1410 28)⟩,⟨(R Z1971 u110 110),Z3333,(R Z5748 u124 124),(R Z1971 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u7 Z1992 7),Z3531,(R Z5759 u124 124)⟩,⟨Z503,(R (R (R u109 Z2344 109) u110 110) u125 125),(R Z4012 u76 76),Z503⟩,⟨Z1058,Z2665,(R (R (R Z5075 u32 32) u84 84) u96 96),Z1058⟩,⟨(R (R Z1496 u94 94) u125 125),(R u57 Z2948 57),(R (R Z5351 u32 32) u96 96),(R (R Z1496 u94 94) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z2080,Z3755,(R Z5868 u124 124)⟩,⟨(R u7 Z725 7),Z2437,(R (R (R Z4766 u76 76) u84 84) u124 124),(R u7 Z725 7)⟩,⟨(R u7 Z1143 7),Z2772,(R (R Z5176 u84 84) u124 124),(R u7 Z1143 7)⟩,⟨(R Z1604 u96 96),(R u126 (R u121 Z2998 121) 126),(R (R Z5436 u32 32) u96 96),(R Z1604 u96 96)⟩⟩,⟨⟨(R u71 Z324 71),(R Z2183 u110 110),Z3803,Z7286⟩,⟨(R u65 Z840 65),(R Z2503 u110 110),(R (R (R Z4835 u32 32) u76 76) u96 96),(R u65 Z840 65)⟩,⟨(R u121 Z1265 121),(R u126 Z2812 126),Z5261,(R u121 Z1265 121)⟩,⟨(R u100 Z1749 100),(R (R Z3092 u52 52) u64 64),(R (R Z5613 u32 32) u96 96),(R u100 Z1749 100)⟩⟩,⟨⟨(R u65 Z415 65),Z2245,Z3863,(R u65 Z415 65)⟩,⟨(R (R Z911 u66 66) u84 84),Z2560,(R (R Z4980 u32 32) u96 96),(R (R Z911 u66 66) u84 84)⟩,⟨(R Z1389 u92 92),Z2873,Z5302,(R Z1389 u92 92)⟩,⟨Z1871,Z3247,(R (R Z5643 u32 32) u96 96),Z1871⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z2018 71),Z3611,Z5796⟩,⟨(R u28 Z563 28),(R u62 Z2362 62),(R (R (R Z4140 u32 32) u84 84) u96 96),(R u28 Z563 28)⟩,⟨Z1072,(R (R u116 (R Z2714 u84 84) 116) u124 124),(R (R (R Z5117 u32 32) u84 84) u96 96),Z1072⟩,⟨(R u62 Z1510 62),(R u121 Z2956 121),Z5379,(R u62 Z1510 62)⟩⟩,⟨⟨Z267,(R u121 (R u109 Z2115 109) 121),Z3763,Z6041⟩,⟨(R u71 Z742 71),(R u109 Z2441 109),(R (R Z4782 u76 76) u124 124),(R u71 Z742 71)⟩,⟨(R u71 Z1169 71),(R u62 Z2781 62),(R (R Z5195 u32 32) u96 96),(R u71 Z1169 71)⟩,⟨(R u65 Z1694 65),(R u57 Z3021 57),(R (R (R Z5441 u32 32) u96 96) u124 124),(R u65 Z1694 65)⟩⟩,⟨⟨(R u71 Z328 71),Z2189,Z3828,Z7584⟩,⟨(R u65 Z849 65),(R u57 Z2509 57),(R Z4861 u76 76),(R u65 Z849 65)⟩,⟨(R u121 Z1274 121),Z2821,(R Z5266 u124 124),(R u121 Z1274 121)⟩,⟨(R Z1763 u66 66),(R u62 Z3182 62),(R (R Z5618 u32 32) u96 96),(R Z1763 u66 66)⟩⟩,⟨⟨(R u65 Z424 65),Z2252,Z3875,(R u65 Z424 65)⟩,⟨Z958,(R Z2586 u52 52),(R (R Z4987 u32 32) u96 96),Z958⟩,⟨(R u28 Z1397 28),(R (R Z2899 u52 52) u64 64),(R (R Z5314 u32 32) u96 96),(R u28 Z1397 28)⟩,⟨Z1903,(R Z3259 u125 125),(R (R (R Z5650 u32 32) u96 96) u124 124),Z1903⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2058,Z3663,(R Z5812 u124 124)⟩,⟨(R u109 Z641 109),(R u62 Z2368 62),(R Z4176 u84 84),(R u109 Z641 109)⟩,⟨Z1101,Z2744,(R (R (R Z5122 u32 32) u84 84) u96 96),Z1101⟩,⟨(R Z1574 u32 32),(R u121 Z2963 121),(R Z5401 u124 124),(R Z1574 u32 32)⟩⟩,⟨⟨(R Z295 u66 66),(R u121 Z2123 121),Z3780,Z6806⟩,⟨Z758,Z2459,(R (R (R Z4800 u32 32) u76 76) u96 96),Z758⟩,⟨(R u71 Z1175 71),(R u62 Z2789 62),(R (R Z5237 u32 32) u96 96),(R u71 Z1175 71)⟩,⟨(R u65 Z1704 65),(R u57 Z3032 57),(R (R Z5599 u32 32) u96 96),(R u65 Z1704 65)⟩⟩,⟨⟨(R u71 Z332 71),Z2219,Z3835,(R u71 Z332 71)⟩,⟨(R u65 Z856 65),(R u121 Z2538 121),(R (R Z4887 u76 76) u124 124),(R u65 Z856 65)⟩,⟨(R u121 Z1280 121),Z2836,Z5279,(R u121 Z1280 121)⟩,⟨(R u100 Z1799 100),(R u126 Z3200 126),(R (R (R Z5623 u32 32) u96 96) u124 124),(R u100 Z1799 100)⟩⟩,⟨⟨Z453,Z2261,Z3880,Z453⟩,⟨(R u28 Z972 28),(R Z2634 u52 52),(R Z5019 u124 124),(R u28 Z972 28)⟩,⟨(R u28 Z1404 28),(R u116 Z2916 116),(R (R Z5342 u32 32) u96 96),(R u28 Z1404 28)⟩,⟨Z1920,(R u126 Z3293 126),Z5734,Z1920⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),(R u100 Z2069 100),Z3713,Z5857⟩,⟨(R (R Z701 u94 94) u110 110),(R u109 Z2428 109),(R (R (R Z4464 u32 32) u96 96) u124 124),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1123 u94 94),(R Z2766 u125 125),(R Z5145 u84 84),(R Z1123 u94 94)⟩,⟨Z1595,(R u62 (R u57 Z2971 57) 62),(R Z5415 u124 124),Z1595⟩⟩,⟨⟨(R u71 Z319 71),Z2157,Z3786,Z6818⟩,⟨(R (R Z807 u76 76) u96 96),(R Z2480 u64 64),(R (R (R Z4831 u32 32) u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R (R Z1233 u84 84) u96 96),(R u126 Z2803 126),(R (R Z5243 u32 32) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u100 Z1739 100),(R u121 Z3057 121),(R (R Z5607 u32 32) u96 96),(R u100 Z1739 100)⟩⟩,⟨⟨(R u71 Z365 71),Z2239,Z3858,(R u71 Z365 71)⟩,⟨Z882,(R u121 Z2547 121),(R (R (R Z4908 u32 32) u84 84) u96 96),Z882⟩,⟨(R (R Z1340 u92 92) u94 94),Z2860,Z5294,(R (R Z1340 u92 92) u94 94)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z3233 u64 64),(R (R (R Z5636 u32 32) u96 96) u124 124),(R u116 (R u100 Z1856 100) 116)⟩⟩,⟨⟨Z485,(R u100 Z2279 100),Z3885,Z485⟩,⟨(R u28 Z987 28),(R u116 Z2648 116),(R (R (R Z5060 u32 32) u84 84) u96 96),(R u28 Z987 28)⟩,⟨(R u28 Z1414 28),(R u57 Z2939 57),(R (R Z5347 u32 32) u96 96),(R u28 Z1414 28)⟩,⟨(R Z1974 u110 110),Z3335,(R Z5750 u124 124),(R Z1974 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u71 Z2012 71),Z3534,(R Z5772 u124 124)⟩,⟨Z535,(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z4024 u76 76),Z535⟩,⟨Z1060,(R u116 (R u100 Z2695 100) 116),(R (R (R Z5089 u32 32) u84 84) u96 96),Z1060⟩,⟨(R (R Z1497 u94 94) u125 125),(R u121 Z2949 121),Z5363,(R (R Z1497 u94 94) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z2083,Z3756,(R Z5869 u124 124)⟩,⟨(R u71 Z733 71),(R u109 Z2438 109),(R (R (R Z4771 u32 32) u76 76) u96 96),(R u71 Z733 71)⟩,⟨(R u71 Z1158 71),(R u62 Z2774 62),(R (R Z5185 u84 84) u124 124),(R u71 Z1158 71)⟩,⟨(R u1 Z1672 1),Z3018,(R (R Z5437 u32 32) u96 96),(R u1 Z1672 1)⟩⟩,⟨⟨(R u71 Z325 71),(R Z2185 u110 110),Z3823,Z7443⟩,⟨(R u65 Z843 65),(R Z2504 u110 110),(R (R (R (R Z4836 u32 32) u76 76) u96 96) u124 124),(R u65 Z843 65)⟩,⟨(R u121 Z1268 121),(R u126 Z2813 126),Z5262,(R u121 Z1268 121)⟩,⟨(R u100 Z1750 100),(R u62 (R u57 Z3125 57) 62),(R (R Z5614 u32 32) u96 96),(R u100 Z1750 100)⟩⟩,⟨⟨(R u65 Z418 65),Z2246,Z3868,(R u65 Z418 65)⟩,⟨(R (R Z913 u66 66) u84 84),(R Z2581 u52 52),(R (R Z4981 u32 32) u96 96),(R (R Z913 u66 66) u84 84)⟩,⟨(R Z1390 u92 92),Z2874,Z5307,(R Z1390 u92 92)⟩,⟨(R Z1893 u45 45),Z3256,(R (R (R Z5645 u32 32) u96 96) u124 124),(R Z1893 u45 45)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z2019 71),Z3620,(R Z5800 u124 124)⟩,⟨Z631,(R u62 Z2364 62),(R Z4148 u84 84),Z631⟩,⟨Z1074,Z2735,(R (R (R Z5118 u32 32) u84 84) u96 96),Z1074⟩,⟨(R u62 Z1518 62),(R u121 Z2957 121),(R Z5380 u124 124),(R u62 Z1518 62)⟩⟩,⟨⟨Z288,(R u121 Z2117 121),Z3775,Z6043⟩,⟨(R u71 Z746 71),(R u109 Z2443 109),(R (R (R Z4786 u32 32) u76 76) u96 96),(R u71 Z746 71)⟩,⟨(R u71 Z1171 71),(R u62 Z2783 62),(R (R Z5209 u32 32) u96 96),(R u71 Z1171 71)⟩,⟨(R u65 Z1695 65),(R u57 Z3022 57),(R (R (R Z5519 u32 32) u96 96) u124 124),(R u65 Z1695 65)⟩⟩,⟨⟨(R u71 Z329 71),Z2190,Z3829,Z7587⟩,⟨(R u65 Z851 65),(R u57 Z2512 57),(R (R Z4866 u76 76) u124 124),(R u65 Z851 65)⟩,⟨(R u121 Z1276 121),Z2826,Z5268,(R u121 Z1276 121)⟩,⟨(R Z1787 u36 36),(R u62 Z3191 62),(R (R Z5620 u32 32) u96 96),(R Z1787 u36 36)⟩⟩,⟨⟨(R u65 Z428 65),Z2254,Z3876,(R u65 Z428 65)⟩,⟨Z961,Z2593,(R (R Z4988 u32 32) u96 96),Z961⟩,⟨(R u28 Z1398 28),(R (R Z2900 u52 52) u64 64),Z5318,(R u28 Z1398 28)⟩,⟨(R u109 Z1905 109),(R Z3260 u125 125),(R (R Z5651 u32 32) u96 96),(R u109 Z1905 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u100 Z2061 100),Z3708,(R Z5845 u124 124)⟩,⟨(R u109 Z644 109),Z2401,(R (R Z4262 u32 32) u96 96),(R u109 Z644 109)⟩,⟨Z1102,Z2757,(R (R (R Z5123 u32 32) u84 84) u96 96),Z1102⟩,⟨Z1590,(R (R u121 Z2964 121) u125 125),(R Z5410 u124 124),Z1590⟩⟩,⟨⟨(R Z296 u66 66),(R u121 Z2125 121),Z3782,Z6812⟩,⟨Z771,(R Z2475 u64 64),(R (R (R Z4827 u32 32) u76 76) u96 96),Z771⟩,⟨Z1189,(R u62 Z2790 62),(R (R Z5238 u32 32) u96 96),Z1189⟩,⟨Z1706,(R u57 Z3034 57),(R (R Z5601 u32 32) u96 96),Z1706⟩⟩,⟨⟨(R u71 Z333 71),Z2221,Z3837,(R u71 Z333 71)⟩,⟨Z859,(R u121 Z2541 121),(R (R Z4896 u76 76) u124 124),Z859⟩,⟨(R (R Z1336 u92 92) u94 94),Z2852,Z5280,(R (R Z1336 u92 92) u94 94)⟩,⟨Z1817,(R u126 Z3201 126),(R (R Z5624 u32 32) u96 96),Z1817⟩⟩,⟨⟨Z472,Z2269,Z3881,Z472⟩,⟨(R u28 Z975 28),(R Z2635 u52 52),(R Z5040 u124 124),(R u28 Z975 28)⟩,⟨(R u28 Z1408 28),(R u116 Z2917 116),(R (R Z5343 u32 32) u96 96),(R u28 Z1408 28)⟩,⟨Z1926,(R u126 Z3304 126),Z5739,Z1926⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z2071,Z3719,(R Z5858 u124 124)⟩,⟨(R (R Z702 u94 94) u110 110),(R u109 Z2430 109),(R (R (R Z4738 u32 32) u76 76) u96 96),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1126 u94 94),(R Z2767 u125 125),(R (R Z5146 u84 84) u124 124),(R Z1126 u94 94)⟩,⟨Z1597,(R u62 (R u57 Z2972 57) 62),(R (R Z5432 u32 32) u96 96),Z1597⟩⟩,⟨⟨(R u71 Z320 71),Z2159,Z3787,Z6833⟩,⟨(R (R Z809 u76 76) u96 96),Z2486,(R (R (R Z4832 u32 32) u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R (R Z1234 u84 84) u96 96),(R u126 Z2806 126),(R (R Z5244 u32 32) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u100 Z1740 100),(R u121 Z3058 121),(R (R Z5608 u32 32) u96 96),(R u100 Z1740 100)⟩⟩,⟨⟨(R u71 Z368 71),Z2241,Z3859,(R u71 Z368 71)⟩,⟨Z895,(R u121 Z2548 121),(R (R Z4919 u84 84) u124 124),Z895⟩,⟨Z1378,Z2868,Z5299,Z1378⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z3234 u64 64),(R (R Z5637 u32 32) u96 96),(R u116 (R u100 Z1861 100) 116)⟩⟩,⟨⟨(R (R Z488 u66 66) u76 76),(R (R Z2291 u76 76) u124 124),(R (R (R Z3998 u32 32) u76 76) u96 96),(R (R Z488 u66 66) u76 76)⟩,⟨Z1023,(R u116 Z2649 116),(R Z5062 u84 84),Z1023⟩,⟨Z1449,(R u57 Z2940 57),(R (R Z5348 u32 32) u96 96),Z1449⟩,⟨(R Z1975 u110 110),Z3341,(R Z5752 u124 124),(R Z1975 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u71 Z2013 71),Z3609,Z5778⟩,⟨(R Z541 u76 76),(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z4028 u76 76),(R Z541 u76 76)⟩,⟨Z1067,(R u116 (R u100 Z2698 100) 116),(R Z5114 u84 84),Z1067⟩,⟨(R (R Z1498 u94 94) u125 125),(R u121 Z2953 121),(R Z5371 u124 124),(R (R Z1498 u94 94) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u57 Z2086 57),Z3759,(R Z5871 u124 124)⟩,⟨(R u71 Z736 71),(R u109 Z2439 109),(R Z4774 u76 76),(R u71 Z736 71)⟩,⟨(R u71 Z1161 71),(R u62 Z2777 62),(R Z5189 u84 84),(R u71 Z1161 71)⟩,⟨(R u1 Z1677 1),(R u57 Z3019 57),(R (R Z5439 u32 32) u96 96),(R u1 Z1677 1)⟩⟩,⟨⟨(R u71 Z326 71),Z2186,Z3826,Z7567⟩,⟨(R u65 Z845 65),(R Z2506 u110 110),(R (R (R Z4837 u32 32) u76 76) u96 96),(R u65 Z845 65)⟩,⟨(R u121 Z1270 121),(R u126 Z2815 126),Z5264,(R u121 Z1270 121)⟩,⟨(R u100 Z1752 100),(R u62 (R u57 Z3129 57) 62),(R (R (R Z5615 u32 32) u96 96) u124 124),(R u100 Z1752 100)⟩⟩,⟨⟨(R u65 Z421 65),Z2248,Z3873,(R u65 Z421 65)⟩,⟨(R (R Z914 u66 66) u84 84),(R Z2582 u52 52),(R (R Z4982 u32 32) u96 96),(R (R Z914 u66 66) u84 84)⟩,⟨(R Z1391 u92 92),Z2875,(R Z5308 u124 124),(R Z1391 u92 92)⟩,⟨(R u109 Z1899 109),Z3257,(R (R (R Z5648 u32 32) u96 96) u124 124),(R u109 Z1899 109)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u71 Z2023 71),Z3644,(R Z5809 u124 124)⟩,⟨(R u109 Z632 109),(R u62 Z2365 62),(R Z4152 u84 84),(R u109 Z632 109)⟩,⟨Z1081,Z2740,(R (R (R Z5120 u32 32) u84 84) u96 96),Z1081⟩,⟨(R u62 Z1520 62),(R u121 Z2961 121),Z5381,(R u62 Z1520 62)⟩⟩,⟨⟨Z293,(R u121 Z2119 121),Z3776,Z6059⟩,⟨(R u71 Z748 71),Z2452,(R Z4790 u76 76),(R u71 Z748 71)⟩,⟨(R u71 Z1172 71),(R u62 Z2786 62),(R (R Z5222 u32 32) u96 96),(R u71 Z1172 71)⟩,⟨(R u65 Z1698 65),(R u57 Z3029 57),(R Z5586 u124 124),(R u65 Z1698 65)⟩⟩,⟨⟨(R u71 Z330 71),Z2194,Z3830,Z7729⟩,⟨(R u65 Z853 65),(R u57 Z2518 57),(R Z4869 u76 76),(R u65 Z853 65)⟩,⟨(R u121 Z1277 121),Z2827,Z5271,(R u121 Z1277 121)⟩,⟨(R u100 Z1792 100),(R u62 Z3193 62),(R (R Z5621 u32 32) u96 96),(R u100 Z1792 100)⟩⟩,⟨⟨(R u65 Z431 65),Z2255,Z3877,(R u65 Z431 65)⟩,⟨(R Z964 u84 84),(R u116 Z2599 116),(R (R (R Z4989 u32 32) u96 96) u124 124),(R Z964 u84 84)⟩,⟨(R u28 Z1402 28),(R u116 Z2905 116),(R Z5325 u124 124),(R u28 Z1402 28)⟩,⟨(R u109 Z1908 109),(R Z3263 u125 125),(R (R (R Z5652 u32 32) u96 96) u124 124),(R u109 Z1908 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u100 Z2067 100),Z3710,(R Z5848 u124 124)⟩,⟨Z646,Z2407,(R (R Z4264 u32 32) u96 96),Z646⟩,⟨Z1103,Z2758,(R (R (R (R Z5125 u32 32) u84 84) u96 96) u124 124),Z1103⟩,⟨Z1591,(R u62 (R u57 Z2966 57) 62),(R Z5413 u124 124),Z1591⟩⟩,⟨⟨(R Z298 u66 66),(R u121 (R u109 Z2126 109) 121),Z3783,Z6814⟩,⟨Z788,(R Z2477 u64 64),(R (R (R Z4828 u32 32) u76 76) u96 96),Z788⟩,⟨Z1195,(R u62 Z2792 62),(R (R Z5240 u32 32) u96 96),Z1195⟩,⟨Z1712,(R u121 Z3055 121),(R (R Z5603 u32 32) u96 96),Z1712⟩⟩,⟨⟨(R u71 Z361 71),Z2236,Z3839,(R u71 Z361 71)⟩,⟨Z864,(R u121 Z2542 121),(R (R Z4899 u76 76) u124 124),Z864⟩,⟨(R (R Z1337 u92 92) u94 94),Z2854,Z5282,(R (R Z1337 u92 92) u94 94)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R (R Z5632 u32 32) u96 96),(R u116 (R u100 Z1852 100) 116)⟩⟩,⟨⟨Z473,(R u100 Z2270 100),Z3882,Z473⟩,⟨(R u28 Z978 28),(R u116 Z2643 116),(R Z5049 u124 124),(R u28 Z978 28)⟩,⟨(R u28 Z1409 28),(R u116 Z2921 116),(R (R Z5345 u32 32) u96 96),(R u28 Z1409 28)⟩,⟨Z1957,(R (R Z3315 u96 96) u124 124),Z5747,Z1957⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R u100 Z2073 100),Z3752,(R Z5864 u124 124)⟩,⟨(R (R Z703 u94 94) u110 110),Z2433,(R (R Z4749 u76 76) u124 124),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1127 u94 94),(R Z2769 u125 125),(R (R Z5155 u84 84) u124 124),(R Z1127 u94 94)⟩,⟨Z1598,(R u126 (R u121 Z2996 121) 126),(R (R Z5433 u32 32) u96 96),Z1598⟩⟩,⟨⟨(R u71 Z321 71),Z2162,Z3789,Z6835⟩,⟨(R (R Z810 u76 76) u96 96),Z2499,(R (R (R Z4833 u32 32) u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1235,(R u126 Z2807 126),(R (R (R Z5245 u32 32) u96 96) u124 124),Z1235⟩,⟨(R u100 Z1741 100),(R u121 Z3059 121),(R (R Z5610 u32 32) u96 96),(R u100 Z1741 100)⟩⟩,⟨⟨(R u71 Z369 71),Z2242,Z3861,(R u71 Z369 71)⟩,⟨Z899,(R u121 Z2550 121),(R (R Z4924 u32 32) u96 96),Z899⟩,⟨Z1381,Z2869,Z5300,Z1381⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z3235 u64 64),(R (R Z5639 u32 32) u96 96),(R u116 (R u100 Z1864 100) 116)⟩⟩,⟨⟨(R (R Z490 u66 66) u76 76),(R u109 Z2339 109),(R (R (R Z4000 u32 32) u76 76) u96 96),(R (R Z490 u66 66) u76 76)⟩,⟨Z1032,Z2652,(R Z5070 u84 84),Z1032⟩,⟨Z1458,(R u57 Z2942 57),(R (R Z5349 u32 32) u96 96),Z1458⟩,⟨(R Z1976 u110 110),Z3456,Z5754,(R Z1976 u110 110)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12180 ok12180)
