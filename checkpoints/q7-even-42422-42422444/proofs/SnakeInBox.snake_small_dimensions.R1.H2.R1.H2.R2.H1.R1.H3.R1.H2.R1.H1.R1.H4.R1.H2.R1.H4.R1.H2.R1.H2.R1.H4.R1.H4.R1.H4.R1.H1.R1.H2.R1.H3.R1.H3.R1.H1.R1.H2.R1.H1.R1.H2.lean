import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s15608 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9150611993433217990732) (lf 286725) (lf 286725)) (lf 1482915) (lf 16175177963) (lf 8412471988117571960860)) (node (node (lf 1302673) (lf 9150621011627589025888) (lf 1302673) (lf 1302673)) (lf 125907840311491) (lf 141304358887615) (lf 8633895973994342301736)) (node (node (lf 972865490711134356) (lf 7010555464011580047382) (lf 972865490711134356) (lf 972865490711134356)) (lf 119311307415701) (lf 3539315) (lf 8412634130898297126964)) (node (lf 99517413499013) (lf 123710025162959) (lf 9150341748868272947224) (lf 8486466144289054965814))) (node (node (node (lf 10000343173) (lf 8855446078252865290324) (lf 10000343173) (lf 10000343173)) (lf 3691421721) (lf 132507192090855) (lf 7822239228152575868956)) (node (node (lf 1812127763) (lf 5534689829625983565832) (lf 1812127763) (lf 1812127763)) (lf 14430036163) (lf 3178761) (lf 8412724196293774934056)) (node (node (lf 86321998758028) (lf 7969849211738563002400) (lf 86321998758028) (lf 86321998758028)) (lf 999917878962077846) (lf 810731504870522904) (lf 8486466143189543338036)) (node (lf 1035920284480454790) (lf 123710025179297) (lf 9371756720948718764056) (lf 8855464076158700388406))) (node (node (node (lf 1368199) (lf 1026938369496268886) (lf 1368199) (lf 1368199)) (lf 172627486793770) (lf 1657386792259289136) (lf 8265096193911231774748)) (node (node (lf 99516339626117) (lf 8781505937789120135176) (lf 99516339626117) (lf 99516339626117)) (lf 1663051) (lf 3522875) (lf 9150395803058917769260)) (node (node (lf 6509830173) (lf 7969786166841337839658) (lf 6509830173) (lf 6509830173)) (lf 15101272279) (lf 963870384875814966) (lf 8486529193584326639668)) (node (lf 102266125508770) (lf 15839568068) (lf 9150503878454858579992) (lf 9371900854828492554298))) (node (node (node (lf 81000833945388945089052676) (lf 1053965465221333082) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 175926021586976) (lf 7986798647) (lf 7896017203845363302440)) (node (node (lf 7896026205551422750854) (lf 972854492306014220) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 129756131000460) (lf 3375461) (lf 1080958476085837868)) (node (node (lf 11476983971) (lf 8781623061066245931070) (lf 11476983971) (lf 11476983971)) (lf 794715) (lf 139647037456474) (lf 9371783759039157452854)) (node (lf 4228243495) (lf 66527500755045) (lf 8412724187497681911832) (lf 9371900864724097204300)))) (node (node (node (node (lf 1204357) (lf 963886874530332756) (lf 1204357) (lf 1204357)) (lf 1499283) (lf 16175177957) (lf 6715425576528734748700)) (node (node (lf 1695903) (lf 9150666047623862812768) (lf 1695903) (lf 1695903)) (lf 13758931077) (lf 140754602934462) (lf 8265060171711282511912)) (node (node (lf 1269787) (lf 8191210135125922136086) (lf 1269787) (lf 1269787)) (lf 118761551593620) (lf 3449251) (lf 7896161325630509187124)) (node (lf 8412526040113757855906) (lf 140202833862815) (lf 9371720692151699734552) (lf 9371909859828724056118))) (node (node (node (lf 11074117765) (lf 8855464092651374805076) (lf 11074117765) (lf 11074117765)) (lf 991287) (lf 140203773485287) (lf 8412535038512355262492)) (node (node (lf 10403111059) (lf 7010438362724686807048) (lf 10403111059) (lf 10403111059)) (lf 15503909063) (lf 3244301) (lf 8855464068462118993960)) (node (node (lf 10805829787) (lf 8191327234213792120864) (lf 10805829787) (lf 10805829787)) (lf 48934106603545) (lf 1008889888475185176) (lf 1026919677798596660)) (node (lf 57727112241161) (lf 140752589668512) (lf 7896026202248525037592) (lf 8855473083357955145782))) (node (node (node (lf 9740061023700435124228) (lf 1117010363385856086) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4228341815) (lf 132507124990128) (lf 1026906483659063324)) (node (node (lf 7822122132367603810436) (lf 7010501415318493364236) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 129206509461699) (lf 3227973) (lf 9371765739143089799212)) (node (node (lf 123705863954585) (lf 8781650071668893925418) (lf 123705863954585) (lf 123705863954585)) (lf 14564384921) (lf 1144014369970962486) (lf 8855473082258443518004)) (node (lf 26941055131685) (lf 129757741613220) (lf 8412670144302153367576) (lf 9150611983537613340730))) (node (node (node (lf 112711552868493) (lf 1117018059967332442) (lf 112711552868493) (lf 112711552868493)) (lf 13356277955) (lf 17181909208) (lf 8486313014205142695976)) (node (node (lf 2214797335) (lf 8781505944386189901844) (lf 2214797335) (lf 2214797335)) (lf 14966972619) (lf 3359079) (lf 819754094268170292)) (node (node (lf 55528357437477) (lf 999907975236288582) (lf 55528357437477) (lf 55528357437477)) (lf 794709) (lf 6641530511643681980440) (lf 8412634131997808754742)) (node (lf 7583703085) (lf 66527500754985) (lf 8486529178191163850776) (lf 1035940071327088716)))) (node (node (node (node (lf 1597587) (lf 1035944469373599828) (lf 1597587) (lf 1597587)) (lf 12148048020) (lf 15906676909) (lf 8264952078723155656732)) (node (node (lf 5435957257) (lf 9150639028225121796196) (lf 5435957257) (lf 5435957257)) (lf 125908377247941) (lf 17249067233) (lf 8412670153098246389800)) (node (node (lf 102265051635858) (lf 972859989864153110) (lf 102265051635858) (lf 102265051635858)) (lf 48934106488855) (lf 3219847) (lf 8486457135990288580660)) (node (lf 8412526040113757855876) (lf 1008928926440472734) (lf 7896017195049270280216) (lf 1080963973643976758))) (node (node (node (lf 13221798021) (lf 9150621005030519259220) (lf 13221798021) (lf 13221798021)) (lf 434201) (lf 1080995317913796814) (lf 7527109337371195686940)) (node (node (lf 99516339626131) (lf 6125039683181291503624) (lf 99516339626131) (lf 99516339626131)) (lf 14564253833) (lf 3195163) (lf 8855491090059883266088)) (node (node (lf 10671579287) (lf 765702103586127908) (lf 10671579287) (lf 10671579287)) (lf 66526963769429) (lf 819740903148535836) (lf 1116991671688183860)) (node (lf 96768366002340) (lf 7181492323) (lf 8486322012608304431128) (lf 9150639002936354357302))) (node (node (node (lf 11342585993) (lf 9150593984532266614870) (lf 11342585993) (lf 11342585993)) (lf 140200551833759) (lf 8523817079) (lf 8486529180390187106332)) (node (node (lf 47832447000599) (lf 765688909446594572) (lf 47832447000599) (lf 47832447000599)) (lf 44535388921925) (lf 3244363) (lf 954857685043019820)) (node (node (lf 123705863905425) (lf 882809987549134910) (lf 123705863905425) (lf 123705863905425)) (lf 16711885013) (lf 1035944471588290644) (lf 7527109351664846848054)) (node (lf 1351106279510458404) (lf 108203214782563847118798918) (lf 8265105198911463276568) (lf 8855491099955487916090))) (node (node (node (lf 112711552966797) (lf 1117024657037197402) (lf 112711552966797) (lf 112711552966797)) (lf 1613893) (lf 17181909208) (lf 9371756729744811786280)) (node (node (lf 2214797333) (lf 7010483406417541988374) (lf 2214797333) (lf 2214797333)) (lf 16040845519) (lf 3441003) (lf 8633895980591412068404)) (node (node (lf 125905424130211) (lf 1071975465952804952) (lf 125905424130211) (lf 125905424130211)) (lf 696349) (lf 8855139800492854706200) (lf 954863182601158710)) (node (lf 132503030800529) (lf 66528037642281) (lf 9150638986443679940632) (lf 1144026463994593356)))) (node (node (node (node (lf 1409359877) (lf 1144030862041104468) (lf 1409359877) (lf 1409359877)) (lf 3691307031) (lf 62129856929895) (lf 8855247889082935050268)) (node (node (lf 10805715081) (lf 9372063008604333998182) (lf 10805715081) (lf 10805715081)) (lf 8412670172895966150788) (lf 1157564758855909600) (lf 1008898681950912552)) (node (node (lf 86322065875085) (lf 7969732118148251156512) (lf 86322065875085) (lf 86322065875085)) (lf 122609976533143) (lf 3408255) (lf 9371900851529957670964)) (node (lf 100616656707747) (lf 1843297) (lf 8486313005409049673752) (lf 8634085132875273601078))) (node (node (node (lf 319495) (lf 9371999948313946046548) (lf 319495) (lf 319495)) (lf 335897) (lf 62129856716849) (lf 8265060165114212745244)) (node (node (lf 117108525703317) (lf 8191075019440519381000) (lf 117108525703317) (lf 117108525703317)) (lf 13289160840) (lf 3391789) (lf 9372062974519473537064)) (node (node (lf 14966579351) (lf 8191210143922015158310) (lf 14966579351) (lf 14966579351)) (lf 123709622509781) (lf 963869285364187188) (lf 8634085131775761973300)) (node (lf 96768365985928) (lf 1603338648727339076) (lf 9371765728147973521432) (lf 918836584605384762))) (node (node (node (lf 221195) (lf 9371981935014948159574) (lf 221195) (lf 221195)) (lf 139650796011678) (lf 8523800679) (lf 6641602578033813061672)) (node (node (lf 118209782161559) (lf 8191210129628363997196) (lf 118209782161559) (lf 118209782161559)) (lf 129756131049668) (lf 3211615) (lf 9371900847131911159852)) (node (node (lf 1008894837821472912) (lf 909831585313407038) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 15101272217) (lf 1008923973335646294) (lf 8412553067204515938358)) (node (lf 1062946280693907620) (lf 15973802150) (lf 1053925882802683928) (lf 8412670172889455689804))) (node (node (node (lf 253969) (lf 9150612004428334268512) (lf 253969) (lf 253969)) (lf 13758931139) (lf 1720444884563640414) (lf 819747497198403624)) (node (node (lf 5972893705) (lf 720658410730946582) (lf 5972893705) (lf 5972893705)) (lf 6107619411) (lf 3457393) (lf 8264979113515059462196)) (node (lf 125905692598437) (lf 69825498701915) (lf 7822176175558769311768) (lf 8855392018564662329398)) (node (lf 131953275011216) (lf 131407411765419) (lf 6715371533333206204444) (lf 9150593979034708475980))))) (node (node (node (node (node (lf 548869) (lf 8855473095452583051340) (lf 548869) (lf 548869)) (lf 1482899) (lf 15906726117) (lf 9150341751067296202780)) (node (node (lf 1695889) (lf 9371981940512506298464) (lf 1695889) (lf 1695889)) (lf 125908377182403) (lf 140203773386943) (lf 8855256902879259574312)) (node (node (lf 972861642219094152) (lf 7305766419586253045782) (lf 972861642219094152) (lf 972861642219094152)) (lf 14497259716) (lf 3252619) (lf 8486421107193269551156)) (node (lf 125906229502117) (lf 140202833862871) (lf 774702704831594520) (lf 8634040096878999814198))) (node (node (node (lf 11074084997) (lf 9150593983432754987092) (lf 11074084997) (lf 11074084997)) (lf 8120623157) (lf 140203907735783) (lf 7896026204447548293148)) (node (node (lf 10134659219) (lf 5903624711100845686792) (lf 10134659219) (lf 10134659219)) (lf 15503777987) (lf 3227913) (lf 8486511172588747358248)) (node (node (lf 87971467526284) (lf 8191210140623480274976) (lf 87971467526284) (lf 87971467526284)) (lf 1777753) (lf 819738704125280280) (lf 8855401024664405458996)) (node (lf 1035927981061849222) (lf 140752589668568) (lf 6863008534118911098904) (lf 9150611981338590085174))) (node (node (node (lf 1630343) (lf 1035945568885227606) (lf 1630343) (lf 1630343)) (lf 172627486793754) (lf 132507192107185) (lf 8412670146501176623132)) (node (node (lf 117108525670533) (lf 8191246156226359771144) (lf 117108525670533) (lf 117108525670533)) (lf 99739700883462732043010058) (lf 3522881) (lf 6863008545114027376684)) (node (node (lf 6509830169) (lf 792726999885283370) (lf 6509830169) (lf 6509830169)) (lf 136904298930391) (lf 1008906381149601846) (lf 8855464075059188760628)) (node (lf 1053944578930204834) (lf 15839568036) (lf 7896161310237346398232) (lf 9371909862027747311674))) (node (node (node (lf 81000834017446539126980612) (lf 1080987063388209242) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 4765294659) (lf 7986667575) (lf 810740297943646248)) (node (node (lf 1253401) (lf 5903633724897170210836) (lf 1253401) (lf 1253401)) (lf 5436465227) (lf 3391845) (lf 9150611975841031946284)) (node (node (lf 1368227) (lf 999903577860980798) (lf 1368227) (lf 1368227)) (lf 745557) (lf 1035951068658057312) (lf 7822338321638029361206)) (node (lf 7449468967) (lf 57731273498665) (lf 8855446045267516456984) (lf 963882476483821644)))) (node (node (node (node (lf 1335429) (lf 8265105231896812109908) (lf 1335429) (lf 1335429)) (lf 1532067) (lf 16175177933) (lf 7527082315773431414812)) (node (node (lf 113260302041222) (lf 9372026976508780085344) (lf 113260302041222) (lf 113260302041222)) (lf 15369674949) (lf 1153061708313116862) (lf 9150503887250951602216)) (node (node (lf 85232590831888008332066826) (lf 855766399552307222) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1761367) (lf 3473785) (lf 954862083089530932)) (node (lf 8412490009117514285188) (lf 140202699579599) (lf 6715425574329711493144) (lf 1008906378532306998))) (node (node (node (lf 13221601413) (lf 9150611997831264501844) (lf 13221601413) (lf 13221601413)) (lf 8120623145) (lf 131407411994831) (lf 8633895967397272535068)) (node (node (lf 1269907) (lf 7969669054559328321544) (lf 1269907) (lf 1269907)) (lf 127008023044291) (lf 3162391) (lf 9150611973642008690728)) (node (node (lf 10805829783) (lf 972865487422292000) (lf 10805829783) (lf 10805829783)) (lf 66526963769431) (lf 1116976279532273688) (lf 1035926877187555380)) (node (lf 92919941079177) (lf 140752589619360) (lf 819738701105381400) (lf 9150620988537844842550))) (node (node (node (lf 11342520453) (lf 8412724221582542372950) (lf 11342520453) (lf 11342520453)) (lf 8523341883) (lf 140753663541424) (lf 1116978477548650524)) (node (node (lf 7822230218758660702340) (lf 7969732107153134878732) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 113263389532354) (lf 3162439) (lf 7822257251347178405932)) (node (node (lf 88521223381137) (lf 7231979457584931782704) (lf 88521223381137) (lf 88521223381137)) (lf 15101272277) (lf 1117004866834595916) (lf 9150639001836842729524)) (node (lf 26941055131661) (lf 1892455) (lf 8486457120597125791768) (lf 9371972912422530613306))) (node (node (node (lf 95118293049477) (lf 1144039658134208602) (lf 95118293049477) (lf 95118293049477)) (lf 13624713411) (lf 2097401) (lf 8633886966795087544360)) (node (node (lf 1677910025) (lf 8191246162823429537812) (lf 1677910025) (lf 1677910025)) (lf 16040714443) (lf 3408231) (lf 8264961099116549947444)) (node (node (lf 55528894341157) (lf 8191327255104513048646) (lf 55528894341157) (lf 55528894341157)) (lf 794701) (lf 6715317487938654404632) (lf 8633995060882726027318)) (node (lf 7583703081) (lf 66528037642341) (lf 8855464059666025971736) (lf 1053954470105006156)))) (node (node (node (node (lf 1597603) (lf 1053958868151517268) (lf 1597603) (lf 1597603)) (lf 1499191) (lf 15906480301) (lf 8412526031313100505116)) (node (node (lf 9731940489) (lf 9150666049822886068324) (lf 9731940489) (lf 9731940489)) (lf 117111747289221) (lf 17249018097) (lf 8486457129393218813992)) (node (node (lf 102265185853586) (lf 1071939182069088278) (lf 102265185853586) (lf 102265185853586)) (lf 52232641372183) (lf 3416479) (lf 8634031088580233429044)) (node (lf 1368103) (lf 1144037465621446814) (lf 810731501850624024) (lf 1116992771199811638))) (node (node (node (lf 7231862348606289805445) (lf 9371981933915436531796) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 991285) (lf 1144046262788374734) (lf 837755298638151708)) (node (node (lf 117110136283283) (lf 7010483398720960593928) (lf 117110136283283) (lf 117110136283283)) (lf 14564237449) (lf 3162407) (lf 9150638995239772962856)) (node (node (lf 12819095707) (lf 7010555471708161441828) (lf 12819095707) (lf 12819095707)) (lf 53332287332377) (lf 1116978478555529244) (lf 1144013269855060020)) (node (lf 792726454291169416) (lf 1876069) (lf 8633895965198249279512) (lf 9371999931821271629878))) (node (node (node (lf 11342651529) (lf 8486529212276024311894) (lf 11342651529) (lf 11342651529)) (lf 105015844192414) (lf 8121147495) (lf 8855464061865049227292)) (node (node (lf 84022336846697872777953286) (lf 7010555458514021908492) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 44535388921869) (lf 3375445) (lf 8265096202707324796972)) (node (node (lf 725166411895472272) (lf 8781532989073698357310) (lf 725166411895472272) (lf 725166411895472272)) (lf 14564368537) (lf 1117009264881107028) (lf 7822257256844736544822)) (node (lf 1351106279510409228) (lf 108203214782563847118798886) (lf 9150548914451132366872) (lf 9372062984415078187066))) (node (node (node (lf 774704907479523460) (lf 1144046255204073562) (lf 774704907479523460) (lf 774704907479523460)) (lf 55531042086981) (lf 2105581) (lf 7527091329569755938856)) (node (node (lf 1677893641) (lf 7305631311597431685142) (lf 1677893641) (lf 1677893641)) (lf 62128917192781) (lf 3457387) (lf 8855256909476329340980)) (node (node (lf 125906229436579) (lf 1071978764487688286) (lf 125906229436579) (lf 125906229436579)) (lf 630813) (lf 9150287705672744402968) (lf 8265096208204882935862)) (node (lf 97318323159184) (lf 1630363545429098570) (lf 9371999915328597213208) (lf 8412724216084984234060)))) (node (node (node (node (lf 4630618117) (lf 8412724220483030745172) (lf 4630618117) (lf 4630618117)) (lf 34638307581975) (lf 69826572574827) (lf 9150395794262824747036)) (node (node (lf 11879456905) (lf 9150666053121420951658) (lf 11879456905) (lf 11879456905)) (lf 1630279) (lf 3187075) (lf 1026913080728829992)) (node (node (lf 88521223348365) (lf 7010555469509138186272) (lf 88521223348365) (lf 88521223348365)) (lf 122060287959238) (lf 3473791) (lf 963869282344288308)) (node (lf 127005875314855) (lf 6510223393) (lf 8633886957998994522136) (lf 8855446061760190873654))) (node (node (node (lf 581639) (lf 9150666041026793046100) (lf 581639) (lf 581639)) (lf 991273) (lf 62129454063665) (lf 8412634117704157593628)) (node (node (lf 99516071190661) (lf 720650714149552136) (lf 99516071190661) (lf 99516071190661)) (lf 118760544960648) (lf 3522861) (lf 7822230229749414133804)) (node (node (lf 14966841503) (lf 7969885243834116915238) (lf 14966841503) (lf 14966841503)) (lf 14564384981) (lf 1008905281637974068) (lf 8855446060660679245876)) (node (lf 58827831877675) (lf 1603338648727339044) (lf 9150422813661565763608) (lf 954865381624414266))) (node (node (node (lf 614411) (lf 9372026971011221946454) (lf 614411) (lf 614411)) (lf 516145) (lf 8523800663) (lf 6715425583125804515368)) (node (node (lf 6715326495144419672198) (lf 855760901994168332) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 112713499443340) (lf 3375457) (lf 963864884297777196)) (node (node (lf 1008894837687255184) (lf 104460584615998) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 136904298930329) (lf 1035945571099918422) (lf 8486340043499488362550)) (node (lf 1062946280693907596) (lf 15503769766) (lf 1080947480969560088) (lf 8486457149184428113996))) (node (node (node (lf 385041) (lf 9371972933313251541088) (lf 385041) (lf 385041)) (lf 14295802051) (lf 1720444884563640382) (lf 8264961092519480180776)) (node (node (lf 88520954912905) (lf 8781370837496880168982) (lf 88520954912905) (lf 88520954912905)) (lf 5704933445) (lf 3482023) (lf 7822338320538517733428)) (node (lf 99517145063557) (lf 69825498701911) (lf 8264898033328603856920) (lf 9150539923744552026166)) (node (lf 131953274978448) (lf 130857723322570) (lf 7527028272577902870556) (lf 9371954907919625748556))))) (node (node (node (node (node (lf 548899) (lf 9150621000632472748108) (lf 548899) (lf 548899)) (lf 1532087) (lf 15906726093) (lf 8486276978811053899804)) (node (node (lf 1302663) (lf 8855491120846208843872) (lf 1302663) (lf 1302663)) (lf 14295867589) (lf 140754603065566) (lf 9150404808059149271080)) (node (node (lf 972865490711134344) (lf 855766397941694486) (lf 972865490711134344) (lf 972865490711134344)) (lf 14497259668) (lf 3375481) (lf 8855355988668131672116)) (node (lf 125906229436549) (lf 123710025162911) (lf 8264916047727113371672) (lf 8855401025763917086774))) (node (node (node (lf 13221568645) (lf 9371954912317672259668) (lf 13221568645) (lf 13221568645)) (lf 450601) (lf 132507192058063) (lf 819740900128636956)) (node (node (lf 10403094675) (lf 7969660047360073564168) (lf 10403094675) (lf 10403094675)) (lf 14430101703) (lf 3260681) (lf 9150593959243499175976)) (node (node (lf 2080595991) (lf 8781505950983259668512) (lf 2080595991) (lf 2080595991)) (lf 53332287348821) (lf 954846692946640920) (lf 9371909858729212428340)) (node (lf 1384489) (lf 123709958062240) (lf 7527091320773662916632) (lf 9371972910223507357750))) (node (node (node (lf 79790579942186610048679940) (lf 1053959967663145046) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12819325099) (lf 141303419363505) (lf 9150539909450900865052)) (node (node (lf 117110136348821) (lf 8191327221019652587528) (lf 117110136348821) (lf 117110136348821)) (lf 129206509478091) (lf 3547567) (lf 7822239236948668891180)) (node (node (lf 88521357631641) (lf 8191210146121038413866) (lf 88521357631641) (lf 88521357631641)) (lf 123709622509721) (lf 1035927978913873974) (lf 9150611980239078457396)) (node (lf 128655344099490) (lf 15369535652) (lf 954846689926742040) (lf 1008908577555562554))) (node (node (node (lf 95118293082253) (lf 1117015860944044122) (lf 95118293082253) (lf 95118293082253)) (lf 5033730115) (lf 2039929) (lf 8264952085320225423400)) (node (node (lf 1677910037) (lf 7969669061156398088212) (lf 1677910037) (lf 1677910037)) (lf 5436465223) (lf 3424613) (lf 7527091336166825705524)) (node (node (lf 1400995) (lf 8781650082664010203198) (lf 1400995) (lf 1400995)) (lf 745549) (lf 1117015861950873696) (lf 918834385582129206)) (node (lf 1450033) (lf 66528037642343) (lf 9150593950447406153752) (lf 1008918473160212556)))) (node (node (node (node (lf 1597573) (lf 9150548947436481200212) (lf 1597573) (lf 1597573)) (lf 1532051) (lf 16175177901) (lf 7822230220953321111580)) (node (node (lf 1140957193) (lf 8855473108646722584676) (lf 1140957193) (lf 1140957193)) (lf 14295801989) (lf 17249067257) (lf 954855486019764264)) (node (node (lf 102815008792731) (lf 8781505945485701529622) (lf 102815008792731) (lf 102815008792731)) (lf 52232775721031) (lf 3539321) (lf 8265096207105371308084)) (node (lf 8412526037914533249156) (lf 140202699579551) (lf 7527082313574408159256) (lf 1026920777310224438))) (node (node (node (lf 11074183301) (lf 8634112170965712289876) (lf 11074183301) (lf 11074183301)) (lf 8120623129) (lf 140203773452495) (lf 8855256896282189807644)) (node (node (lf 86321931657363) (lf 8191029983444245594120) (lf 86321931657363) (lf 86321931657363)) (lf 8486466157489704943750) (lf 3277079) (lf 8855473075661373751336)) (node (node (lf 12819112095) (lf 1071944679627227168) (lf 12819112095) (lf 12819112095)) (lf 53332287348761) (lf 1143997877296545816) (lf 1053941275965472820)) (node (lf 97318121824393) (lf 6913040483) (lf 8264961083723387158552) (lf 9371981917422762115126))) (node (node (node (lf 92919001391241) (lf 8486511197877514797142) (lf 92919001391241) (lf 92919001391241)) (lf 8523341879) (lf 140753663525040) (lf 8412724189696705167388)) (node (node (lf 7822230220957683957892) (lf 738667311682322444) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 128656686538946) (lf 3211591) (lf 9371783753541599313964)) (node (node (lf 123705863938201) (lf 7305766433879904206896) (lf 123705863938201) (lf 123705863938201)) (lf 136904298930389) (lf 963886877550231636) (lf 9150666023434607001652)) (node (lf 24741897609229) (lf 57731273252903) (lf 9150539907251877609496) (lf 8855473085556978401338))) (node (node (node (lf 112710479093893) (lf 1117019159478976602) (lf 112710479093893) (lf 112710479093893)) (lf 13624729795) (lf 17181909208) (lf 8855247895680004816936)) (node (node (lf 5972893719) (lf 8191327227616722354196) (lf 5972893719) (lf 5972893719)) (lf 14966972615) (lf 3359083) (lf 8412535051706494795828)) (node (node (lf 95119098552483) (lf 1071965570348154950) (lf 95119098552483) (lf 95119098552483)) (lf 794653) (lf 8412417942723020161048) (lf 9150503894947532996662)) (node (lf 97318390276241) (lf 62129454227497) (lf 9150611964845915668504) (lf 1080976068271882316)))) (node (node (node (node (lf 873787397950718084) (lf 1080980466318393428) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228309031) (lf 8855504637150434525356) (lf 8486313007608072929308)) (node (node (lf 10805715085) (lf 9150639029324633423974) (lf 10805715085) (lf 10805715085)) (lf 125907840311429) (lf 17249018081) (lf 9150539916047970631720)) (node (node (lf 1286173) (lf 8781505947684724785178) (lf 1286173) (lf 1286173)) (lf 103367511432038939215151174) (lf 3359103) (lf 8855392017465150701620)) (node (lf 88859811084653856798556166) (lf 9371954918370892693662) (lf 8264952076524132401176) (lf 1144014369366687798))) (node (node (node (lf 73735) (lf 8855491114249139077204) (lf 73735) (lf 73735)) (lf 8120606761) (lf 1144046262788341966) (lf 8855274910680699322396)) (node (node (lf 86321931657349) (lf 7305631303900850290696) (lf 86321931657349) (lf 86321931657349)) (lf 14497136836) (lf 3309863) (lf 9150666016837537234984)) (node (node (lf 14966579355) (lf 7969786163542802956324) (lf 14966579355) (lf 14966579355)) (lf 66526426865689) (lf 819754097288069172) (lf 8412724202890844700724)) (node (lf 92919873962120) (lf 55531981545509) (lf 8855256894083166552088) (lf 9150666024534118629430))) (node (node (node (lf 6198790635083801870468) (lf 9371972927815693402198) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 139650796044470) (lf 8121147479) (lf 9150611967044938924060)) (node (node (lf 100615582834835) (lf 7969786150348663422988) (lf 100615582834835) (lf 100615582834835)) (lf 44535388872717) (lf 3359063) (lf 8486457131592242069548)) (node (node (lf 1008894837821505688) (lf 891817186803892286) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 136903762026649) (lf 1144030862645379156) (lf 7896044233139708969014)) (node (lf 97318390292621) (lf 131407143297191) (lf 9371909843336049639448) (lf 954875277229064268))) (node (node (node (lf 918820095555379332) (lf 1144050653250650202) (lf 918820095555379332) (lf 918820095555379332)) (lf 11953868503918561476612) (lf 2097388) (lf 7822239234749645635624)) (node (node (lf 2214797321) (lf 7969714098252183502870) (lf 2214797321) (lf 2214797321)) (lf 5839167571) (lf 3285391) (lf 9150404814656219037748)) (node (lf 99517413531813) (lf 1826911) (lf 6641584554839210524696) (lf 8412670160794827784246)) (node (lf 131953275011240) (lf 1630363545429098538) (lf 9150666008041444212760) (lf 8486511192379956658252)))) (node (node (node (node (lf 4630814725) (lf 8486511196778003169364) (lf 4630814725) (lf 4630814725)) (lf 104465886920854) (lf 69826572574823) (lf 9371756723147742019612)) (node (node (lf 11879587985) (lf 9372063010803357253738) (lf 11879587985) (lf 11879587985)) (lf 12027664488512300269574) (lf 3318163) (lf 1080956277062582312)) (node (node (lf 87971467575444) (lf 7969786161343779700768) (lf 87971467575444) (lf 87971467575444)) (lf 122060287959190) (lf 3506559) (lf 8265105214304626065460)) (node (lf 127005875298467) (lf 12986944728738332016672) (lf 8855247886883911794712) (lf 9150593966940080570422))) (node (node (node (lf 1122439) (lf 9372026969911710318676) (lf 1122439) (lf 1122439)) (lf 991257) (lf 1657386792662138928) (lf 9150503880653881835548)) (node (node (lf 117108257235077) (lf 8191210127429340741640) (lf 117108257235077) (lf 117108257235077)) (lf 14497136776) (lf 3391803) (lf 7896017206044386557996)) (node (node (lf 8191210140627843104918) (lf 999890383050244134) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136903762043093) (lf 1116991672695062580) (lf 9150593965840568942644)) (node (lf 129204227498147) (lf 1603336999258325028) (lf 9371783742546483036184) (lf 8265096210403906191418))) (node (node (node (lf 1155085) (lf 1026943867054456922) (lf 1155085) (lf 1155085)) (lf 516129) (lf 8523800631) (lf 7527082322370501181480)) (node (node (lf 7896026202252887867526) (lf 8781505939988143390732) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 129756131049612) (lf 3490145) (lf 1008900880974168108)) (node (node (lf 11208532131) (lf 1071961172301447230) (lf 11208532131) (lf 11208532131)) (lf 16711884953) (lf 1117010364392734806) (lf 8633913996089433210934)) (node (lf 1062944631225090188) (lf 130857387475110) (lf 1116976278525394968) (lf 8855392030659290234956))) (node (node (node (lf 385055) (lf 8634112177562782056544) (lf 385055) (lf 385055)) (lf 15369543875) (lf 1720444884563509310) (lf 8412535045109425029160)) (node (node (lf 720660063086346376) (lf 7305658333195195957270) (lf 720660063086346376) (lf 720660063086346376)) (lf 5973385285) (lf 3359091) (lf 918833286070501428)) (node (lf 125906229469349) (lf 69825364451415) (lf 8412471985918548705304) (lf 9371900852629469298742)) (node (lf 1499317) (lf 130857723322538) (lf 7822176177757792567324) (lf 8486529206778466173004))))) (node (node (node (node (node (lf 1106053) (lf 9150666036628746534988) (lf 1106053) (lf 1106053)) (lf 1499299) (lf 15906726061) (lf 8855211860285916020764)) (node (node (lf 1695879) (lf 9371999954911015813216) (lf 1695879) (lf 1695879)) (lf 15369609413) (lf 140754603065534) (lf 7822338313941447966760)) (node (node (lf 972865490711117960) (lf 7969849206241004863510) (lf 972865490711117960) (lf 972865490711117960)) (lf 14295793812) (lf 3408249) (lf 9150503893848021368884)) (node (lf 6641602578041397330052) (lf 140202833862863) (lf 9150359763266782461976) (lf 9150548930943806783542))) (node (node (node (lf 10000375941) (lf 8486529211176512684116) (lf 10000375941) (lf 10000375941)) (lf 450585) (lf 140203907735759) (lf 8264961085922410414108)) (node (node (lf 1220755) (lf 5903633718300100444168) (lf 1220755) (lf 1220755)) (lf 15503843527) (lf 3195149) (lf 8486529186987256873000)) (node (node (lf 6375596059) (lf 7969876233336327274528) (lf 6375596059) (lf 6375596059)) (lf 66526426882133) (lf 963853892201398296) (lf 1008905279020679220)) (node (lf 2751782921) (lf 1153045214564909216) (lf 7822239225953552613400) (lf 8634112154473037873206))) (node (node (node (lf 9739988966106397196292) (lf 1080981565830021206) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1564735) (lf 140753663541484) (lf 1008892084881145884)) (node (node (lf 117110136283269) (lf 972852293282758664) (lf 117110136283269) (lf 117110136283269)) (lf 129206375243971) (lf 3178821) (lf 8633895976193365557292)) (node (node (lf 123705863954589) (lf 8781505956480817807402) (lf 123705863954589) (lf 123705863954589)) (lf 16711885015) (lf 1116992772206690358) (lf 9371972909123995729972)) (node (lf 1417261) (lf 129757741613220) (lf 8265096191712208519192) (lf 1116994970223067194))) (node (node (node (lf 112710479126669) (lf 1144037459110920282) (lf 112710479126669) (lf 112710479126669)) (lf 5033746499) (lf 1693419988264484952) (lf 8412526037910170271784)) (node (node (lf 18143619768329) (lf 8191029990041315360788) (lf 18143619768329) (lf 18143619768329)) (lf 13893198023) (lf 3539301) (lf 7822239241346715402292)) (node (node (lf 1351717) (lf 1071961172301643838) (lf 1351717) (lf 1351717)) (lf 745501) (lf 1144037459715145824) (lf 8265060179407863906358)) (node (lf 3288703017) (lf 62129454243881) (lf 9371954879332323426328) (lf 1026932871938129996)))) (node (node (node (node (lf 1204359) (lf 1008922871206723668) (lf 1204359) (lf 1204359)) (lf 12148056213) (lf 15906676941) (lf 810733700873879580)) (node (node (lf 5435957261) (lf 9150621013826612281444) (lf 5435957261) (lf 5435957261)) (lf 15369543813) (lf 17249067249) (lf 8265096200508301541416)) (node (node (lf 102814874558611) (lf 8191327228716233981974) (lf 102814874558611) (lf 102814874558611)) (lf 52232775720983) (lf 3187075) (lf 8412670159695316156468)) (node (lf 8412526040113556504708) (lf 1144037465621446862) (lf 7822230218754297856024) (lf 1053942375477100598))) (node (node (node (lf 13221666949) (lf 8855473099850629562452) (lf 13221666949) (lf 13221666949)) (lf 434217) (lf 1144046262788374758) (lf 9150404801462079504412)) (node (node (lf 117108257235091) (lf 675614717875765256) (lf 117108257235091) (lf 117108257235091)) (lf 14564253893) (lf 3293463) (lf 9150620980841263448104)) (node (node (lf 14966595743) (lf 7969759141945038684196) (lf 14966595743) (lf 14966595743)) (lf 66526426882073) (lf 810733703893778460) (lf 1080962874132348980)) (node (lf 97318121808009) (lf 7181475939) (lf 8412535036313332006936) (lf 8855491097756464660534))) (node (node (node (lf 10268844169) (lf 8855446079352376918102) (lf 10268844169) (lf 10268844169)) (lf 140200551866551) (lf 203417570787410) (lf 9150593952646429409308)) (node (node (lf 1237015) (lf 7969759128750899150860) (lf 1237015) (lf 1237015)) (lf 1679437) (lf 3293511) (lf 918828888023990316)) (node (node (lf 123705863938193) (lf 7969849220534656024624) (lf 123705863938193) (lf 123705863938193)) (lf 123709622493337) (lf 1008922873824018516) (lf 9372062981116543303732)) (node (lf 26941055082509) (lf 61029808136231) (lf 963853889181499416) (lf 9371981919621785370682))) (node (node (node (lf 112711552835717) (lf 1144040757645852762) (lf 112711552835717) (lf 112711552835717)) (lf 111063963566275) (lf 2040024) (lf 9150395800859894513704)) (node (node (lf 18143619751945) (lf 6125039690877872898070) (lf 18143619751945) (lf 18143619751945)) (lf 16040714439) (lf 3391851) (lf 8486322028001467220020)) (node (node (lf 99517145063587) (lf 122052770775120) (lf 99517145063587) (lf 99517145063587)) (lf 696397) (lf 8486204919017992585240) (lf 7896161326730020814902)) (node (lf 132503030833321) (lf 66527500738601) (lf 9150620972045170425880) (lf 1117004865827717196)))) (node (node (node (node (lf 872488965) (lf 1117009263874228308) (lf 872488965) (lf 872488965)) (lf 4228309015) (lf 1957999) (lf 8633886960198017777692)) (node (node (lf 11879456909) (lf 9150666050922397696102) (lf 11879456909) (lf 11879456909)) (lf 125908377182341) (lf 17248952545) (lf 9150548923247225389096)) (node (node (lf 88521223397525) (lf 8191327230915257237530) (lf 88521223397525) (lf 88521223397525)) (lf 103367511432038939215151126) (lf 3383707) (lf 9150539922645040398388)) (node (lf 88859811120685952419553286) (lf 1144036915261587614) (lf 8412526029114077249560) (lf 8412724203990356328502))) (node (node (node (lf 188423) (lf 9150639019429028773972) (lf 188423) (lf 188423)) (lf 8120606745) (lf 1144045712696983758) (lf 7822338307344378200092)) (node (node (lf 99516339658901) (lf 7969714090555602108424) (lf 99516339658901) (lf 99516339658901)) (lf 118760544960648) (lf 3375405) (lf 9372026945722454507560)) (node (node (lf 12819095703) (lf 792723701350400036) (lf 12819095703) (lf 12819095703)) (lf 66526963769369) (lf 954862086109429812) (lf 8486511179185817124916)) (node (lf 96768366002312) (lf 57731139018789) (lf 9150404799263056248856) (lf 9372062982216054931510))) (node (node (node (lf 106507) (lf 9150621006130030886998) (lf 106507) (lf 106507)) (lf 139650796044446) (lf 8121147447) (lf 8855491083462813499420)) (node (node (lf 100615985504407) (lf 792710507210866700) (lf 100615985504407) (lf 100615985504407)) (lf 112713566560397) (lf 3490135) (lf 9150539918246993887276)) (node (node (lf 1008894837821505680) (lf 8781541996272953114686) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 16711950553) (lf 117656804606038) (lf 837769592289312822)) (node (lf 97318390243469) (lf 15973802182) (lf 1008889885857890328) (lf 8265096220299510841420))) (node (node (node (lf 918828891648401540) (lf 8486529217773582450784) (lf 918828891648401540) (lf 918828891648401540)) (lf 11953940561512599404548) (lf 2089087) (lf 7896026211044618059816)) (node (node (lf 5972959257) (lf 8191075027137100775446) (lf 5972959257) (lf 5972959257)) (lf 6107603027) (lf 3408241) (lf 7822257255745224917044)) (node (lf 95119098552453) (lf 53332690034775) (lf 6715371531134182948888) (lf 8634031089679745056822)) (node (lf 1080961228892078224) (lf 131407546245323) (lf 9372062965723380514840) (lf 8855446073854818779212)))) (node (node (node (node (lf 9463472261) (lf 8634085149367948017748) (lf 9463472261) (lf 9463472261)) (lf 450613) (lf 69826438324327) (lf 7527091322972686172188)) (node (node (lf 1543675923) (lf 9372063014101892137072) (lf 1543675923) (lf 1543675923)) (lf 12027736546106338197510) (lf 3482023) (lf 1116985074618417192)) (node (node (lf 87971467575436) (lf 855771895499833376) (lf 87971467575436) (lf 87971467575436)) (lf 118761685827734) (lf 3539327) (lf 8412679166894570913844)) (node (lf 819747502366670982) (lf 141302345490649) (lf 9150395792063801491480) (lf 8634103147273783115830))) (node (node (node (lf 1237127) (lf 9372062998708729348180) (lf 1237127) (lf 1237127)) (lf 8120508441) (lf 1657386792661942320) (lf 954848888949997596)) (node (node (lf 117110136316053) (lf 855758702970912776) (lf 117110136316053) (lf 117110136316053)) (lf 14497120392) (lf 3473723) (lf 8412526040109193527340)) (node (node (lf 1318945) (lf 8191327237512327004198) (lf 1318945) (lf 1318945)) (lf 119311441764505) (lf 954863185621057590) (lf 9371954894725486215220)) (node (lf 129205167022243) (lf 1603338648727093284) (lf 918817892907712536) (lf 9150539925943575281722))) (node (node (node (lf 80999653353768227677749252) (lf 1035951066443415642) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 401441) (lf 7986798679) (lf 7822230227550390878248)) (node (node (lf 7896026205551489900678) (lf 8191327223218675843084) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1062962225558880396) (lf 3514795) (lf 1053936877918961708)) (node (node (lf 1351843) (lf 972881980096708670) (lf 1351843) (lf 1351843)) (lf 9150593986187843240088) (lf 1144031962157006934) (lf 9150422830154240180278)) (node (lf 1062946280693858444) (lf 62129454243941) (lf 1143997876692271128) (lf 9150539935839179931724))) (node (node (node (lf 1187975) (lf 8855473106447699329120) (lf 1187975) (lf 1187975)) (lf 117111747289283) (lf 141304358887647) (lf 8486322021404397453352)) (node (node (lf 7969714099905612644488) (lf 7969741119849947774998) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12544182333624451366932) (lf 3391859) (lf 8265060178308352278580)) (node (lf 125905424130181) (lf 105784551419033653416149022) (lf 8855193843688383250456) (lf 963870381855916086)) (node (lf 1532085) (lf 129758144315562) (lf 8264898035527627112476) (lf 8855464088253328293964))))))
set_option maxRecDepth 524288 in
private def p15608 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14940218041007a200c10980d10ab212a41a884db117622c445a83cd0436151408588b29007021403f855b01c60564043803d1006158c45c4803810a01fc2ad80e302b21494268c00f000e13441a881fd019603c22b1c7ff0729156e3ff84d5010a09642928087008200fc1a3835d072a14b4291824d1271154620483c081e300fc01e80f080c3065c03045458aa20da42b14525808600f415e410b82160f72188c043007e00f446288ad0622230a26dc08500fe00f4071814302b222e213ac27508dd0cf607688a681e30cf426d80f101d2228226dc03f067a00f445380e511450cf607a80f301d6238a13ac33d06a202143ff8087068e0e5419184d505a2136c0428087072a00fc01e85450ac615442ad89e505ea04fc13a44db808601044b78969079a24f219ec35d0ffe135429185290ffe14b40438085008200fc12c824d12720e5419e83690a4913560428041007e0874102825689a3050c2a14275873a09d440144a982861562171c5250286153a168c04300820f6a13ac4d509b5002e0d680550016067a02dc2e305a2016c13a84a909a1109e247842693eb15cc119856882c7058c0cf444b80fe09ac017801488931124239844a93e708e4118866e8b6b08f42da4511823e144409145b18b620f842d749f1884612124f7c45308cd27b61a8899093d70ebc1dc49e988a2119a262c41b075e13141f949e784fa0a3c00a49a38012268a0f3c16903ce074a269c4d309aa0c5a49cc909043224e24f2c0d111ee03d44564343868611a24f1c40908e927861a9830493bf014c08248c986720c12279c1cd0392234a25fc8c9039624ca251c3af0775012627984be808f005c02384a3009127761d0839493b702ec10849d988b211ea4ebc09d025a022a4eac09d025e022a27ec4fd0a09274e01f89d2877b0ebc1de49d380860c824e8c2ef09090f561ea81a2939f10141fe40a9826202a407041f7835a07da4a3c1bb0836251a4e6c071024511c623889cd0cde0fb43a249cd87e20fac33344718e9a19b41f7874286b70d6c23844e9875a0eea270c4e909c1124e249846a9397106c23d49c9850a0c22278c40108e913161dc84c509e1271e2498474938b102422649c386960c124e0c28b061126fe24b8474937b125c1d549bb80a6041a4dcc49709c926de0a683a4936b0d2c18149b380a60afa4d8c0c3060d053e1d48147829e051c04544cd86960e8a253c0c5042112860628304832f129c2664035832e128401a4075803e01d24d7c41305bd26b61ac83a48a2f11c40ab4063811e006c16a80628a2712441a0850987060e8a213c4270909140617682ac826f00fc09b808a81b704e406d44fb880a0ffa272c40b08e9137e09d82528193029c06444ab867626420cac263032911b605180e08317057c0c542c38982113a14fc26905590a760af818e84cf098c0cb4125880a11d2085c48304b103ee079804481330114255812480bf1234236403b813203ec0108054800700ec001405780ae017a024c05704cd00d601a8048808b00d4022406380ae018a02cc0590215065e01d829e832b00ec14e403980720652069c039032d00de01b80d280b7016c161406180ae0182262c50909c912e628984b88987131426144c1898a130225dc4c50975137626f84dc89e713ec27944ed8a2e13b2274c51709d1113e280844e824b028401b8124833f01040cf41a38082068a0d0c0410341036e01f80da81bf00fc06f40e1807e038206ec03f01b925de02089769357124423a49a988260762156c0430559269e0978396934b0dec36d41af804606ba4d1c01105311ade00982988d630aa418f450386b20eaa250c4cb094113fe35686b1083e1ada133c01700c501ce171803504cd00ae01580728993144c27f844e808f00d402344a98a06132202fc035011a017c02384a3894612a230ac1c503b912f628984bc89af135c26f851c8c0b1ddc1b487988a2b0bbc2194511814a044a013c095004d13f628b851508f91276049849c8947140c25144a78a22129a267c97b09c112d622784fd09c112ce0158076893b007c039449b8c0a18540b58650800712cc25a849b093a1284267800300910ba6174839684cf099c14f49a1825a095a001c003053d009e08d8026933f07640b0c1610389143e4cf84b2824b04940694055807a0152258c5110961132e28784ca895712ac4cfc50f094113f628b84fc89df127425a41918a2613ba0c4c189001606424cec0a90225009e0138072933701040ae819e89f3146c21e849f893e13e24ccc45108f625f64be8466932f00340098186932b123c211848693270d44234447d88a211f24c8c2850605263e1a3846e8d7f08cc35f498d82be00524c5c33f100f02e41824805813a07ca26ac51709a9200e231832d01a20c5a3ffc48d08d506be01e809b035e0152165c26d05950b36173826d05991ff63fe87ff07be0fac40247ff900e0f8440147fd90021ffc1f287fc89eb1a1c3ef83ef0fb111c624a8470895b13d4256498985d20b32476c44711d70bc404548e791da239c18888ea82b701fc042815682ab056c0408154930f0d5c2384985813a07e2165c2e705950e4e0be83c8871f0e4c044838e930705840e049818a0e138e28984e292ff104c23a497d8a0a25ee28b851492f307a42204241849209024bbc161034525d6114823b0d05) (q (ReplayFast.packedGroup 6 0xf5a3f2c40907851f5e15483da8fab1f943ea4095823a048404a80768fab1f5c1b583610fa9196e114823b0cb5134e207806d09a52a161178580895329cc2544a83823a02a40804993807e00f408145c586c2171203cc28b00f207fc4c98a4f040a08345104a81876210641fa4a7f8b3e089c37a4a7d847a164253dc43307ad1cce53d873306ee1c9253dc37b06f21c6a53cc23d0b2929de53b8595065e1c7253bc3370656164253ac3f107d21d22106c36b06c21bf2105c20b041929ce119821f046216da538c3650ed929be1b583610ec929b610f822f0d0929ae0bf83c494d311cc2434a67883600e24c9c28b0466293c43283c108e6264a2dfc7e3131616fa532c0b914c70d4c1844a6183360f6252fc35108dd297611986a494b70a2c2a848a586c22062407c40f11491f5e40783650fad29663c583650ecd057e0af818694af0d542374a4b86aa292a52ac40f05220f02529c7ff0f6129461ae846e90270da41b08812949f103c1e04a4d86d60d843f54a4b81720c2239cc72d06c21ce2524c409079121061bc88408fcf0dac1b087e6948f08c42ee486590ca0d941b087f890cb21941b587ee948b21a41b088788c9f291443283670c9d29161b0836d0c95290e11e85988cc308ec3304a418e660d8439f48678e520d8439a461190ce18441b3872690cf0d841b6860e8fe3219c1b0836b0fe128fe3cb83610f19219e3fd836510cd28f64c08466835b105c1ee81ad0891212e1be884a947705c41e14a398e7a0db430d4a37946e18f41b5864e946f0dcc1b687f88c7728dc1b5836d0c7528de3f983730c9928d651a86ff06e6184251ac36b06da182a519c70106e6184a385c3670e15204640883650fb528c63b883610ee5190636883610da518fe31f836106ce190231fc80f06da18fa517c3650fbd28b640b836110450836106801494571c2c1b286fa94531c341b0870a938f102c4e34a2785ee212617a8848944b123c223413f827e0982323c3710c8d288e205848f08e92886450873c8b170d8c1b786fc84cb162c132486186c60da4430464786c60da43234a1f847a168250ec36906c6219250dc22f0d3d286602982bc942f0dbc3f74a1586c60da43934a138476198a3f2c36306de0da43f24a1186c60da4433487586c621d2338c23b0ce1002e04d800a941f0dbc31e4a0d86de1c0a505c3690c4d2826119862e940f08c42e44a0586da1c32501c3690c9d28061b48610863b036418e49ff83e2022a4fec3730df527ee1b7863a8c730dbc30542eb85d6022a31bc63913f618dc1b5864093f70db41b987d68c730dbc1b483710c7127e632283730fbd27de373897d92fa1c5a373c2330dcd25be119896e8d4b087c3ce45c38b8608cc35249f39272186a25fc233097d27c610f876c93cb06e403ac07503bd1a2e117868a8cbb08ec32e49dd93ce0f02012c2b5004a0af24ecc2eb086d261e10f82330ef525f610f877a8d4b08bc352496f843e18ba4b4c21f0f2524f633782250de924e611786029253050449448fb846217b247bc2eb089121061bd884091e708ec32f46b9845e1ae2477c00d0319239611487a091c708c42fb48c5850e00d2461c0d900891b9e11486e6917308a437448b5828a022a458c19b07b922b61388034914f07bc0d848a5850e0f02451c41d07ca2662450c2290dd521fe1758432909b0d84398483588b2107423c482d906a107441648338836107c43f482f8836107c417480386f20dec40446f38836107c3a446b3892e111a335c37d1099170e332823b0e79162e11782330d65158e11d866684cb09943a540df81be0412252c4a50466156e10f85468a9f106441942c387620b0a2a6c9e908ce1154392454588362662287c233043e1e8a279c2290c5113be11d866c89d310744ec44db8252022a269c29505c10f361e6827489a308a430444bf84521bc2257c6f304521d32256c32b0b8512a62cf82290b15129629e82290a69099611d866a81e31164078405b84ca016a241c4f3097d11b611e89f288c704bc4ee434d892e11321a1c40b0899015e00b805683ef026c0fb432187be13a207dc495130d034e24a8342813f123c4f8407d869a11a203dc33b060501e61a88302808b0d24190403788060f0a00cc21901d6069c04f801900f600dc03e807901a6143c022407b8032069c25784ad09de1294069807b01f5037e06f846d020d0bfe248848885c7117c22a845b1131075e04b81d703f101d6049807484eb11444be84788483121412b421b880a0b1c1fd421383e610340fd40ef892e03ba0f1c8a501d623920f0c329065a0cbc41141a98352153c195854c83530cc41938558821706ec12040f1883a0f42077c40d08e902461d683b88073114423c4035882601c41704005810a01fc071815901e1000629283470ab6042c075800080071ffc26a40018216021403f855b01c60564292832304ea010c01e81e3000203bc1a882b905c609c4254846305ea134c17f40018122021c0428043008200fc47b88f911e623bc1ca81a905ca0f34001800103c200e2000c005000200d20f1c27502160244042807f0ab6038c0ac8525010e010c020803f042623dc47c88f311de0e540d482e5079a000c06981e183c6078447d848311e1084e042807f01c60564268410b810a021c01f803d0216158c456410b810a01fc2ad80e302b2) (ReplayFast.packedGroup 6 0x82410382d10e5e279c53587e089fb13f44f44921810610ca46ac0890865024e0498076894b2a8c252428385060f022e8c5d1129e097c49048a58102052c45248a194ba22823f8c4a90fe10b8e22882e28b47092c2d14297852e2a92210c421038904a609481128aeb00bc065446d88da08cc2ba48cf81720d3c18248cb830a1ae2345c68b0e0d1fee50d873083a306ec0e847f988420ff23efc7f90fbe208a3fcc3690ff115862b087fa914b044c08f485790ae250446a81cd1269215e42b81c9039e233a42bc8cb039624ba361c24d04961b0a0f9ca4d03e5078e04181f281e7078c07980e5115504ce0998112909309ac00a47d381022292171c2e310ad0c5e05b8102819f033c18b47b78fa609243db44ed85ee212440b43f589da0fd2479c2690d71098611988f280b7016c130465984661962553c1c107fd02c60588014954b0a0c35c47e1840e1f82551c04112792a1609c810481ab035407f4a4d810610da3f0c2090029198611986608d73080c10080148ac30da41b587e08abf159c2b083770abd19c633882330d71287e03882dc923b036410e48e3816e08423aac8e30d0b08cc50f45df849609343aa45d184b6097448e45bd849216f22e7c5cf0bae0df42e845d58bbe0ddc2ea446d949a11b4542457588da08ec2ba45818d0a089411385808d0b16dc11c8684877b0ef43bd4577847a08a411d8576951b08f42dc48b58d2a08bc38b475f849a092c3af4159810602240ac474f829622d2338c6710e9d29b612584e8927b00fc0428257043901960a3808b00ca14423a6c65b14da24f20f5c74d03d619ba32dc2330cb5292e1ba83a293e305344d646e785da0af218dc6e713e20814525830501722a3206dc31f01b60c6a550c0a902392a7e1f083eb0e912a360ff84a988ca08f42544a73951a29ca4f8c20513e1291e23983aa93e31b9c0ff8a4b13e2291c4c587f0948f2a7c52380a90fe202e40804a47948e047254fc01d029a1fc2546c23114ff17741b285c090af116442b4a738e620d943834a4d88da167a525c6e706960072471c8e30e9d291e05c87f0948305341d54a3f89220eaa517c49107460eac1c3814687e70ebc1f9496986c60dbc3b246e78dce08140ff8a2112d11b9e4b481ff040a1b9a3f5c36306de1faa2c5c2330b151bc611986f094430d8c3204a17813e108c1c389ff089128461198714902b20541b287dc940f08a43bc497d86b226f24b4c9f1040a07fc4be896906c61cc24b4c36312d127c607d801c934b0d044de4509892214224c0c2310e2d156e2ad853c9173014c22dc359057d0c5e22d831708f121d643a883e914b020c1cb486790ce0d8c5174867942e205a190c4b506410d5e0a6850280bf0d5c02f42f785ee0be4406474784661d1a419c23310cd00764198205003a297410281ff003a20cc510484d86c61e2a422c0b913c120ce4228833040a07fc1b088b8908b08cc419c01d106608141b08968906707fc00e884c904b08c42f2481988160a1416c480984fe0c1a18bc4d7062d200e02981b48fe329cc53f47e3948e1cc23c8c33b06091dfe0b7817b00291cbe0cd82a307b51176114845c8e5308a433c471b845219d2376c2330e311b8620582e08dbf08cc39a46dd84521b6e11986ec8da708cc38746a584662852351c6a50e79190611988b88bb7123c21184468bb327c438345bf92d21cc228fc3e107de1a8a28ec1f10891146e23389810945137619a83270ba1117611e85aa887f08f41b185aa877b08a411385cc873b08f42d3439b8172048a130ca111049083652f87d4803b297c52881ff003a08341b185c704621c32106c7270462175a0b5c6dd06c61b4a036c06d024501e64198a8d1115016e1b488a4803b01e400e87e706c2016c00e836b09261fb202dc361003a07fc02d830b06d608343ea82310b7d016e3ff801d03fe1fc41b58369149a08343f186cf075e106c0b5845b06f607a423c85190a36138c25c8191093e0ef40e983f300b610fa0a1ca070e1d016e00d805a803b263c00e81ff06c201e43948205147d00764e3801d028609841b081ff0e5e087c102879084c309841b48a650c8109861b081e903fe0da426e851d04c2116c22e871b10120e6c1ce451d94ca204a26eca6510050e7628f845b08f2106c102878e8737292c28c816b04e2138c1de4143803a1ffc1b483611542206200ec9c714820e6c00e83610dc100764d2836906c2160c36d86df02860cb422d83af0836098423c85190a3a138c0c884dd07e60e7421d89eb0776007402d439b9482271c1b0839b0bb607fc118872e87370d843ff81e9153e0e6c422826108ba147e102877e87371ffc54f81e906c2116c0ff85d904c3106c23c851b0a3e127c261843f07360984126820513da2a8a423c37906f6211a54fc5cf03fe08c43994a418ffe07fc5208361153d2a8e1b48a308da30d841b486d0934b0de44d24aa181720d561aa83048b9f0de41bd85ce953f08c42ef4a9d875e0fd251fc21f147d29961428a648bb31cb411885d8835f11340d782b895370d7402f4a9984521e6a54bc23b0ce52a560be83c49527203c3ea4a9183d210f2547c28f07891fee412836f0ff51fde1b787f6951b10644414a8b850e0b62544c36f0e2d1bee1b4836b0df51bfe386836f0dfd1f7e1b587de8ff30dbc3fc4079901e01e43ea4a878552))) (q (q (ReplayFast.packedGroup 6 0x107c44d480b8836107444a43d39132227c20c889c87630ec420f83d2900f0a1c2a845278a4e11323e7c31f0146036a3e5c0b7020d1f0e20183c6888b03644cb82eb0fc1110e222844308e9113e104820713ce1542047c3ad08be113a039c387085a1212030c04311e5005e047801700c201ca129c25309111ede0dd8a808f5b0e041d246b1817e0c12278c49709e11a8e1a486b089bb2284351433780260702199c919076e249a139c27307710a4e149830685d700b4011810283c305444d641cb83c20ccc19a83371015010602082ea8393072c46b88cd03922342199c1e110a20784199880c895b0ddc42d437b90860dec42f432590c6211c43940f981f217942e683250ba503e607c84dd0b8d03e619884ac81ef03dc07c433f867e0c121dfc271077d1e9608e80a900a603f23afcaa101f914ee29d837106da208a2d1ca1d14590fd623982d8867b104c50f41cf88320ec41fa41cd867a09342d141cb8396250c0e689368397073c0e589308967104c17042d785ae12ca133c2e504cd1d6e1fc81c482cb05940e242ad85de0ab22f4c23d0bd11a9e3538231047a1c1a3acc40d03de0762372c34913bd1b363e782490f591b0e3d282490f951ade126824b0eb11ad6126824b0eb516f636186c904921b322d1c5bd067b168c2dc40f981f222dc07588f481f303e419e46af8ebe1eda356c2290f490e36247838c8d4f1704119858c884f0e1c213408d8466199a023c08d008d179e11986688baf05241d243a782920e9a2eac77d04921f022e7c7c304921e222abc4230aad159e0a6897c87930a1c1e4456585160f122afc34b1379157614589b480f70a2c03d455b869627022acc46508d9155e2478409088d12de200843687eb07440dd83f5096d06de0cd81b68aab112410984468a93066c1ed454382ea238a2a0ca3d13d514ee5018644898b0b8416e8271058213120ecc17503b114e62e683690bc914de11e82330b2d14be152831e899707bc1a144b5896a0ee2263c4cb098d14b6114862c87170e2c213452785e2111a26cc22f0e8913560a883aa8963173c2ea85e6894b07b40ef4495814e0052208c3630bad060e2088183078511e60bc843188220f0a148c29106050bc617889d4871b0e34244409388520f6200fc01f01250fb6464833907cf00bc18143e385e210ca1e4c40f07910f3e2b982290ad50f3620183c0872b10bc21882f109110dfe0cd81b080fb125403e434786fe0d1c35586b507be1aba1bfc37f072a1aa41f286a6872b0f841f586ac86ff0fa41f783f11119057e011815e868f0d1c44983e7111d0d1e1f183ed112d03de07480f501ee22aa196c16503810636011818d030e0c4620883c085cf0b9c13682ac861f028c06e42ab845208cc372423781b20412116c0bf0421088601886b7031d086624b84cc8353014c3d841a785560f6a0adc0bf14c503ce229841f08f101661bf805909621362065c0311091021e0d5899a8033032c043801881970014065804504660f3a002c01915360012065c019013214dc043c353010d02661b48044810f00fc01e8105100e056a00cc005003214840438535047a000c29e4087800a0064290822d0ffe14f200cc019046e021c11087ff0a55021e3ff8546803308c411980030a5500160028233008208a429a82051279001600c80870aba0014007800706a20d740654005810e157400c800506ba149a043c08700320264022800106f60da41a88554813314f426a82210a8d021e04380990ab60814252409986ba0062043c1a9008900660438085072a011401f803d0132040c00c81a701e606a6295830b000103ce19680f2834f00fc01e8103000a149a00cc03f007a040c00c8527066e03ca00cc03f007a040c0218041065603cc296830b062225ac49f890f11ce0d1c00c4099879a026402283690aa902660438085072a01140078007079a0334065830f06f60c4400081a9007e243c020893f01c600f408281a70432045c08d891711be023400b8098861f14e418780010a810f3618780010a760c3c0008087010a0e54022807f007e00f418883cd0a5e14ac05c85428a5f0cb4075890e879b08cc1888001008a00fc29e832b121e152429780b907991526022811502b624a22a1c157020914ee29d855c8a8308cc2ae453b846614e2294c045079f0da42a94237844608dc29143cd81d614821a3c3cf07990c3e022855f06f60de42ab430b8a5a0dec29342598a820dec2a44215819a040a022c0450aca08a402285650a8607f4119853a808b0964020803f008a00041ba82150ab2010c47e830d11fe0d744d7852884b3000c2a1800106ea08542ac804500860104189830f01a20c2c49d4045808a000c2a140458432011210ac34713a501160008375010a010c01f89af0a52000c3ff85430ace08541ae80450ab20964186824d120d085600185430ffe0214021803f042a096448149af8006089c2a1430b86ba14a20d4c30b0352154c1928564928307f40c647f988021fe2323c071135d18fe323863e8f630aa41a482bc88d307bc0ba81b880bf11a402f89408b670f0451d89e688d316cc23484910a051bc610180e088d3294c23482ff025a094c0ff86f088d311a43d8823d0b6605344a7c62b06ce1e3a234c3a1092211a21dfc167077d250611e87b0926b10dc223492f80a603641a4810285a3) (ReplayFast.packedGroup 6 0x121414689b0862b11441ed83d90536105c18a84d70071075e0eb81fd047e0fac442430b833618040da41d78e5e066c11f83eb00a608240da841903ae08cc30c41d7833608243978053036a14ac0db81d7130a0e6c11f819b04121cbc02981b508320a961f58a1104660da439d423f88ca1adc185848b047e0d1c35481518682014c11b815102920d0404582a51431154e1a08053029a08da11fc48b06161adc1c085eb0b6608fa245c7330d6e0c2c1c083f10b6615f21c0c2a911860e141c0808b009e1ec2185c48b0d52122c18586530d6e08cc3a1854706e220a2059c0b30029122e1f2848b061619441f285e90d6e0f9411987410a8e0dc4413448b8efe1a6c35b849107e20c2c3c48552874f0d6424883a709151e261ac819b0e5e014c10481b7036a14ac4c283aa8d370c2c3c483f10aa71a6c1b385528f131adc3a7877f83fa14da3a7c72f0336014c10481b7036a14ac0f0c1f90fa60782185c30b0e6607f42eb473387ca07f42a5430b86161ae6232867783fa19da185c6b703fa1ae429b835906151ae60fe85370d6e05340cd835900a6041406b83db054e022c3e983a48d5308f42f5423f847e1aa22bec23d0af91ade0fe88328d570dac1b487d88d2f08cc38f46138466184a33bc23308e11806397804b090917e6153842d116110ce15384328baf08cc3a145b383361f5a2a9c65307e218022a5c2330e810fd616383f48a8f0d3c358433986720c0a098c14d023a04c408044d58856022a1d3c389074d121e0dd8a9c872b0e54243448b89aa022a120c48b025a090217fc0830112054a099c13302260e2417f407f80fe048229fc38900c903860838103028a038229ec031031514d60cc80148a670bd412c44c7813e0e242634001800223aa26dc00109b514c6000885e8a5700043c440af800202ba294c0010d6d111600084448a4f00042934525800227fa227c001089d053e000814e8197000406542f180020bc2291c0010b651486000874e8a2f000442444e78002232a263c001142d12ee00086b8852f000414b448580021f82032c00100c91066000877e8417000410543ff8002279a190c00113ad051e0008146862f0004476408b8002022a00ac001002903be07784f10635077603781dc861700045174259875a117c19041d1816e2732094c0671149027604e84a28163104c03881dc813b074427340998466166a042c42907fa11cc242407f8252048a031c31300c5010e00080c1016100fe04e81fa807b22bc07a88f8803303ac07488ba800b1064548400380e2104c0ef4001807e00f40018001045208cc0028535003214fc0218531016e03f40a68098808700140008229000608cc29a801906e214fa00cc353017e264a002c003008614941ac81fd00310006001800100fe010c00c8359000a2644467854b06e614ca021c043007e0d2418f407f8002000c03f80010006264c05f80b70aa60dc4299407f86a60d64294404586b2210a001c0010006011411e823103fa14f2022c001000614ac11981fd0a41001601f803d000a0412003c0c5060d00160a680068007000c114823d0a45000e2a382270a55000600187ff01f6263c022800104b20014113830a800b263c002808500fe00fc01e835d062e145a002c0fb131e00121c6c3ad07be0ee20b1c16307b50cb619683fe84ef09441c64267868a175a131c73310961c9a0e8c4bb03a1006e16a801b04c6099c263827684bf0a8c15a425d86d220aa05ec4550179072e206834c81f3072c07c41ab835608a41128696835719dc11d8786833f097412f8900831b06343d1823b0cf9063611482250d5505760ae8225047618ba0aec5f90452180a043c0870356067c0ae81fd0319067e0d5815d033e06ac011815d007a250413e87e0825f0eac09783a2913312441d148858466199a43dc407037a0ff20cbc1750421065603c888480c706540cb806290971cfc1be871c8edf212c43d4495807a008424a472593f20dc4507444d8e4a0c9c38c4329889a0ca42db83270b510ca619483350f0d11362d3876f065e1dea20fc47314810f4e20f83d28057125c22682dd012e0b7401582d8912f06640da489586a62722446c323020111061798440819b0d2406c8101014e0332372c2870799085606c86e4801f0a1c3e14007800e003c01e8214819b0364080823700420332165c2cb063d209650486088f1305b40bb80148e0308f42c746c3904a1cf2121c24904851ade10489dc8ac708cc2b1465d93ea197411e861a8cbb08c44fa44d989b21aaa2f1c2330cb9176611987008ae30aac2ec41418bc605042b84667847a16722cbc5970cce08c42be4597847208bc2cb44598d6e1b0a088c5370bda08c43a240ab8156044205ec45708a21e22057c0af017a00521d8c459076121ce1a5899086130d4c184419585ca065223bc40b05b10b8e23b82e280e71244039413182622672431c401154d185620686148b0315dc2c045bf8c8216fa42fc02d1319216e2078a8a9087125c1d145178a2e037a19fc0bf067d1ce605c83531381166e2cd873890470afc14f82bc8e970f8c1eb459b8b3603ec3a54309817a0a34184472d84f60c0a389c0b9020d185e1ac81068b37185c11e859b0e5a0d8c46787128c2f1cb41b38616901705e41e444f983d20f9420e84f9106912be257821f04661ed220fc80b112e)) (q (ReplayFast.packedGroup 6 0x2814306438b804609dc0ce80250a260f241964277804a021c011848f04ee0e2c1e6419d8b66021e043808d046607f453a8548810f009423282a904120f6c0ce83ff078a07f4043843305750cb628f832c879b14944e24023804a0234011857f04660a2c1e68a950a2a17241f2855d0e6e0dac52a87028b930094011857f05162a5404688850b330a2c297c0530a5d15fe11e8233004600942cc803702fa17241f285e70afe1c422f3c5990bce17241f280250b320f34011803702fa08cc2fc45c9804a16641e68023006e05f404682330e2a0a1c2f44599846602342e485990bd60f940fe87108bd707f438a45998b9208cc2f583e50b3207f40128023046617242f583e506d21cdc45c85f9850e28322f5c1fd04660234012880f0bd30dbc38245e7804a008c2bfc403079a066c1ed8269041215fa2e5c20907fe0f122e4c023011a14560cd8a610a2a0f6a2ccc1fd0b311686119866707ca290a28fc3e50a3e1fd41b7881c865b0cb4410836b0fb90cb61b487f68197100c01b83cd041211e451d80cb040a0cb22c8c17f02e200522bfc3c3147605fc00a4023804a008c2ae855983fa15622b7c36306de1fb22b6c28710b60f342b4c2cd056913fe4e584ff08f51566012880f09990eae1b78260855f0f0c23983c5006e0eac15783a88aab1a1c1b985fc87d30dbc2fd402383fa008a0afc28b0622057a011c08d00460fa4011808d0466152633483e50cd910ce1a4846c87d30fc41f482330e91008e046802500aa0a2c1e683c50866008c02a802505160f1415c82a3090a0614046855908670a2c219852f86a60afa02aca930049008e0118055010e24841ec4433878a0f3404383db08660f62157c2af0e951336130836f0bc5108e119870087cf0dcc35343c187fe0f02176c3490a5d078e130846507cd075e05680d4811b113c012c1d7004a02340f182ed053e1dfc1f081e3004a075c176808d053e1332128c25107121222176c2ed03c6075c1c1c3830682210a176c2ed08461dfa176c1e305da075c01283e10a9207f42238497029a0d3c1d5454985da078c046802503ae108c26bc4970abe0d2c09782ff0a4a12de1a684b70891108e0eb8025011a078c0a8829e85db075c0f184230ace0bb43bf442385da075c0f1808d004a135c14f823d0845135e11e84d685e3269417883a289af078c04682ed02a2108e2b683710b910bb60eb802503c60bb42b384d685db0f840eb81e3011a00942aa829f0a92108a14fc49706b228644d9829f05da0e8a2aac3e103c602340128151084602340f18151004a15261f0823d06e215ba015c23f08162764015451f86d20dac3ed41e383c6152428f81e30efd147e28f81e3011a0d4c1cb87e68a3f078c28f854983fa1b7a28fc1e304660da40fe870e83c7078c01284d787c213360fe84478466290a211c23d0b950e5e14289b287230da4388432f84661c820f1c23307c200940f181fd0e6e0da4422871083c707f4308408d804a07f4046404583c601141b4832e811b0e442a583e901190e461f083ef0bcd0cbe41383e90d21011602286a0854b0d4c50c42138ede21720f1c3e107de147c1b4869281070dbc40d404587d221da012c1fd008a0a941a98083004a0ad409dc27b0909027e2ff83ef0c99020e1518309090901160fe804503ae0cbc2ce82130276020c2118425072d020e0eb8045042604ec197859d013e112404185db081a14c40f18390810704ec2ce8083072d084e02281d7065e167404f8465132a084c212839707ba125c1ac812e8427027c0eb832f0b3a265402282130107020c1c74213813e075c197859d132a011423283970102112410986b307b901160fe804487cf0da42e1404583ae0cbc0228465013e0f762e1839b86d209821c0c1fd08d90cbe0fe82a48167031c0594321860a0c0c13f80ae8107125c041855485f30d8c1b487c4854b027c2ac423f892e102c22341498292041210ec3e7060904de24b840b1086149c4de409f8b66075c04f823f033607f409b821d04660be41528315862a163c1978708862b0c9c19a859085f308cc0eb809f047e07f40cd821d026e0be41528701047a0dc42b442f983ae027c0fe8233047e066c10e8137092e053c0a383750abe1a1411e8591062a0bd42c741cb83de072a152c497099a269c2af421d884a0a9c1ee413786b208740298a19036e0a9c0f88321026e041211fc233047e0a940fe8a78854b08cc11f82a503fa29f2152c23f054a08cc0cd832b047a0be40fe8592847f1cbc11981d70336082410e8053036a106411f8610854b08cc152823d03fa1682152c72f03ae066c104821d00a606d420c823f0e7e0db430e409f8846147404f421d8336152410e83d905de035c0458525009a06da12bc371140108fe10289a104ae035c07e80b50909027e2fc809f132a04ec04541d783ae0a9411f431f85420c7a0ebc4d7047e075c1c083ef07d615fc1cd459d81b21a8a2bfc5b309ad15f60a6871289af08fc152846509ae19da298c073074d135e11e84d7046608fc1f581fd0b390be617c837d0629135e26b874f09221e2226bc23f03ae0a960fe8233153d075e11f83eb03ae08cc0fe866683af075c11f83ef07d60a941b3869c854b066c3978053041206dc0da84190a5626141528353091714c408342a5854a08fa0ebc1d70d710e6e11e857e868f) (ReplayFast.packedGroup 6 0x27e01187a107de1a0a03ac45508ae1e12022c10701460412012c0230ef20fac3ba401d8012008c23284af07d61b72004c009004a15840118045013e0074012848f09ca01d40ed409f804600740048045004a076c0f780751032112447b8436808b00740048045004a027c0c08433097609ec0ad409f80460fa2012c025008b0074022875902ca07fc022c0450012008c19683530951011600e809f055a00740f7809f081a0024011804503bd027e0ff8023001215540ff801d03de1034004802313ca01160b684a900770d4c18283530e5a02ba004c01d0076082c4628009008a0cf40f784cb089223dc24784368013082c01d801d006a0a2413c800909760092004c07103de000c224852b0012027a105c22b06f6082c0ed801c84570074105803b0456097c1bdc01d0456082c156c1ef02ea1d640b081b084bf097c0c0802302c712ec151816284bf0074011820102c61854151806b097508ae0ff820b804611944fb836f055507ce15e82bf05460a620edc183008901d60f7840d00ea1d6201dc01d0076076c3ac820103fe07120efc99f0361076e0ed819c80eb25dc0ba807483b700ec029801d004611a4232817d944227da04fc1ef081a077c0ed816d084100ee2198023007607cc32d400980220024105403b89ea0d6409b822a80571ad4366401d803a00ec422801d14b605f200ec02b091e278c00e405580aa1dd200ec01d013e097c2b385a484bf097c511802a813f0074015809f0706164414f85a48507114c156404580460a0a015c02b14b600ac20489bf008905ce0b983c10022139a1bcc37b06f219aa0f9c20104060ffc2a840458faa201c015c02b008a007442285a4808b01140bec01d0b49011601580230afe0114029854902fa159c0d6417d881609e41c582d8808b007401585670089020e35580830fe500ae0158409096e07cc0be83c283e7007428e849703e600aa25bc01d0a3a125c01589c508121acc49a82ef096e06720f9c9c5081207cc35944b786b228640f9402b8a3a00742bf802b096e151c26b44b78abe151c17f8805096d08ae232822a8057007428e802b0a0115fe00e857e8a3b027c52d801d0b42147404f857f025616960118229047a16c228eca4d0a3915fe011857e8b43027c52d859180460074141c465050515fe36e83e10aaf08a411986ee8507063401183e107de0a0a00ec03b003a155c2b0c0070ab30a3413d84ba8aaf007401d80230aab2114254452585520cec3e78790803b00ec00e85250ace131c2194525803a176c20587d4803b007420489bf1526007228fc6fb0dfd0c2e05b820301c1007600e89b906151146114824b0ea20dbc3a9430b804600ec2b3823d045216941b785a6803b00ec011830b0a4a00742b081990581007600e825f804606b611480878a3e1d9c1b78772803b1494185801d00760664228802308ca08a40438605035a0d7c2a4827904bd15261ca817b097506b6543841708f614640c881ac803b00ec292830b0332008c00e821c8a4b008c23285148a3f0dac1b487628a2b27dc1b484dc8617008c232818d04520fbc18583690cf510ce0118576884f014c3e543f38406036a1cac211018212ea160c2291519087611e81cc835b0aa40d68279051212ea0d6c40b05b20ae416081ad07e5066602988e30402080c0bd801502a709e415182b88077066401d8433072a125c1a5855f0a8e0874097815300a2109a1cac433072a008c111c22904460db41b98766886710cc280c023079910ce011809f026e0d640abc23d0452169c1b8856a813f008c046c229011a1dcc1b68620807706640ab8a5b072a00ec31d83ef013e0db41b585fa813f18ec1f7809f06e61a220abc0230866203c0ab422b87020fbc11544f58452008c046830a8867008c232815d06e208a4185422b845613d41b9864284570dc44fd4157870e08ac1c0412b80a602fc1a98107020604ac0ab403b8696157c4e1821d0076109e15e8061057d0fa6108820102c60a8c05943cd84520e1a0ccc023033208cc15583a786e61342111c61f06d6189a0c7c2eb031d06660118465072a27dc011837109a2008c111837103310e56205828510320b8424e838b859a0ae21c3c3870ec60dcc310438786e20dbc30f43818aaa0dc41f4432d850a15a440c430b80461dd41f78674855b115422b8780850708a433f4251845216d2127c465095d09060be88e2836721ac1bb8854835f0dcc1b38764833b008c2544199846618220b8c229010d05ae20789aa82bf1dc41b28762811b0dc45054087847a16ba02ac3630f19009632d8023804a008c043805502be05ac1458171152a02340bf85a10e5e12120b8c46502be0e020b5c28b0812155c2478a2514920a0c15681ae82bf0154012859903fa023402a802505160d4c0af82be819708cc51a408d80aa15940124055804a156406581fd00aa067404685a081ab007c091407580ea06ca053c6d102d501560ce8559010e008c0128055092206640b8825100a60d641ca824f136628641ff827d055a1404053824101a909462488251084e0f320ccc559004a014c0da81990b9509de1408a4e833b06742ac802504121cbc2c8419d86161562016c359033900a6014802d024506761d383871131021e012807b004a021c1c58171033a08241ff419d804609dc0ce80250a26293c196425784ae)))) (q (q (ReplayFast.packedGroup 6 0x71642e83670c9906be05f82928353182c1b2860e815f02bc384832b0e19066637b83690df1059617382b6829f014c234413988ca1d340a6835900a6041406f8139135903fe05b814d023a048c1ac818301fe007c42d816b135a04fe09a82e8825f053405c834f150504260558108807f00fc0014127806a145c19e4109894e14f4003405986c6016207ec3f3054212ea070c229087e08a41ce822909521584060823d06ce16aa06dc1af0c3e0d9431240c188ca08f41e740bd869e15f2055c297000d028e1c28266811b09140b24059824e016200bc2d3002d01d61b386fc80cb01d40328175045a150c0fe808d00ea01940cb80bb014612ec0298359054609e415d40a380ea07f40328175045a150c1e6406583fe0192034c41300d21292043c1c501610196051807500ca01ce0ba80aa80cb028c03a81fd032e019415487cf06821f52032c07503fa028c0328087035a2264039853f02ad021e032807503fa065c187820101b60594051800908ca09540ab80bd01f2021c488821712bd02f60cb81fd08f2152406082a307ae0f6c1f181f30746002c23981d880cb028c05e846506be01d40fe815700e612440328389029d02f6051800903fa02f419184670a0a25ec1608157043a152423d82a3082e0f5a06dc1c50eb1031e0a3811c8157065c0b280ab0162003406440ab882605940ee84ba814701d423280a301b6104c055897f055a1262055c285069615a416c40a380ea05d410181fd0146037406d897f050a0c1c2488007018e05540b284bb015626a415181ed07ae0f6c137804108fe120409e40db8ab2001c0fe89b50445028e154833b01b501d61bd81fd014601d40708547092e014c1ac845b14320a8c07782990816140c293884281df05ec4ed40e180ea028c07080ef011a080c471841902f602dc0298199054602541eb80a9084a148407e40ef8352028a070c0610145027e04f89b4814701d40708109014626e407783cc8147042403a80e1092e002409784c7027e08fc1a1825f082e10940f280a304ea0dd40a781568147002405e825f08ce141c0c886ad01461d843d984870d91028e004825f0d5a02f42338507097a12e412180a3059a09c417d86e100ba074c1da84c8827f02f424b800904be119c28684c3058211444cc841709fa11241ba81e5027e0ea212fc46504bd04be24b82a906820ad415e832d00a2102c421812f062d042607080750a4a131c0844243801202f43568541044e17ca084c3e9092e0d2c2af83a305fe269a070c2bf0ac2007203ac1fd0722038400483e100ea0c1419a838308ce141c27184bd03fe00244728a0706e20e2c05b88e3029a059c08e84a302121ebc12187d087070e0c50343058a8e07fc03a8009060a2394233850709c612f41f2838b11c60efc00343e586da2a62182c0bf06460c121f0c1a907210e0e1938382872307f40708250866b2a641b48a068613221c1b4883885f30d841b6864885b70b6c1b883630c490b6e3b883670c410a4e404815284f7152413f800683bf18a41b3878c833b02cc20c821082a708040598293097503860fe81df08ca09ec0ce8053016e080c0d480e106b2126423a841502a615220cec1df06360672166c2270b11067613d819d001208a4166877706c61e3a166c39d06c616ac3ca8757066a092c2a2427b83be09ec02980b70352152415183d7085a14843af427b833a08a421f839c814f029c13d886103760be213dc27b03761eec1b087bc857f08a4152ca3106d2213213dc813103d077e0ce800903b6055c29888b9035209c411482a504f602f44f5854109c6077c27b83710d8a1df420d8a90854b0f843ba427b8c560dc43bb425f84520ca20edc08d033b15840ce8061861214bc03082a4833b00940b8c5591369058e1a58285056a0afc166849d05b5027e13d80b3138500960fe801d845208f42b5836d0b590026011809f07ca0fc41148009003a19fc1bd8556803b008c004846502c61d340b880250012007412f818586b206120b8c023003a08a4004880f010d007601280090e72076c00e4025833a008c2bb837b001308a404f83f107d6008c33e817100120d641c8825f029a109c36e40098452027c01183eb00121e5c1c8836900490e460b8809f004608a41f586db017e22543c683650ed105c6011809f07d605c21c0c359029a109a185c3910e6d076e1a980bf138106161f780ad083e148a051c8390f82042c36c409f8012008c23284af0012008c114809f0f36028c2b083690ef1028e00482290046027c3cd836d0c59027e051822907020d640048023030a027c0ed854700a6097c0d4830a849f0d6412743ef80a6053430b4185804600240c243e986961282090c12102b2136a1e0c2790a910e06004802304a1097e00e825f101e0dec1e083f107010f060118009003a097c0c2c37b12e9058e1bd818502c5097e011800907820fac12f83e186e213ca1e0c0090046097c1b8852c871718b432b8607021618d21c1c2290f0906160c28a8e86f70dec54a827d0975097e1148024803b097c00e8233101e15740ad437b82fe2a3a196c9a306820aa406d425f8466008c268822900460db4375424f850e26ca115c711064e1c82105c3591375077e31083270c45076e01187a107c21ea20adc15b0c7218320adc37113f902be19883270e39028e0118009049d) (q (ReplayFast.packedGroup 6 0x29c0154157801a0a6407ec2c70679029e00680fc80f302dc1a28130805707fc02085490056124c0208157005601e402e85610b4501e6009840107fa07040ba81ef04be068c0d8402b830e09e40ab8187043601041098007005601e413b825512ce029c0d9838f12c9029e10d805d131e0722015c041000e055c0c3821b042601e4020800702ae061c10d805d0d5e084c009808704ee263c0b7817b0056117c22c833702b20a6c0f98167014e0eb41e884e107750566003821b00ba1abc13b898f066e00440ac80a783660e3c053894882b3263c0b7897112da0d740e680dd122603a4189892d12e60564231407981de0da40ca807904ce0c22077c0ef105e20b2043c175010d084e0ab825e83e70584158846e82f70c8c2374157808205ec10981570a9209a40f98477047d055e0208549008205ec109801304d20f54003822d0492124c0ab424990c605d4453423f854610ba116c17b05de0a8c21a421384da15220f9c647035f152419b821282f706bc0bd80410782061a0bdc17b008106be0c381af138e01040c38549058e017413581c9800e168a0d7c0410a920b1c43f4187808215843ea4057917a236402b890901d622f20bdc26f0a9105be2ef85ce82af01743ef408988b20224357406384aa07242de890b12b625544a8896300c6236a0a7c5cd06c61772077c83d0a9e20e2059c22905b501060ff80b303060104528804101de053c0ab84bb04f222e20abc04100a602cc0ba820102c201040598175045a055c0a7c0b30082053c059816f093225fa0b7c041016605d4116863682af03bc029835903e502ce02080b302f6055c2a380fb00aa06720abc0ef047e055c0b78186833b06bc40b83670c8905ee020817b08de1ac40ce41f78baa092c1268752833b0f34392417b80820d64059c04114a202ca0b0c1a30369055e10880bb052d02ce0ab80b3033a05840bd816f047e061a0cec1570c6d061e0e084fa82c3010410880bb02ae14ec02a82970c6d055e02080bf13c1038604482948083038407d804102c2055c2e683710ae50586020822705b503b602a842f07a62584076890c824b17c42dd85f50b0e251c2fb40e1808218fa06dc57306da1792059c0550a7502261f5825080a308f435740418ab201041078306808301042ac8302808308040ff821106960d44020805103de10343ac81b113ca02cc0b082c71031014624c847512fe101c150404183fe08441a5835106020804070849d00821b84028898303461fe41504051840207fc0d881c108860a8420083fc808303841588051093a084419d830f06960c041a881ff0402080c24c8475024a260c0fb808901b60104137819c81b70e3c24c815504aa036c0c340898402022405981a304de097c1fb8a7a824b038402881f90361006e1db801a81c30844180820104060ae40da81a30546067206dc6af01b6049402a40db81c2092406d42a780aa29fa150c055146d090e1b387ee833f2414074891e830f061c12184b1090625120c3c19f030e2424074892281eb0a8407a80e911510a8647880eb11650a660ff829789760cdc13a42958bda08a42d7429387ea11d2141c2270c5d067e14180e9033d0a0e48d89250872247a140c5cd06de17020d5c1ab105509d610984ba84cf107443e425f85460f5a0d9c1b3030d096e04582a7057903f61a080fc84270b1c27d41b38426096c1ef88410365096e1bc886f06ee2162109c25b07be084a12dc3791105091641d836310e1090e2c283610b0506061ca8181097506a60d480068483174c2ee837d0bed08fe16384ba83cf16a42dc837d0b55040e26a83fb0592022a01ec1fd0205006600c803c82071bc40814031805e00c410841a984fe054a0c3c1870351034640680d10ef506be1b883630c9506ae1b886548353213c445837d0649061e42384ad064905f62b7881481ff16341b2859280eb06a41b9807481c303841b983650c6503863dc83670c610196032860f06c61832032c3710e15017e30e83710e3101561148055129e0176114805501c2061c0d78055045205f402f87b301c20534004879f01fe151c05b81d10eee06ac09186c706361e0c02e89b90eba0c9c3d7824b13d2228c28387a7097201940f38680835f0154114876b06ca1e3a0c3c4bf04760904340417d80aa08a40be876b01c22994302417d845201541b5879881ff12fc02ac22902fa0b6c02a8243081e06bc14380ff01c2028c42d824f029a231426989f11312004c00883c7030e02dc11f811c848708a40be815e847f07fc089413984b610f207fc17d00aa08a407f880f070d03fe09c8055035e03fc0704223817e156a0bec1af0aba0152097c98b025d01560d7817d01c20154114854705b606ae1a280b703560c6c09841ab83a2057a02ac0e1045206bc0be854705b6038411481af02fa151c02a817d035e038400481ab044505f611480e108ca04e411f817c82bf25a40af423f88ca262c412837309560aaa09cc1af04520384232823f13ee0dc409c8824847f11942aa882506ce1902111c14d016e238c08e81670152223428d42178c4e0d9c3c541af842e08a40708223035e0a92111c21704520384232851509ba0db45328824843b08ec33d41ab88aa11940d580650505085e1148a6f14b10776179897881ff053405b811d015203fa0e8c14d03a1074e14082950029) (ReplayFast.packedGroup 6 0xde02981d70a6a06d200dc36f08450026021808f010a05341ac8a3f010a010c04b8037012a011c004809f00c2119c283850b0a0a064424f897b0035027e2a984cc812f081402340958faa021402184650ace021a03cc2330e21006e0be80790035023e2328086811308cc28f408788460dbc353407986c60dbc367856f00f21fac3db87b8810b15940394075846601d2039c04300b1017628c84eb08ca0174236406984660c52031c3710cb9018622a8453065d0176232867104ca017412384ff08f608d4379405d923a0c74102819306ea0ec4533847d04961f3202cc23302b5012613083270cc1010e0fe8042801300dc0044047806e0152021c203040201541ff87c2804f12740138236805f001c0c5402b86ca1e4a012c007021100861148672803300841b98242802f001c114821d04760d8433c400d84761c6a005c2f90389001e0ff800708d612340344007800e002c2d18561000e193c005c1fd001a002c2488017016e04c41018018802f005c006827b000e011a006c007033a00340058017092225fc0158162802f001c00b8175004a129c433402582e2018a00bc00d0016131c0038017004a26ac20a80ab10cd009600380250a8e1c92012c007001a002c00b82a7044e29c4012400d83fa003200cc01902660472006c00d0ffe002a006c1ff00d2001c00680890a26168a006c069011201640178043001a150c039400d83fa001c02c8089001a02dc023c3bd06c600963c982270bb90036003802f00b2288c0218089010a08441018167004a0174006804906d2011a024c3691111011e440853310a100360238049001901763df8061106100960b38133004a289c043811d029a017411385ef0bea09642e9405d8f561ed412c878680870164017805d035e05d42a18042811300bc13d8058810f223c41587a3008e224451384610585018636b882b107620dc0f483df01390166003819d00c20162042c40f0726080410181d280b307f4003808501b60a0c1138058810b001c0ce8873005d01063738822805f01a40178561008201a60fe800a801b2244449888f150200344484063800e1c92023c7a311221f2408586e2808300bc3ff80070402027c51b402f8ffe001c4334025902e2034418882b00820bdc260808e804318f41b2864a80330e84129812d0911001e2328007038e07f40ba800b00aa101c00c83c30852176c43d8197004a0b3c4d5821b02a6060425d849500de00bc05d8155150e0d7c07c830f01ee011c03183eb02820cca00cc00703fa05d41008087000e05d41008197004a07f402a840700d200640b08021092a09d406482c704fe075416f4069800e07f402a8407001626ac0ba804380d201c405881bd010a03f402140858242048a023c92b118e244447080e7008d006600381fd00aa05d40d889770031009600381fd001601542038025135605d425381ac804b001c0fe8197004a02fc0594025810a0092043c05302c1021600381fd00aa101c4d5800a81030dd4079400783fa001a03fc45508a6214a03cc81106c60dbc3f44077883a2a42018c3450a11006e0778a910d961b5453686d8800f002c0038055006201742b0801a807b059416c4031800e0076059854701820d9c22e400780aa07fc00381db035e06b200bc42907b210a44c1808507fa137c534400780aa07fc00e84a7000e00c400b401d803a0cfc1a980bf00a604ac040803c805710a401540638452077a02ec405135501661b6879c80af00d4138838c80a301c413c84b2808320dc36b87bf02161dea015c9cf13060f6200cc40703b1004654280de801b1f240dd86e2801700ac00589b9001600ac07d80410ac213c402e8866801707fc0208549005601041c08013001a00640cb81c30082017401580fb0d5e0954005842f07a623a400880a7024a0374072890c80330104006805d005603ec35785610026095400580b7014e0c3c0288183010e0a0402e83d3085e2434076801901d20acc492896712ba254c08d87fd05aa2372028c05d01f61abc12a83d3085e0c3c4868399022a070c09280ed0032034407482b1124a25744ab811707420b9448a896501420c4c02c4019921a03ac460400d808215240068017005603ec02085490032129c433801b8452057a00bc20f02ea080c03f8299002e0252005c1ff0015006613c84050525002e01580790082002c05b814d0f49002e02085490546002c0cb800d040600ac02083d70032235443f826f022609e404a401987ae0034101842b0532051c0638123002f01dc040811280170a8c1eb800b10fe09bc020802b01f60174062827910cd002e1eb83db0082031403c802b01f610ac0a380170016006400d8329044e08a40a7401b84aa174200cc04100560f5c21583db00f2080410180c5041e03ec0a38017001600dc06e83cb02ae0acc137875b07ee11d40ec839f003e018c070825500a2067c00c843b02f900664a588d31266006c4a64017857a083c0dc807904060104062802b01f60f5c2158147006e037412a83cb022a055c00b81c7080e11d40f68103073e04f408c8019039a015c120822903cd006612a801901ea1abc0fb845907d615ba00bc03701ba095408a81f9012e0ae41358089039a005c070c0e10501005e45f895912aa256c00b88da8113095400c808901e901e60ff802b008201e40208549014f))) (q (q (ReplayFast.packedGroup 6 0x5a40fa893680d7017c017846c80bf03ec02f406780ce1a3c1b1869880cf0d841b4868c80bf07f45288067005e017a033c46f06ba11bc1b4802f06a201ac117806680d7197c118857880cf08e42c7405f80be08e4117859480bf15ec1188664805f017c07d8067005e001c035836904620d8c393406b86d21042033c05f01f6017c017800708de0d4403382310175019e2e285c680bf000c003802f00be019602d83630fc5018e24b855f0a4e086202fc05f005e001c00187e306ca21cc353405f8006001c017805d8d860d843f1405b9302173201cc53904621cf4018c3690e2d00be102805b00720ecc009802f006212441ac80b2805f0ecc01c805b00260d6c001815100ba0a7c01788b880bb0a7c41f883110760b8c1d683df00be09c445c402f84e20172009c0070026025c45c8221051200ba02fc4ed096901761b1824510ea21b43e3805d14d9016e528805a809f1074027405d899e0e3202dc0390006168a027c13909d1012e06b81488077014c025803a807300e4027834f040e0c82027c03900060d6c4678018809705b444b403980720d4c1cb403994ae2194001c1fd000600e42118233047a0d8c2c940398466000c11e8039136a0a1407f4039800600dc119823d00670d842c9400383fa000c01080650066000c1a2814d0f5a08dc02780a3011500ce01984650b86000c010839b0067000c0a8803300060084057403380c2000a00ac0d9125e0d2405680b5063e0052010c4ab13160082001c1fd0096000c130823304760d8c33140038096000c02d849106ae0192001c2330072014c02580330006008c02d8359053e0174053822b089a0eb402f84e3071a09c417e803d0d7611cc52584f880bf107427b809515221af202ec00306b208cc01183b30182141c285850509c6127c4bd805d00c6166c1b884a313d609c401e8473083e0e8c02f80810935018e1ac8405007a09c404883630e55017611980790dda1aec03b8a1080b7012c02bc6a5046628a201cc23300a606dc0f2809702ce066c0258003004600e410280930b3614c403581990a36027422a86bc8073000c0cd804b0066008c01c8053036e0d6409b81e0807301ac060850512f60f6420b805b04c600e2025c0ab006707f4019858b046628aa024c14d0172035405e4035836e08244c2848a80672114010400383fa000c01a803308ca11b401181cb0682221402484230096104c284875506e219740388067098a0262025c003011e012601a803306720fb409d4035800600dc0248003006e000c232803309560dac353403388ca000c23680350e5e00cc211836f0d4e01bc2424035800600d4232846d0046072c019842300ae018a019c04b006a1194001846d136a00cc09d404b806a000c232865d10e60f9a01ac00300ba000c01b846508da00d4025872f068d00d6001803500bb00dc024c369084500d600180a5000600dc223802313de141c27183ad08ca11b41dc8271009200d4025c36d0cb901260258020800701242ce80028093023402e866108aa000c011846506b2030c03789910092098423382f5018a141a061c08d00ba1194039836f04c2233c010408d80ba11942e1808d01560e6a046c0c300bb000c009c2090e5e14ac04b4003811a000c2b389b90041000e06380cb08a60eb41d9808d01a20d1400980d900461194064898b029a144c00182610f5a01cc165827309c6017421a840707f5032601084ab0062032406682051341031e04680d10aa6031a068c0d1011a031c0a6835901b601c4281811f136e0cf4248813e81b71194039836f108a0982068c08d018e0d640298041808226da065c233047619a2063c021011a21cc03240b380a6010441189d11431023623280b3018e262c06583dc8007000c058808d0191032e0598061018d032648e82070341031e05980af09560082059c0c9018e008c0598088819302bc063c8450156032a062c48509920a8c13c83af04de0b1c132406f80de0a24259401381b2004c1758484818707f4232807306d6170a060c2330a99018610a814502960364176808a80af11940308423110a111c034836f08ce1a9c28384e300ad02ce030806b08ce141c271823301660c2a04ac4eb0a320252059c8ad0121029e11980a680cb08cc03240af8466095a035c233015d012e422800708ca1a9c1b58036806701ac0bb804b051a030c01940ab850a0d4c18140a5846629da050c0530179019e0038035067a0b140a38071139a02ac08f403f880a0b741fd80670001000e0388405007e02c400189cd023e06f405281fb05ba112c170406d80da02cc05040bb942a28a2059c10f015a0472055c0a50ae9028610d89cf037e0052036c0b500d9004e00988ee803b08a4050801d045208cc30483670dd1029e38a83270e45028610b836d06c2189204fc229152d026e1198a32804300840fe8074804308ec04d8021013611941b9815c813708cc2328007074e15c204bc19b1005025641a830d01e100be017829c80e7178c3454047840e14a2021c43100131594004804700861194039808508d901ce004804700860214039853103c501ce0238009010a010c03981e30fca053415740858fca0dfc0cd81b5013607e2004c009078900de1198a7880130a2c1e284310012010c04440098086002413e828f011e0c8c0428043008e053401b809f0091) (ReplayFast.packedGroup 6 0xe4018801b14a21bd2015c35b0055006e0d2801a808f00ac001801d0ac21194019846506c200da021ca65001100e607180128047008c01c87448083000c412403d8006027a01dc00302b900e6001850e806f000c2df40358026295c015403380061372018c03301f600c2019c02d0b3d00c60198594805f000c2b8400580060012014c8e3029a00a40c540138012297c009802a805b1194004401381f600260098008801f003c021400d800627dc003800c805700ac001821f054900ae05d800700ce000c11282a4804f000c0c64013800e004a012c00313ed008e00186dc804302fc1aa401b8006196a00ac0030e99004e00185808017000c00e400980061fc2002c00500561db2002c79306c21e741b183670ef618bc002800903521fc2004c0b9029a048a002c005025e16da002c07101c600943f8400383fa0024005801506b60014001801b06220024005801506b60084039800300360a2c1b7801280430024005801506b6000c00d8005050e0c4200dc56309b1005600580090069002e004806b0b860d84005401384c222d2005c0230ff50026002847900060024005835b002a006c009802106de1762010c00306b6006c1b78800802b002401d80048017002c009801480371b4c41540158006020a005c009108a002a009c009000a000c528801311720a1404781ab0042184a009c00914a2000c0058a6500260174001800914a2002c0098a6504b9002e001800a80271b7c43c4009800a002407d801302f2157440580430d4e0dbc02d4013801203ec0018110801300140048179002600540218a72802b0014405800880270014004880b04190026001802f0221001600180150036004c00280090ac50016002801302a2006a009c0150026000c2b1801b004e178c0168739075500b600a8075004f00540098003101e158a011c2331425004e00d800500260d64029829f036e012c0f8825a8027006c002835900a6008c009814d03ae291c2914013802a001401180130aba0162011c0130036001400a80030bb2008c050836f0da5008e00a80030135004e00d8053000a0d6400a8003049e175c34b88b9050a008c36980130c260c9c17a854b005a05344f88747020a0dd420e80ce80470a14010c3710da5006e00a80050036000c29b84650aba05ac043401b802a001400185370062006c24b8409069a0d0417886b280370054232846d000614dc0188027088e001444280210d4e157400d4021802a11943aa8023004227a4282897b0a16127c0274031802a11940018537000a00dc35380310812018c00d4031802a11943aa8023000a000c29b803113d214144bd850b093e11b444282d1009e111a01bc0150006203c29b40318aba01a2010c015000614dc0028323052200840344015806e0054002803906b600c402480908063203c0184039802a00d400240378062001400a803506b6203c04089f2806b03ec2364031800a0054001859706b61362013c077010900861a0856c802b001400a80fb0062009c0c280208063001407d8065004f00542ae8004802b0014001801501a61d140a888fa802b000c0028015004e00c43a288fb00a6004c00188fb06b20102018c0fb0009009e0028015000601f43a280a111f50056002800301f6005432a4021901e1c9200ac36710d1001600180050042158c00a8a5b100e022200ac005004201ac2e1808b07360084002806b0b8611b4001856300121984195802308aa119c285849f00f200540ee807280130d2401384450011009e143840f069211141e34021800a01ac00184d90b8611b432783690e7222d200ac353052100160188039000a00dc2cc8056800b00142278038800b001402380050062000c29b86bf0042081c06c8215069224bc00a8205066207044c2818f004e215a002c06b006200141b580570b320a2c52786a6800b00c400185370d7e001401a805c800b000c2eb8537004601fc2a582330e3e07a419584670a16127c00284410b36176401e805d86d21b4a023c03106d201ec2118061015d00e60188003106500d61a980530e5e00d404b403180d6000c018887900be1b0a018c06b000600e43a2803100b900e6023806b00de00e402fc5990b4500e62a8828b007100c62cc8030808f024c168809300d602542cc8047040a0da43ef883b0dae20c441b805f0f7d011e2018046807b0d4c0298285080a00f204ac09300d60dac3538a550071024e03580031489022e11984ee80f308ec32c407782fe066c0d3848480df0dac1b4836d00d6000c0374021800614dc01086d280df19544158801046229942f6406b94a200bc2358473008d017e1e481e902ce073a017c00314be00bc1b48142805f1cd411885e0800707f403b806b00be00bc0018079011601bc0478073119e2a22037c66f0ace07ac1d98471031201bc360408b80be000c03c861b06ce1cc203cc07700d6017c0178003011601e40494091812222d2049c08d116a0d8c50d407980f222d4047809186de01ca047c359029a01c44e6811f015a26dc09a8205022501e65328078811b2994024408b800600bc02f893906ce286a040c37300e501de001805f00d601dc39e8a3906d61c1c532803080f301cc1b28a1a80ef017c01785c3000601dc017805f0b8601e4035836b14ca01ca03cc05f005e000c2e1836d127101de1b488b480df)) (q (ReplayFast.packedGroup 4 0x25ba002c0050016001c0068371001d002e008837100150056002800a8003000400c40118002180a007c0010e2d0036000861a80171a54000c00300aa00042328023001a1b940178373001608a4020400d8016000423280230012001c01d800f04460dc4006400f8006005a005c00300aa00042328023001e100c0b984650012000c000802300aa100c00a86e50a4600bc05683ef06d600ca000c46500060024023801d06b200040ff80b7026100060018001003a011c2328009029a0d6400a80530416011405e80b5001a0044028852b029a02c40388413135a014416e812713120fe443d40018016011c2328009011a0034000801186de00ba000c4650012000c0a6835900aa00041d98029002a26b40298011020a011405183190252144401f82d7056d000623280090016011c0ff8465002a0d640018021029a048c08e8101020e0434054804d003e0c6c03680010049008601580b90041009e1b1802a80230534029801113e1008e0138007004500b64f6802d10e6011a016c04310e6193a014c007008e007401681d1005100be232802f000e00f2015c02b01f600d4015c005000600ac01b80070e5100ae01b8007000a1a7a012c14d068a0e92010c3630049006e0038024800b089400d823b0009006e009801b004200aa00dc22f0006) (ReplayFast.packedGroup 1 0x4c5288001000621140044003804e006c00a4001800200b40018007130e0012003c00506e2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15608 : (runProg 6 (evenMask 217) (s15608,get4 s15608 0) p15608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h64 h69 h87 h89 h94 h96 h100 h104 h109 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s15608 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z5741,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u121 (R u89 Z1270 89) 121),(R u126 Z2800 126),Z4915⟩,⟨⟨(R u71 Z320 71),Z5845,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1744,Z3246,Z5098⟩,⟨⟨(R Z595 u92 92),Z7239,(R Z595 u92 92),(R Z595 u92 92)⟩,Z2177,Z3841,Z5367⟩,⟨Z907,Z2432,Z4766,Z5476⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5771,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u28 Z1397 28),Z2852,Z4956⟩,⟨⟨(R u1 Z398 1),Z6731,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u100 Z1793 100),Z3351,Z5172⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z7457,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R Z2240 u123 123),Z3986,Z5385⟩,⟨(R Z966 u87 87),Z2487,Z4798,Z5496⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5790 u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R Z2904 u54 54) u64 64),Z5014⟩,⟨⟨Z483,Z6855,Z483,Z483⟩,Z1871,Z3596,Z5206⟩,⟨⟨(R u32 Z774 32),Z7639,(R u32 Z774 32),(R u32 Z774 32)⟩,(R u100 Z2273 100),Z4334,Z5403⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R (R Z2607 u113 113) u116 116) u122 122),Z4857,Z5550⟩⟩,⟨⟨⟨Z269,(R Z5819 u109 109),Z269,Z269⟩,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R u57 Z3033 57),Z5079⟩,⟨⟨Z545,(R Z7032 u116 116),Z545,Z545⟩,(R (R Z1976 u104 104) u110 110),Z3775,(R Z5289 u109 109)⟩,⟨⟨(R u65 Z849 65),Z7793,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u62 (R u46 Z2351 46) 62),(R Z4646 u109 109),Z5430⟩,⟨(R u7 Z1146 7),Z2668,Z4883,Z5716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5753 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u121 (R u89 Z1277 89) 121),(R u126 Z2809 126),Z4937⟩,⟨⟨(R u71 Z331 71),Z5850,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u100 Z1751 100),(R (R Z3260 u123 123) u125 125),Z5141⟩,⟨⟨Z599,Z7262,Z599,Z599⟩,(R (R Z2188 u110 110) u122 122),Z3861,Z5373⟩,⟨Z912,Z2437,Z4783,Z5480⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5776,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u32 (R u28 Z1401 28) 32),Z2862,Z4960⟩,⟨⟨(R u65 Z424 65),Z6755,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u100 Z1799 100),Z3375,Z5180⟩,⟨⟨(R u71 Z733 71),Z7483,(R u71 Z733 71),(R u71 Z733 71)⟩,Z2246,Z4022,(R Z5391 u109 109)⟩,⟨Z980,(R (R Z2504 u104 104) u110 110),Z4804,Z5500⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5794 u109 109),(R Z164 u36 36),(R Z164 u36 36)⟩,(R u32 Z1554 32),(R (R Z2927 u104 104) u116 116),(R Z5030 u109 109)⟩,⟨⟨Z488,Z6950,Z488,Z488⟩,Z1909,Z3635,Z5221⟩,⟨⟨Z791,Z7686,Z791,Z791⟩,(R u100 Z2277 100),Z4366,Z5409⟩,⟨Z1077,(R (R Z2612 u116 116) u122 122),Z4862,Z5575⟩⟩,⟨⟨⟨Z289,(R Z5826 u109 109),Z289,Z289⟩,(R u65 Z1689 65),(R (R (R Z3118 u116 116) u122 122) u123 123),Z5083⟩,⟨⟨(R u28 Z552 28),Z7144,(R u28 Z552 28),(R u28 Z552 28)⟩,(R u71 Z2018 71),Z3784,(R Z5319 u109 109)⟩,⟨⟨Z877,(R Z7824 u104 104),Z877,Z877⟩,(R u62 (R u46 Z2360 46) 62),Z4735,Z5458⟩,⟨(R u32 Z1197 32),Z2675,Z4889,(R Z5727 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5763 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u126 Z2816 126),Z4945⟩,⟨⟨(R u7 Z341 7),Z5858,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1755,(R u126 Z3293 126),Z5151⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z7288 u116 116),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,Z2198,Z3868,Z5377⟩,⟨Z916,(R Z2449 u109 109),Z4790,(R Z5485 u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5781,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u32 (R u28 Z1406 28) 32),(R Z2874 u87 87),Z4968⟩,⟨⟨Z472,Z6780,Z472,Z472⟩,(R u100 Z1853 100),Z3443,Z5187⟩,⟨⟨(R u71 Z742 71),(R Z7510 u116 116),(R u71 Z742 71),(R u71 Z742 71)⟩,Z2254,Z4062,(R Z5395 u109 109)⟩,⟨(R (R Z1018 u92 92) u116 116),(R u57 Z2518 57),Z4808,Z5504⟩⟩,⟨⟨⟨(R u100 Z186 100),Z5800,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1598,(R u57 Z3019 57),Z5042⟩,⟨⟨Z503,(R Z6980 u116 116),Z503,Z503⟩,Z1925,Z3665,(R Z5269 u109 109)⟩,⟨⟨Z802,(R Z7774 u116 116),Z802,Z802⟩,(R u100 Z2282 100),Z4570,Z5420⟩,⟨(R (R Z1098 u30 30) u54 54),Z2634,Z4869,Z5581⟩⟩,⟨⟨⟨Z293,(R Z5835 u109 109),Z293,Z293⟩,Z1712,(R (R (R Z3123 u92 92) u116 116) u122 122),Z5087⟩,⟨⟨(R u28 Z558 28),Z7193,(R u28 Z558 28),(R u28 Z558 28)⟩,(R u71 Z2023 71),Z3805,Z5323⟩,⟨⟨Z894,(R Z7851 u116 116),Z894,Z894⟩,(R u62 (R u46 Z2367 46) 62),Z4748,(R Z5465 u109 109)⟩,⟨Z1227,Z2684,Z4899,(R Z5731 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5767 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u28 Z1349 28),Z2826,Z4949⟩,⟨⟨(R u71 Z365 71),Z5868,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1763,(R Z3315 u96 96),(R Z5165 u109 109)⟩,⟨⟨Z683,Z7407,Z683,Z683⟩,Z2233,Z3882,Z5381⟩,⟨Z945,Z2454,Z4794,Z5490⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5785,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u32 (R u28 Z1411 28) 32),Z2888,Z5005⟩,⟨⟨Z479,Z6790,Z479,Z479⟩,(R (R (R u100 Z1867 100) u104 104) u116 116),Z3528,Z5192⟩,⟨⟨(R u71 Z749 71),Z7602,(R u71 Z749 71),(R u71 Z749 71)⟩,Z2269,Z4278,Z5399⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R Z2581 u54 54) u58 58),Z4812,(R Z5534 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5810,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R Z1604 u87 87) u96 96),(R u57 Z3029 57),Z5057⟩,⟨⟨Z529,Z7006,Z529,Z529⟩,(R (R Z1971 u104 104) u110 110),Z3752,Z5276⟩,⟨⟨(R Z809 u96 96),(R Z7785 u116 116),(R Z809 u96 96),(R Z809 u96 96)⟩,(R u100 Z2286 100),Z4594,Z5425⟩,⟨(R Z1124 u94 94),(R (R (R Z2661 u113 113) u116 116) u123 123),(R Z4879 u109 109),Z5711⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5841,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u100 Z1739 100),(R (R Z3232 u61 61) u64 64),(R Z5094 u109 109)⟩,⟨⟨(R u28 Z566 28),(R Z7200 u116 116),(R u28 Z566 28),(R u28 Z566 28)⟩,(R u57 Z2095 57),Z3829,Z5333⟩,⟨Z903,Z2404,Z4758,Z5470⟩,⟨(R (R Z1232 u87 87) u96 96),Z2761,Z4906,Z5736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5744,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u121 (R u89 Z1271 89) 121),(R u126 Z2803 126),Z4919⟩,⟨⟨(R u71 Z322 71),Z5846,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1746,Z3257,Z5099⟩,⟨⟨(R Z596 u92 92),Z7258,(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R (R Z2183 u105 105) u110 110) u122 122),Z3854,Z5368⟩,⟨Z908,Z2433,(R Z4776 u109 109),Z5477⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5772,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u28 Z1398 28),Z2856,Z4957⟩,⟨⟨(R u65 Z415 65),Z6733,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u100 Z1794 100),Z3353,Z5173⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z7458,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z2242,Z3990,Z5387⟩,⟨(R Z969 u87 87),(R (R Z2501 u104 104) u110 110),Z4799,Z5497⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5791 u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),Z2908,Z5015⟩,⟨⟨Z484,Z6866,Z484,Z484⟩,Z1893,Z3619,Z5208⟩,⟨⟨(R u32 Z777 32),(R Z7641 u116 116),(R u32 Z777 32),(R u32 Z777 32)⟩,Z2274,Z4342,Z5405⟩,⟨(R Z1074 u69 69),(R (R (R Z2608 u113 113) u116 116) u122 122),Z4859,Z5558⟩⟩,⟨⟨⟨Z270,(R Z5820 u109 109),Z270,Z270⟩,(R u1 Z1663 1),(R u57 Z3034 57),(R Z5080 u109 109)⟩,⟨⟨Z546,Z7038,Z546,Z546⟩,(R u7 Z1981 7),Z3776,Z5301⟩,⟨⟨(R u89 (R u65 Z851 65) 89),(R Z7794 u116 116),(R u89 (R u65 Z851 65) 89),(R u89 (R u65 Z851 65) 89)⟩,(R u62 (R u46 Z2354 46) 62),Z4654,Z5454⟩,⟨(R u7 Z1148 7),Z2670,Z4886,(R Z5717 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5754,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u121 (R u89 Z1279 89) 121),(R u126 Z2812 126),Z4941⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),Z5851,(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,(R u100 Z1752 100),(R Z3261 u125 125),Z5146⟩,⟨⟨Z621,(R Z7263 u116 116),Z621,Z621⟩,Z2189,Z3862,(R Z5374 u109 109)⟩,⟨Z913,Z2444,Z4784,(R Z5481 u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5777,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u28 Z1403 28),Z2863,Z4962⟩,⟨⟨(R u89 (R u65 Z430 65) 89),Z6760,(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,Z1805,Z3422,Z5181⟩,⟨⟨(R u71 Z736 71),(R Z7484 u116 116),(R u71 Z736 71),(R u71 Z736 71)⟩,Z2248,Z4042,(R Z5392 u109 109)⟩,⟨Z999,(R (R Z2506 u104 104) u110 110),(R Z4805 u109 109),Z5501⟩⟩,⟨⟨⟨(R u100 Z183 100),Z5796,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u32 Z1557 32),(R (R Z2929 u104 104) u116 116),(R Z5034 u109 109)⟩,⟨⟨Z490,Z6955,Z490,Z490⟩,(R (R Z1919 u69 69) u109 109),Z3642,Z5225⟩,⟨⟨Z795,Z7697,Z795,Z795⟩,(R u100 Z2279 100),Z4546,Z5413⟩,⟨Z1079,Z2613,Z4863,Z5576⟩⟩,⟨⟨⟨Z290,(R Z5827 u109 109),Z290,Z290⟩,(R u65 Z1692 65),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u123 123),Z5084⟩,⟨⟨(R u28 Z554 28),Z7155,(R u28 Z554 28),(R u28 Z554 28)⟩,(R u71 Z2019 71),Z3786,Z5320⟩,⟨⟨Z882,Z7827,Z882,Z882⟩,(R u62 (R u46 Z2362 46) 62),Z4736,Z5460⟩,⟨(R u32 Z1200 32),Z2677,Z4891,(R Z5728 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5764 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1341,(R u126 Z2818 126),Z4946⟩,⟨⟨(R u71 Z361 71),Z5860,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1756,(R u126 Z3301 126),Z5152⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R Z7292 u116 116),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,Z2207,Z3875,Z5378⟩,⟨Z917,(R Z2450 u109 109),(R Z4791 u109 109),(R Z5486 u109 109)⟩⟩,⟨⟨⟨Z87,Z5782,Z87,Z87⟩,(R u32 (R u28 Z1407 28) 32),(R Z2875 u87 87),(R Z4971 u109 109)⟩,⟨⟨Z476,Z6784,Z476,Z476⟩,(R u100 Z1859 100),Z3498,Z5188⟩,⟨⟨(R u71 Z745 71),Z7513,(R u71 Z745 71),(R u71 Z745 71)⟩,Z2255,Z4114,(R Z5396 u109 109)⟩,⟨(R Z1019 u116 116),Z2560,Z4809,Z5505⟩⟩,⟨⟨⟨(R u100 Z187 100),Z5802,(R u100 Z187 100),(R u100 Z187 100)⟩,(R (R Z1600 u87 87) u96 96),(R u57 Z3020 57),Z5044⟩,⟨⟨Z514,Z6983,Z514,Z514⟩,Z1928,Z3707,Z5270⟩,⟨⟨(R Z805 u96 96),Z7775,(R Z805 u96 96),(R Z805 u96 96)⟩,(R u100 Z2283 100),Z4582,Z5421⟩,⟨(R (R Z1102 u30 30) u54 54),Z2635,Z4874,Z5586⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z5836 u109 109),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1729,(R u126 Z3201 126),Z5091⟩,⟨⟨(R u28 Z560 28),Z7195,(R u28 Z560 28),(R u28 Z560 28)⟩,Z2044,Z3806,Z5324⟩,⟨⟨Z899,(R Z7852 u116 116),Z899,Z899⟩,(R u62 (R u46 Z2368 46) 62),Z4749,Z5466⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z2740 u54 54) u61 61),Z4900,Z5732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5768,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1358,Z2827,Z4950⟩,⟨⟨(R u71 Z366 71),Z5869,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1765,Z3318,(R Z5166 u109 109)⟩,⟨⟨Z689,Z7435,Z689,Z689⟩,(R (R Z2236 u105 105) u123 123),Z3884,(R Z5382 u109 109)⟩,⟨Z952,(R u46 Z2469 46),Z4795,Z5491⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5786,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u32 (R u28 Z1412 28) 32),Z2897,Z5006⟩,⟨⟨Z480,(R Z6791 u116 116),Z480,Z480⟩,(R (R u100 Z1868 100) u116 116),Z3534,Z5198⟩,⟨⟨(R u71 Z751 71),Z7614,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u100 Z2270 100),Z4286,Z5400⟩,⟨Z1032,(R (R Z2582 u54 54) u58 58),Z4824,(R Z5543 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5815,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u32 (R u28 Z1611 28) 32),(R u57 Z3030 57),Z5073⟩,⟨⟨Z540,(R Z7007 u116 116),Z540,Z540⟩,(R (R Z1972 u104 104) u110 110),Z3758,(R Z5277 u109 109)⟩,⟨⟨(R Z810 u96 96),(R (R Z7789 u104 104) u116 116),(R Z810 u96 96),(R Z810 u96 96)⟩,Z2287,Z4602,Z5426⟩,⟨(R Z1126 u94 94),(R (R (R Z2663 u113 113) u116 116) u123 123),(R Z4880 u109 109),Z5712⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5842,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u100 Z1740 100),(R (R Z3233 u61 61) u64 64),Z5095⟩,⟨⟨Z583,Z7201,Z583,Z583⟩,(R u46 Z2141 46),Z3830,Z5363⟩,⟨Z904,Z2407,Z4761,Z5471⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z2766 u113 113) u125 125),Z4910,Z5737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z5745,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u121 (R u89 Z1274 89) 121),(R u126 Z2806 126),Z4932⟩,⟨⟨(R u71 Z327 71),Z5847,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u100 Z1749 100),(R (R Z3258 u123 123) u125 125),Z5100⟩,⟨⟨(R Z597 u92 92),(R Z7260 u104 104),(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R (R Z2185 u105 105) u110 110) u122 122),Z3858,Z5370⟩,⟨Z910,Z2434,Z4777,Z5478⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5773,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 (R u28 Z1399 28) 32),Z2857,(R Z4958 u109 109)⟩,⟨⟨(R u65 Z418 65),Z6744,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u100 Z1796 100),Z3355,Z5176⟩,⟨⟨(R u7 Z716 7),Z7460,(R u7 Z716 7),(R u7 Z716 7)⟩,Z2243,Z4010,Z5389⟩,⟨Z970,(R (R Z2502 u104 104) u110 110),Z4802,Z5498⟩⟩,⟨⟨⟨Z162,(R Z5792 u109 109),Z162,Z162⟩,(R u89 Z1484 89),Z2913,Z5019⟩,⟨⟨Z485,Z6878,Z485,Z485⟩,Z1900,Z3620,Z5212⟩,⟨⟨Z785,Z7657,Z785,Z785⟩,Z2275,Z4350,Z5406⟩,⟨(R (R Z1075 u69 69) u87 87),(R (R (R Z2610 u113 113) u116 116) u122 122),(R Z4860 u109 109),(R Z5559 u109 109)⟩⟩,⟨⟨⟨Z287,(R Z5821 u109 109),Z287,Z287⟩,(R u1 Z1666 1),Z3071,Z5081⟩,⟨⟨(R u28 Z549 28),Z7049,(R u28 Z549 28),(R u28 Z549 28)⟩,(R u7 Z1984 7),Z3778,Z5316⟩,⟨⟨(R u89 (R u65 Z854 65) 89),Z7795,(R u89 (R u65 Z854 65) 89),(R u89 (R u65 Z854 65) 89)⟩,(R u62 (R u46 Z2356 46) 62),Z4666,(R Z5456 u109 109)⟩,⟨Z1182,Z2671,Z4887,(R Z5725 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5759,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 (R u89 Z1280 89) 121),(R u126 Z2813 126),Z4942⟩,⟨⟨(R u7 Z335 7),Z5854,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u100 Z1753 100),(R u126 Z3291 126),(R Z5149 u109 109)⟩,⟨⟨Z628,Z7264,Z628,Z628⟩,Z2194,Z3864,Z5375⟩,⟨Z914,Z2446,Z4788,(R Z5482 u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5779,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u28 Z1404 28),Z2868,Z4963⟩,⟨⟨Z467,Z6761,Z467,Z467⟩,Z1817,Z3427,Z5184⟩,⟨⟨(R u71 Z739 71),(R Z7488 u116 116),(R u71 Z739 71),(R u71 Z739 71)⟩,Z2249,Z4046,(R Z5393 u109 109)⟩,⟨Z1002,(R u57 Z2509 57),Z4806,Z5502⟩⟩,⟨⟨⟨Z184,Z5797,Z184,Z184⟩,(R u32 Z1560 32),(R (R Z2930 u104 104) u116 116),Z5036⟩,⟨⟨Z491,(R Z6957 u116 116),Z491,Z491⟩,(R (R Z1923 u69 69) u109 109),Z3644,Z5234⟩,⟨⟨Z797,Z7698,Z797,Z797⟩,Z2280,Z4554,Z5415⟩,⟨Z1082,Z2623,Z4866,Z5578⟩⟩,⟨⟨⟨Z291,(R Z5830 u109 109),Z291,Z291⟩,(R u65 Z1698 65),(R (R (R Z3120 u92 92) u122 122) u123 123),Z5085⟩,⟨⟨(R u28 Z556 28),Z7167,(R u28 Z556 28),(R u28 Z556 28)⟩,(R u71 Z2021 71),Z3801,Z5321⟩,⟨⟨Z891,(R Z7832 u116 116),Z891,Z891⟩,(R u62 (R u46 Z2364 46) 62),Z4745,Z5462⟩,⟨Z1220,Z2679,Z4892,(R Z5729 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5765 u109 109),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u28 Z1346 28),Z2821,Z4947⟩,⟨⟨(R u71 Z362 71),Z5864,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1757,(R u126 Z3302 126),Z5155⟩,⟨⟨Z652,Z7369,Z652,Z652⟩,Z2210,Z3880,Z5379⟩,⟨Z940,Z2452,Z4792,(R Z5487 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5783,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u28 Z1409 28),(R Z2876 u87 87),Z4976⟩,⟨⟨Z477,Z6786,Z477,Z477⟩,(R (R (R u100 Z1865 100) u104 104) u116 116),Z3505,Z5190⟩,⟨⟨(R u71 Z746 71),Z7518,(R u71 Z746 71),(R u71 Z746 71)⟩,Z2258,Z4254,Z5397⟩,⟨(R (R Z1020 u92 92) u116 116),Z2570,Z4810,Z5506⟩⟩,⟨⟨⟨Z188,Z5806,Z188,Z188⟩,(R (R Z1601 u87 87) u96 96),(R u57 Z3021 57),Z5045⟩,⟨⟨Z522,Z6988,Z522,Z522⟩,Z1937,Z3716,Z5272⟩,⟨⟨(R Z807 u96 96),(R Z7780 u116 116),(R Z807 u96 96),(R Z807 u96 96)⟩,Z2284,Z4586,Z5422⟩,⟨Z1105,Z2658,Z4875,(R Z5709 u109 109)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z5837 u109 109),(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1734 u36 36),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),Z5092⟩,⟨⟨(R u28 Z563 28),Z7198,(R u28 Z563 28),(R u28 Z563 28)⟩,(R u57 Z2086 57),Z3823,Z5325⟩,⟨Z901,Z2401,Z4752,Z5467⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R Z2741 u54 54) u61 61),Z4901,Z5733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5769,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1392 u92 92) u123 123),Z2830,Z4951⟩,⟨⟨(R u71 Z368 71),Z5871,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1787 u36 36),Z3326,(R Z5169 u109 109)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z7440,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R (R Z2238 u105 105) u123 123),Z3885,Z5383⟩,⟨Z958,(R Z2479 u64 64),Z4796,Z5492⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5787,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u32 (R u28 Z1413 28) 32),(R (R Z2900 u54 54) u64 64),Z5010⟩,⟨⟨Z481,Z6853,Z481,Z481⟩,(R (R (R u100 Z1869 100) u104 104) u116 116),Z3591,Z5199⟩,⟨⟨Z754,(R Z7624 u104 104),Z754,Z754⟩,Z2271,Z4306,Z5401⟩,⟨Z1056,(R (R Z2585 u54 54) u58 58),Z4825,Z5544⟩⟩,⟨⟨⟨Z247,(R Z5817 u109 109),Z247,Z247⟩,(R u32 (R u28 Z1612 28) 32),(R u57 Z3031 57),Z5077⟩,⟨⟨Z543,Z7008,Z543,Z543⟩,(R (R Z1974 u104 104) u110 110),Z3762,(R Z5285 u109 109)⟩,⟨⟨(R u65 Z840 65),(R Z7790 u104 104),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u100 Z2288 100),Z4614,Z5427⟩,⟨(R Z1127 u94 94),(R (R Z2664 u116 116) u123 123),(R Z4881 u109 109),Z5714⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5843,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u100 Z1741 100),(R (R Z3234 u61 61) u64 64),Z5096⟩,⟨⟨(R Z593 u92 92),Z7220,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u46 Z2147 46),Z3833,(R Z5365 u109 109)⟩,⟨Z905,Z2413,Z4762,Z5472⟩,⟨(R u121 (R u89 Z1265 89) 121),(R (R Z2767 u113 113) u125 125),Z4911,Z5738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5750,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u121 (R u89 Z1276 89) 121),(R u126 Z2807 126),Z4934⟩,⟨⟨(R u71 Z329 71),Z5849,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u100 Z1750 100),(R (R Z3259 u123 123) u125 125),Z5138⟩,⟨⟨(R Z598 u92 92),Z7261,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R (R Z2187 u105 105) u110 110) u122 122),Z3859,Z5371⟩,⟨Z911,Z2435,Z4782,Z5479⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5774,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u32 (R u28 Z1400 28) 32),Z2859,Z4959⟩,⟨⟨(R u89 (R u65 Z421 65) 89),Z6749,(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,(R u100 Z1797 100),Z3373,Z5178⟩,⟨⟨(R u7 Z720 7),Z7464,(R u7 Z720 7),(R u7 Z720 7)⟩,Z2245,Z4014,(R Z5390 u109 109)⟩,⟨(R u28 Z978 28),(R Z2503 u110 110),Z4803,Z5499⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5793 u109 109),(R Z163 u36 36),(R Z163 u36 36)⟩,Z1553,(R (R Z2925 u104 104) u116 116),(R Z5029 u109 109)⟩,⟨⟨Z486,(R Z6879 u116 116),Z486,Z486⟩,Z1903,Z3632,Z5218⟩,⟨⟨Z788,Z7659,Z788,Z788⟩,(R u100 Z2276 100),Z4362,Z5407⟩,⟨Z1076,(R (R Z2611 u113 113) u122 122),Z4861,(R Z5564 u109 109)⟩⟩,⟨⟨⟨Z288,(R Z5822 u109 109),Z288,Z288⟩,(R u1 Z1672 1),(R (R Z3092 u58 58) u64 64),Z5082⟩,⟨⟨Z551,Z7050,Z551,Z551⟩,(R u71 Z2016 71),Z3783,Z5317⟩,⟨⟨Z864,(R Z7796 u116 116),Z864,Z864⟩,(R u62 (R u46 Z2358 46) 62),Z4670,Z5457⟩,⟨(R u32 Z1193 32),Z2673,Z4888,(R Z5726 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5761 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u89 Z1322 89),(R u126 Z2815 126),(R Z4944 u109 109)⟩,⟨⟨(R u7 Z338 7),Z5855,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u100 Z1754 100),(R u126 Z3292 126),Z5150⟩,⟨⟨Z631,Z7287,Z631,Z631⟩,Z2196,Z3866,Z5376⟩,⟨Z915,(R Z2448 u109 109),Z4789,(R Z5484 u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5780,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u32 (R u28 Z1405 28) 32),(R Z2873 u87 87),Z4964⟩,⟨⟨Z470,(R Z6762 u116 116),Z470,Z470⟩,(R u100 Z1846 100),Z3428,Z5185⟩,⟨⟨(R u71 Z740 71),Z7508,(R u71 Z740 71),(R u71 Z740 71)⟩,Z2252,Z4058,(R Z5394 u109 109)⟩,⟨Z1008,(R u57 Z2512 57),Z4807,Z5503⟩⟩,⟨⟨⟨(R u100 Z185 100),Z5799,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1592,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z5040⟩,⟨⟨Z493,Z6978,Z493,Z493⟩,Z1924,Z3649,(R Z5260 u109 109)⟩,⟨⟨Z799,Z7701,Z799,Z799⟩,Z2281,Z4562,Z5417⟩,⟨Z1088,Z2632,(R Z4868 u109 109),Z5580⟩⟩,⟨⟨⟨Z292,(R Z5831 u109 109),Z292,Z292⟩,(R (R Z1706 u105 105) u113 113),(R (R (R (R Z3121 u92 92) u116 116) u122 122) u123 123),Z5086⟩,⟨⟨Z557,Z7189,Z557,Z557⟩,(R u71 Z2022 71),Z3803,Z5322⟩,⟨⟨Z892,(R (R Z7846 u104 104) u116 116),Z892,Z892⟩,(R u62 (R u46 Z2365 46) 62),Z4746,Z5464⟩,⟨Z1221,Z2681,Z4896,(R Z5730 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5766 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u28 Z1347 28),Z2825,Z4948⟩,⟨⟨(R u71 Z363 71),Z5866,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1758,(R u126 Z3304 126),Z5163⟩,⟨⟨Z679,Z7392,Z679,Z679⟩,Z2212,Z3881,Z5380⟩,⟨Z942,(R Z2453 u109 109),Z4793,Z5488⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5784,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u28 Z1410 28),(R Z2877 u87 87),Z5002⟩,⟨⟨Z478,Z6789,Z478,Z478⟩,(R (R u100 Z1866 100) u104 104),Z3527,Z5191⟩,⟨⟨(R u71 Z748 71),(R Z7520 u116 116),(R u71 Z748 71),(R u71 Z748 71)⟩,Z2261,Z4274,Z5398⟩,⟨(R (R Z1021 u92 92) u116 116),Z2576,Z4811,Z5508⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5809,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R Z1603 u87 87) u96 96),(R u57 Z3022 57),Z5051⟩,⟨⟨Z525,(R Z6990 u116 116),Z525,Z525⟩,Z1957,Z3722,Z5275⟩,⟨⟨(R Z808 u96 96),Z7781,(R Z808 u96 96),(R Z808 u96 96)⟩,(R u100 Z2285 100),(R Z4590 u109 109),(R Z5423 u109 109)⟩,⟨Z1114,(R (R (R Z2660 u113 113) u116 116) u123 123),(R Z4876 u109 109),Z5710⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5838,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1735 u36 36),Z3211,Z5093⟩,⟨⟨(R u28 Z565 28),Z7199,(R u28 Z565 28),(R u28 Z565 28)⟩,(R u57 Z2089 57),Z3827,Z5330⟩,⟨Z902,Z2402,Z4753,Z5469⟩,⟨(R Z1231 u87 87),Z2748,Z4903,Z5735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5770,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u32 (R u28 Z1395 28) 32),Z2836,Z4955⟩,⟨⟨(R u1 Z389 1),Z5872,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1788 u36 36),Z3335,(R Z5170 u109 109)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z7456 u104 104),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R (R Z2239 u105 105) u123 123),Z3886,Z5384⟩,⟨(R Z964 u87 87),Z2486,Z4797,Z5495⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5788,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u28 Z1414 28),(R (R Z2902 u54 54) u64 64),(R Z5013 u109 109)⟩,⟨⟨Z482,(R Z6854 u116 116),Z482,Z482⟩,(R (R (R u100 Z1870 100) u104 104) u116 116),Z3594,Z5202⟩,⟨⟨Z758,Z7627,Z758,Z758⟩,Z2272,Z4330,Z5402⟩,⟨Z1067,(R (R Z2586 u54 54) u58 58),(R Z4851 u109 109),Z5549⟩⟩,⟨⟨⟨Z268,(R Z5818 u109 109),Z268,Z268⟩,(R u32 (R u28 Z1623 28) 32),(R u57 Z3032 57),Z5078⟩,⟨⟨Z544,Z7031,Z544,Z544⟩,(R Z1975 u110 110),Z3763,(R Z5288 u109 109)⟩,⟨⟨(R u89 (R u65 Z845 65) 89),(R Z7792 u116 116),(R u89 (R u65 Z845 65) 89),(R u89 (R u65 Z845 65) 89)⟩,Z2291,Z4618,Z5429⟩,⟨(R Z1128 u94 94),Z2667,(R Z4882 u109 109),Z5715⟩⟩,⟨⟨⟨(R u71 Z319 71),Z5844,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1743,Z3245,Z5097⟩,⟨⟨Z594,Z7223,Z594,Z594⟩,(R Z2160 u58 58),Z3835,Z5366⟩,⟨Z906,Z2423,Z4765,(R Z5473 u109 109)⟩,⟨(R u121 (R u89 Z1268 89) 121),(R (R Z2770 u113 113) u125 125),Z4914,Z5740⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15608 ok15608)
