import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s32869 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112159246516300) (lf 90117) (lf 90117)) (node (lf 55528894308389) (lf 116554675683368) (lf 55528894308389) (lf 55528894308389)) (node (lf 119311039013001) (lf 9150639019429028773972) (lf 119311039013001) (lf 119311039013001)) (node (lf 1974503) (lf 7674674288259443916838) (lf 1974503) (lf 1974503))) (node (node (lf 614411) (lf 131953475846196) (lf 614411) (lf 614411)) (node (lf 129205167055019) (lf 1035922479141093420) (lf 129205167055019) (lf 129205167055019)) (node (lf 131955422724240) (lf 6051198663690790535176) (lf 131955422724240) (lf 131955422724240)) (lf 3383707)) (node (node (lf 12013723795) (lf 15704342624) (lf 12013723795) (lf 12013723795)) (node (lf 12550840499) (lf 8855419040162426601526) (lf 12550840499) (lf 12550840499)) (node (lf 136903762043081) (lf 6125012663782550487052) (lf 136903762043081) (lf 136903762043081)) (lf 3375413)) (node (node (lf 15944730714125) (lf 9150566931048665137180) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416589985) (lf 963880277863219272) (lf 12416589985) (lf 12416589985)) (node (lf 1099008066820260004) (lf 828744801788035094) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3375461))) (node (node (node (lf 1204359) (lf 100066027552796) (lf 1204359) (lf 1204359)) (node (lf 1026919682161262724) (lf 136347495694376) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 129207314784459) (lf 9150666042126304673878) (lf 129207314784459) (lf 129207314784459)) (node (lf 132506990543024) (lf 7969786166841337839658) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 918828891648401540) (lf 116560715481146) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390292621) (lf 7896107282434980642868) (lf 97318390292621) (lf 97318390292621)) (node (lf 8043744303020015894674) (lf 6789140484234552836104) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3293455)) (node (node (lf 117108525670533) (lf 837755296490520604) (lf 117108525670533) (lf 117108525670533)) (node (lf 101716973740181) (lf 8043681238323460374586) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698569883) (lf 7969759128750899150860) (lf 14698569883) (lf 14698569883)) (lf 3309887)) (node (node (lf 720662262378037388) (lf 963864884028997672) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1017928978064261315) (lf 1117002666804510792) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 57731273498697) (lf 7453250302382673575962) (lf 57731273498697) (lf 57731273498697)) (lf 3441003))) (node (node (node (lf 4630683653) (lf 14227767336) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663461) (lf 819749696624312364) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323595) (lf 1080990361923141728) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007269) (lf 96764003123248) (lf 2007269) (lf 2007269))) (node (node (lf 1187857) (lf 128656283091016) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 8855473082258443518004) (lf 3288719399) (lf 3288719399)) (node (lf 1098999269854716052) (lf 828737102790721544) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 3277083)) (node (node (lf 100615985488019) (lf 6715425576528734748700) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107859607) (lf 8043744288718243676218) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288977) (lf 6272631656766815633428) (lf 6510288977) (lf 6510288977)) (lf 3162443)) (node (node (lf 1302683) (lf 900819985864507432) (lf 1302683) (lf 1302683)) (node (lf 127007083520195) (lf 9150548943038434689100) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129453998121) (lf 6272640672762163413028) (lf 62129453998121) (lf 62129453998121)) (lf 3449251))) (node (node (node (lf 1630343) (lf 11543511084) (lf 1630343) (lf 1630343)) (node (lf 31339370061833) (lf 8043699245025388494892) (lf 31339370061833) (lf 31339370061833)) (node (lf 53331750395977) (lf 1103475378200330276) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007277) (lf 118754235842622) (lf 2007277) (lf 2007277))) (node (node (lf 11879456905) (lf 136353669906516) (lf 11879456905) (lf 11879456905)) (node (lf 11216124826914795126800) (lf 8412634131997808754742) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1777753) (lf 5534689831825006821388) (lf 1777753) (lf 1777753)) (lf 3522857)) (node (node (lf 102815008792731) (lf 900805693824106524) (lf 102815008792731) (lf 102815008792731)) (node (lf 136351858475188) (lf 9150620990736868098106) (lf 136351858475188) (lf 136351858475188)) (node (lf 15504007363) (lf 792714905257377812) (lf 15504007363) (lf 15504007363)) (lf 3424597)) (node (node (lf 11208532131) (lf 954873077803057192) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964745) (lf 8855401042256591503444) (lf 48933166964745) (lf 48933166964745)) (node (lf 15772246187) (lf 891802893152731172) (lf 15772246187) (lf 15772246187)) (lf 14228185172)))) (node (node (node (node (lf 155655) (lf 119855827910746) (lf 155655) (lf 155655)) (node (lf 88255274378863047984037892) (lf 1117009263874179112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118760746303624) (lf 8855419057754612645974) (lf 118760746303624) (lf 118760746303624)) (node (lf 1925295) (lf 91266444935206) (lf 1925295) (lf 1925295))) (node (node (lf 81000833945388945089052676) (lf 112162400469046) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1053944579064430763) (lf 9150611975841031946284) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 6107619411) (lf 666607515802435592) (lf 6107619411) (lf 6107619411)) (lf 3260681)) (node (node (lf 7748434236364146507923) (lf 128658162139236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 1080963973644025910) (lf 12282388643) (lf 12282388643)) (node (lf 136354006221012) (lf 7674566187574735667212) (lf 136354006221012) (lf 136354006221012)) (lf 3506485)) (node (node (lf 1279038238836817932) (lf 1116978477548699676) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12349472928) (lf 8855401035659521736776) (lf 12349472928) (lf 12349472928)) (node (lf 57731273252903) (lf 7969930271034297679894) (lf 57731273252903) (lf 57731273252903)) (lf 3506533))) (node (node (node (lf 1597587) (lf 117658213859356) (lf 1597587) (lf 1597587)) (node (lf 56628540153895) (lf 1053968763756265512) (lf 56628540153895) (lf 56628540153895)) (node (lf 128657491853515) (lf 1080983764853325914) (lf 128657491853515) (lf 128657491853515)) (node (lf 811091) (lf 909820588183765034) (lf 811091) (lf 811091))) (node (node (lf 647185) (lf 125356808634426) (lf 647185) (lf 647185)) (node (lf 130303739125901) (lf 8486403092794760036404) (lf 130303739125901) (lf 130303739125901)) (node (lf 46734814781461) (lf 738665112659066888) (lf 46734814781461) (lf 46734814781461)) (lf 3227925)) (node (node (lf 954848892909928580) (lf 981870486713860124) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1098979476296319124) (lf 8633977048683239768122) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14832853205) (lf 7969822179145682452492) (lf 14832853205) (lf 14832853205)) (lf 3195205)) (node (node (lf 990879889489035404) (lf 1035922479140667432) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55531042086981) (lf 9150611991234194735176) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243881) (lf 972862188887408666) (lf 62129454243881) (lf 62129454243881)) (lf 3285391))) (node (node (node (lf 11074084997) (lf 15301640232) (lf 11074084997) (lf 11074084997)) (node (lf 31339370061863) (lf 7822257251347178405932) (lf 31339370061863) (lf 31339370061863)) (node (lf 121510062301325) (lf 1117024657037197408) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121147479) (lf 972874283515314224) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957261) (lf 119860458373196) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 8855274924974350483510) (lf 4228243495) (lf 4228243495)) (node (lf 12618104419557713788998) (lf 972852292208803848) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3178785)) (node (node (lf 819742003734659206) (lf 7379517370382741323804) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101167352037526) (lf 9150548933142830039098) (lf 101167352037526) (lf 101167352037526)) (node (lf 1585320401054597152) (lf 7453223277486374420500) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3342667)) (node (node (lf 10625756950164884652048) (lf 981884780365135912) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8486466154191170060422) (lf 1080976068271931468) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751488355205487591464) (lf 7674593222366639472676) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3219847))) (node (node (node (lf 79791760605864921497911300) (lf 136350985551916) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89464347826477860678582308) (lf 7896161321232462676012) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 101553310987325458780586000) (lf 134701315325990) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 991345) (lf 972891874627551300) (lf 991345) (lf 991345))) (node (node (lf 14027202705) (lf 126458199326806) (lf 14027202705) (lf 14027202705)) (node (lf 16174686383) (lf 8043735279319965663286) (lf 16174686383) (lf 16174686383)) (node (lf 53332287348809) (lf 6124985642184786214924) (lf 53332287348809) (lf 53332287348809)) (lf 3309867)) (node (node (lf 120409073885339) (lf 7896125283639350624284) (lf 120409073885339) (lf 120409073885339)) (node (lf 102816351084699) (lf 918844281589432392) (lf 102816351084699) (lf 102816351084699)) (node (lf 8634112179769926238370) (lf 909808493555908628) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490135)) (node (node (lf 11476983971) (lf 1026930672914726952) (lf 11476983971) (lf 11476983971)) (node (lf 44535120437257) (lf 9150566961834990714964) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726093) (lf 972867686445547556) (lf 15906726093) (lf 15906726093)) (lf 16107233392)))) (node (node (node (node (lf 286739) (lf 126452897726560) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 1117010363385823272) (lf 125906229436579) (lf 125906229436579)) (node (lf 50033081294923) (lf 1053959967663194198) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584161873) (lf 7674737338654227218470) (lf 7584161873) (lf 7584161873))) (node (node (lf 112710479126669) (lf 12214599734) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131685) (lf 9150666019036560490540) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698586323) (lf 6493929528659879837704) (lf 14698586323) (lf 14698586323)) (lf 3195149)) (node (node (lf 46732801122309) (lf 131956831289446) (lf 46732801122309) (lf 46732801122309)) (node (lf 6863008549520194945170) (lf 8855464076158700388406) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1794139) (lf 738667311682322444) (lf 1794139) (lf 1794139)) (lf 3277113)) (node (node (lf 121506840682651) (lf 9150620974244193681436) (lf 121506840682651) (lf 121506840682651)) (node (lf 5033730115) (lf 8486484168583169130568) (lf 5033730115) (lf 5033730115)) (node (lf 13208400238163494748198) (lf 7969714100451206758426) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3424615))) (node (node (node (lf 872488965) (lf 131951865233436) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952419553286) (lf 1117021358502264872) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921925) (lf 9150621008329054142554) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007267) (lf 7969903260431649685546) (lf 2007267) (lf 2007267))) (node (node (lf 81605370723245044590002182) (lf 136351925076026) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739076749) (lf 8412670159695316156468) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531270608053633044) (lf 747672309095251976) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3211543)) (node (node (lf 954862087519248516) (lf 1116978477548240924) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 34638441930791) (lf 918836585008037946) (lf 34638441930791) (lf 34638441930791)) (node (lf 14832803997) (lf 972854492306014220) (lf 14832803997) (lf 14832803997)) (lf 3342661)) (node (node (lf 4228128799) (lf 819754091852234792) (lf 4228128799) (lf 4228128799)) (node (lf 97926681115943860034904068) (lf 8855491107652069310536) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66528037642341) (lf 7674593220167616217120) (lf 66528037642341) (lf 66528037642341)) (lf 3391859))) (node (node (node (lf 738671712145571973) (lf 16643981352) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 57728185999399) (lf 8633913990591875072044) (lf 57728185999399) (lf 57728185999399)) (node (lf 1062963875027697804) (lf 9150666049822886068324) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7986667575) (lf 101162049634360) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288604689) (lf 136353133035596) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 7896107283534492270646) (lf 11745452199) (lf 11745452199)) (node (lf 14564384967) (lf 972852292208853000) (lf 14564384967) (lf 14564384967)) (lf 3195173)) (node (node (lf 7896026205551422750854) (lf 8412535038512355262492) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 66524279136309) (lf 1035930175722487866) (lf 66524279136309) (lf 66524279136309)) (node (lf 7181492323) (lf 6789149498030877360148) (lf 7181492323) (lf 7181492323)) (lf 3178833)) (node (node (lf 10805829789) (lf 1116992771199516712) (lf 10805829789) (lf 10805829789)) (node (lf 44535120453701) (lf 9150611993433217990732) (lf 44535120453701) (lf 44535120453701)) (node (lf 199018786078762) (lf 7969759141945038684196) (lf 199018786078762) (lf 199018786078762)) (lf 10470088732))) (node (node (node (lf 79174032212100) (lf 112162266251316) (lf 79174032212100) (lf 79174032212100)) (node (lf 58827831877675) (lf 8855392013067104190508) (lf 58827831877675) (lf 58827831877675)) (node (lf 132505178579145) (lf 16442523710) (lf 132505178579145) (lf 132505178579145)) (node (lf 3162371) (lf 936857581124190278) (lf 3162371) (lf 3162371))) (node (node (lf 1812111379) (lf 14630518874) (lf 1812111379) (lf 1812111379)) (node (lf 16174686353) (lf 8043744286519220420662) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769429) (lf 666609714825691148) (lf 66526963769429) (lf 66526963769429)) (lf 3506477)) (node (node (lf 837756402579759250) (lf 8412670146501176623132) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 102816283967642) (lf 9150503904843137646664) (lf 102816283967642) (lf 102816283967642)) (node (lf 1603338648727339076) (lf 936830093333495828) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3359067)) (node (node (lf 15235113123) (lf 1117002666804314152) (lf 15235113123) (lf 15235113123)) (node (lf 57730333810761) (lf 1080980466318442580) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175177901) (lf 6789194543922755797030) (lf 16175177901) (lf 16175177901)) (lf 116557292929064)))) (node (node (node (node (lf 1106053) (lf 131948912312331) (lf 1106053) (lf 1106053)) (node (lf 125906229436549) (lf 125351037239336) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291179273090748661770) (lf 9150611998930776129622) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177937) (lf 7969930279830390702118) (lf 16175177937) (lf 16175177937))) (node (node (lf 112711552835717) (lf 131953610063926) (lf 112711552835717) (lf 112711552835717)) (node (lf 1351106279510458404) (lf 7379535397975390371892) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14430134467) (lf 6493974564656153624584) (lf 14430134467) (lf 14430134467)) (lf 3162383)) (node (node (lf 99516339626131) (lf 136355548954736) (lf 99516339626131) (lf 99516339626131)) (node (lf 11363446580124630417428) (lf 9150666024534118629430) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14832853203) (lf 7453232280287582666764) (lf 14832853203) (lf 14832853203)) (lf 3473723)) (node (node (lf 88521223348365) (lf 837764092583575592) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161600707) (lf 1026930672914923592) (lf 14161600707) (lf 14161600707)) (node (lf 15503777959) (lf 7453232287984164061210) (lf 15503777959) (lf 15503777959)) (lf 3309929))) (node (node (node (lf 1409392645) (lf 12214255656) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 810742497369554988) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1495239061920104516) (lf 1053967664244621408) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1859763) (lf 828759095439196208) (lf 1859763) (lf 1859763))) (node (node (lf 1302663) (lf 119860189937736) (lf 1302663) (lf 1302663)) (node (lf 1062944631225090188) (lf 1035926877187604532) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098999269854716114) (lf 6789194527430081380360) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3326231)) (node (node (lf 10256777031044682629126) (lf 774704904257503260) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 93696104730989123407855654) (lf 954865382027067450) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14698602655) (lf 693635713455046676) (lf 14698602655) (lf 14698602655)) (lf 3260743)) (node (node (lf 10805829787) (lf 1035926877187244072) (lf 10805829787) (lf 10805829787)) (node (lf 98531217785703672605851654) (lf 8412670172889455689804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738601) (lf 891800694129475616) (lf 66527500738601) (lf 66527500738601)) (lf 3539315))) (node (node (node (lf 581639) (lf 109962706092076) (lf 581639) (lf 581639)) (node (lf 57727649128485) (lf 900814489917128748) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465227) (lf 134699302060040) (lf 5436465227) (lf 5436465227)) (node (lf 13872496543862660726840) (lf 972878681561825336) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10805715085) (lf 125358553464916) (lf 10805715085) (lf 10805715085)) (node (lf 26941055115281) (lf 8633977046484216512566) (lf 26941055115281) (lf 26941055115281)) (node (lf 14430134423) (lf 891787499989942280) (lf 14430134423) (lf 14430134423)) (lf 3260711)) (node (node (lf 85231410240267290920763402) (lf 837755299040804892) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416639157) (lf 8486529196882861523002) (lf 12416639157) (lf 12416639157)) (node (lf 15772459235) (lf 7674611227969055965204) (lf 15772459235) (lf 15772459235)) (lf 3293521)) (node (node (lf 2617548835) (lf 1035930175722176552) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852103) (lf 9150639015030982262860) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726059) (lf 792723701350400036) (lf 15906726059) (lf 15906726059)) (lf 12214919222))) (node (node (node (lf 109960827576454) (lf 12080382004) (lf 109960827576454) (lf 109960827576454)) (node (lf 102816082665643) (lf 981879283209945132) (lf 102816082665643) (lf 102816082665643)) (node (lf 131955422757064) (lf 6493884492663606050824) (lf 131955422757064) (lf 131955422757064)) (node (lf 3252619) (lf 972891875701358672) (lf 3252619) (lf 3252619))) (node (node (lf 10403094675) (lf 131956025983066) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 8855401025763917086774) (lf 3959857203) (lf 3959857203)) (node (lf 12691900403601495457864) (lf 7674512144379207122956) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3244337)) (node (node (lf 981886983952621714) (lf 963856088607408156) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1432179320012849198) (lf 8634031099575349706824) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1603338648727093284) (lf 747680008495218710) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3490139)) (node (node (lf 55528088969251) (lf 1080976068271767592) (lf 55528088969251) (lf 55528088969251)) (node (lf 99135754527527676485877828) (lf 8855464092651374805076) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8855504637150434525356) (lf 828753595062485030) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 100064618610742))))) (node (node (node (node (node (lf 155653) (lf 116557293027412) (lf 155653) (lf 155653)) (node (lf 55528088969221) (lf 1026937269984591912) (lf 55528088969221) (lf 55528088969221)) (node (lf 118761216090310) (lf 9150666041026793046100) (lf 118761216090310) (lf 118761216090310)) (node (lf 16175128751) (lf 7969822193439333613606) (lf 16175128751) (lf 16175128751))) (node (node (lf 1155085) (lf 136351522422836) (lf 1155085) (lf 1155085)) (node (lf 129205167022243) (lf 1053936877919010860) (lf 129205167022243) (lf 129205167022243)) (node (lf 1728595) (lf 6124985639985762959368) (lf 1728595) (lf 1728595)) (lf 3178761)) (node (node (lf 14161207443) (lf 16107044960) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 9150566945342316298294) (lf 12148170915) (lf 12148170915)) (node (lf 136903762026697) (lf 693631312589963276) (lf 136903762026697) (lf 136903762026697)) (lf 3391797)) (node (node (lf 18143888187405) (lf 1026906483659112476) (lf 18143888187405) (lf 18143888187405)) (node (lf 1507504) (lf 8412679177889687191624) (lf 1507504) (lf 1507504)) (node (lf 134156258156708) (lf 972859988790198294) (lf 134156258156708) (lf 134156258156708)) (lf 3391845))) (node (node (node (lf 1335431) (lf 102265050841116) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 1035953265466703912) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129207314768067) (lf 1026940568519573594) (lf 129207314768067) (lf 129207314768067)) (node (lf 974947) (lf 792726999885283370) (lf 974947) (lf 974947))) (node (node (lf 918828892453732493) (lf 117660227125306) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 130304007577771) (lf 8043681235024925491252) (lf 130304007577771) (lf 130304007577771)) (node (lf 1744981) (lf 738665110243147784) (lf 1744981) (lf 1744981)) (lf 3326223)) (node (node (lf 117110136348821) (lf 918820090991149084) (lf 117110136348821) (lf 117110136348821)) (node (lf 99517816152213) (lf 900822186498523194) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698504347) (lf 765688909446594572) (lf 14698504347) (lf 14698504347)) (lf 3350935)) (node (node (lf 990879889489084564) (lf 981879282806915112) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 46734412161093) (lf 8486529204579442917448) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273498665) (lf 792718203792261146) (lf 57731273498665) (lf 57731273498665)) (lf 3457387))) (node (node (node (lf 4630814725) (lf 14362001448) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174565) (lf 8412535047308448284716) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912724082829) (lf 1117019159478976608) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007253) (lf 891809490222497840) (lf 2007253) (lf 2007253))) (node (node (lf 1140957193) (lf 131954818023496) (lf 1140957193) (lf 1140957193)) (node (lf 4228259887) (lf 9150666023434607001652) (lf 4228259887) (lf 4228259887)) (node (lf 1761367) (lf 7305739390291907379208) (lf 1761367) (lf 1761367)) (lf 3293467)) (node (node (lf 118208171532435) (lf 7379508363183486566428) (lf 118208171532435) (lf 118208171532435)) (node (lf 100617327796375) (lf 963872581281824826) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287299617) (lf 6493992585651732906004) (lf 53332287299617) (lf 53332287299617)) (lf 3195211)) (node (node (lf 1302679) (lf 918834384642424872) (lf 1302679) (lf 1302679)) (node (lf 127008023060679) (lf 9150566957436944203852) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500509225) (lf 6494001601647080685604) (lf 66527500509225) (lf 66527500509225)) (lf 3473785))) (node (node (node (lf 1122313) (lf 125355869110316) (lf 1122313) (lf 1122313)) (node (lf 57728186064937) (lf 918828888426643500) (lf 57728186064937) (lf 57728186064937)) (node (lf 62127843418185) (lf 1103500666968145956) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007261) (lf 936857579513495620) (lf 2007261) (lf 2007261))) (node (node (lf 14026940553) (lf 119861129461846) (lf 14026940553) (lf 14026940553)) (node (lf 11216124826914795094032) (lf 8855355989767643299894) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332287348821) (lf 5682263784414951669772) (lf 53332287348821) (lf 53332287348821)) (lf 3162411)) (node (node (lf 120407194837147) (lf 8486403079600620503068) (lf 120407194837147) (lf 120407194837147)) (node (lf 1531963) (lf 9150639005135377612858) (lf 1531963) (lf 1531963)) (node (lf 15504007331) (lf 7969822183543728963604) (lf 15504007331) (lf 15504007331)) (lf 3473749)) (node (node (lf 11476967587) (lf 963880277192015912) (lf 11476967587) (lf 11476967587)) (node (lf 57729259986953) (lf 9150548947436481200212) (lf 57729259986953) (lf 57729259986953)) (node (lf 1062978719843958954) (lf 909817291662245924) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 1106016)))) (node (node (node (node (lf 155659) (lf 1026940568519524363) (lf 155659) (lf 155659)) (node (lf 88255274414891845003001860) (lf 981902372551442472) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 972891882211819656) (lf 9150566962934502342742) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1892527) (lf 936839987327434790) (lf 1892527) (lf 1892527))) (node (node (lf 81000834017446539126980612) (lf 116560447045686) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1053944578930204834) (lf 8634112148975479734316) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6107586627) (lf 666607518621007880) (lf 6107586627) (lf 6107586627)) (lf 3293449)) (node (node (lf 1220629) (lf 131956697071716) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 1116992771199860790) (lf 12282388627) (lf 12282388627)) (node (lf 1117012018962530504) (lf 7969714092754625363980) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3522869)) (node (node (lf 1279039888305586188) (lf 8855464061865049227292) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12349472928) (lf 9150548940839411433544) (lf 12349472928) (lf 12349472928)) (node (lf 13208400238713586335814) (lf 936831192845123606) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3539301))) (node (node (node (lf 1597603) (lf 10469769244) (lf 1597603) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 1080990361923141672) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1053962173263995074) (lf 1117012562409160794) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 811059) (lf 972870983906525226) (lf 811059) (lf 811059))) (node (node (lf 385055) (lf 126456320278586) (lf 385055) (lf 385055)) (node (lf 97318390243469) (lf 8855337974269622157364) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 6272640657369000624136) (lf 48933972254741) (lf 48933972254741)) (lf 3277077)) (node (node (lf 954862087519248530) (lf 85768349745180) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1098977826827436180) (lf 8855337977568157040698) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832853197) (lf 828739304229896204) (lf 14832853197) (lf 14832853197)) (lf 3227973)) (node (node (lf 1302559) (lf 1053936877918584872) (lf 1302559) (lf 1302559)) (node (lf 97926090784102505085681668) (lf 8634112164368642523208) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500755017) (lf 7969732118148251156512) (lf 66527500755017) (lf 66527500755017)) (lf 3408241))) (node (node (node (lf 10000375941) (lf 15435874344) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 8043618180232095678508) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323533) (lf 8855473108646722584676) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147447) (lf 972878680487870520) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731785) (lf 13690994764) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 9150422830154240180278) (lf 11879702699) (lf 11879702699)) (node (lf 14564384979) (lf 74773770518536) (lf 14564384979) (lf 14564384979)) (lf 3211553)) (node (node (lf 963857191810515078) (lf 7822239228152575868956) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 100617260679318) (lf 981886979791339578) (lf 100617260679318) (lf 100617260679318)) (node (lf 1859683) (lf 7674584206371291693076) (lf 1859683) (lf 1859683)) (lf 3375437)) (node (node (lf 1297089471455674396) (lf 100062001020968) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 1035945575462789254) (lf 1117004865827766348) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 108807751488355205353373736) (lf 7969741127546529169444) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3416479))) (node (node (node (lf 9740205152082650513412) (lf 100067638165556) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 89464347826474012186542088) (lf 8043735273822407524396) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 101553901283135817486237712) (lf 1103500667370799146) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 991329) (lf 114356189265988) (lf 991329) (lf 991329))) (node (node (lf 7674638256168252833928) (lf 128657222615126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879686289) (lf 954863183003811894) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769431) (lf 6272559594774731063308) (lf 66526963769431) (lf 66526963769431)) (lf 3375405)) (node (node (lf 102815008776339) (lf 918820092333621276) (lf 102815008776339) (lf 102815008776339)) (node (lf 12550815914) (lf 8412634141893413404744) (lf 12550815914) (lf 12550815914)) (node (lf 1876069) (lf 936830091722784788) (lf 1876069) (lf 1876069)) (lf 3227993)) (node (node (lf 12013854883) (lf 1035937872303685672) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745221) (lf 1026937269984690260) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726061) (lf 6494019617145101828134) (lf 15906726061) (lf 15906726061)) (lf 16644104312)))) (node (node (node (node (lf 548883) (lf 128651921014880) (lf 548883) (lf 548883)) (node (lf 99517413499013) (lf 119853210615848) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829174317131) (lf 1080981565830070358) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584161841) (lf 7969885243834116915238) (lf 7584161841) (lf 7584161841))) (node (node (lf 112711552868493) (lf 125356540198966) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131661) (lf 7379517383576880857140) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 7969669054559328321544) (lf 14295916739) (lf 14295916739)) (lf 3244301)) (node (node (lf 10182836931262867980292) (lf 136354877866086) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1482805) (lf 9150611981338590085174) (lf 1482805) (lf 1482805)) (node (lf 190221619183690) (lf 6272640659568023879692) (lf 190221619183690) (lf 190221619183690)) (lf 3359035)) (node (node (lf 86322065875085) (lf 9150638988642703196188) (lf 86322065875085) (lf 86322065875085)) (node (lf 6644342851) (lf 8634058121173113978952) (lf 6644342851) (lf 6644342851)) (node (lf 15504007367) (lf 738675008263716890) (lf 15504007367) (lf 15504007367)) (lf 3457383))) (node (node (node (lf 1409359877) (lf 136349911810076) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 1117024657037197352) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921869) (lf 9150639022727563657306) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007251) (lf 909820590197129258) (lf 2007251) (lf 2007251))) (node (node (lf 1187975) (lf 112163608428616) (lf 1187975) (lf 1187975)) (node (lf 792728653582860428) (lf 981883681256456244) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531272257522401300) (lf 7674593206973476683784) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3227927)) (node (node (lf 1237015) (lf 6641602571436743295004) (lf 1237015) (lf 1237015)) (node (lf 34638441930775) (lf 8633995063081749282874) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832738461) (lf 6051225691885624573972) (lf 14832738461) (lf 14832738461)) (lf 3162439)) (node (node (lf 2080595991) (lf 900818886352863272) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 9150639012831959007304) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 747685506053357600) (lf 62129454227529) (lf 62129454227529)) (lf 3424627))) (node (node (node (lf 73735) (lf 98967589650476) (lf 73735) (lf 73735)) (node (lf 57727112241161) (lf 9150422824656682041388) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898132620) (lf 9150639029324633423974) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2039929) (lf 7674737348549831868472) (lf 2039929) (lf 2039929))) (node (node (lf 5436088337) (lf 117661971955796) (lf 5436088337) (lf 5436088337)) (node (lf 1433771) (lf 8043681236124437119030) (lf 1433771) (lf 1433771)) (node (lf 14564384919) (lf 74773770567688) (lf 14564384919) (lf 14564384919)) (lf 3162407)) (node (node (lf 1269787) (lf 9150404801462079504412) (lf 1269787) (lf 1269787)) (node (lf 66524279136297) (lf 1053944574500405306) (lf 66524279136297) (lf 66524279136297)) (node (lf 6913024067) (lf 747678908983590932) (lf 6913024067) (lf 6913024067)) (lf 3211601)) (node (node (lf 10805813393) (lf 900822184887795752) (lf 10805813393) (lf 10805813393)) (node (lf 48933166964805) (lf 8634112166567665778764) (lf 48933166964805) (lf 48933166964805)) (node (lf 199018785882154) (lf 765702103586127908) (lf 199018785882154) (lf 199018785882154)) (lf 1105960))) (node (node (node (lf 900799099506311300) (lf 116560312827956) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 32438747488291) (lf 9150539918246993887276) (lf 32438747488291) (lf 32438747488291)) (node (lf 114912724066449) (lf 134704670769240) (lf 114912724066449) (lf 114912724066449)) (node (lf 3187075) (lf 972886378143219782) (lf 3187075) (lf 3187075))) (node (node (lf 1812127763) (lf 125358956118106) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026328720) (lf 963870382258569270) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526426865737) (lf 666609715228344332) (lf 66526426865737) (lf 66526426865737)) (lf 3522861)) (node (node (lf 981871590655615122) (lf 8855392004271011168284) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 102816283967642) (lf 954873078608461896) (lf 102816283967642) (lf 102816283967642)) (node (lf 1603338648727339044) (lf 972858890352525332) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3391835)) (node (node (lf 8338730055520019054755) (lf 954875276826345512) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852041) (lf 1117009263874277460) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676941) (lf 792724798043455526) (lf 15906676941) (lf 15906676941)) (lf 1116987274648551468)))) (node (node (node (node (lf 1204357) (lf 1117018060974129252) (lf 1204357) (lf 1204357)) (node (lf 810742502000967812) (lf 126450683084840) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99740291233317385788735498) (lf 8855473100950141190230) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177905) (lf 936839988938145830) (lf 16175177905) (lf 16175177905))) (node (node (lf 112711552966797) (lf 136351656640566) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351104630041640972) (lf 837768493180338228) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14430134419) (lf 720650714149552136) (lf 14430134419) (lf 14430134419)) (lf 3211535)) (node (node (lf 117108525670547) (lf 774704900767809564) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387137825643986964) (lf 7527172404258653405242) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832853195) (lf 747674510937079820) (lf 14832853195) (lf 14832853195)) (lf 3506491)) (node (node (lf 121506840682645) (lf 900814488306286632) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235342531) (lf 1035937872303882312) (lf 15235342531) (lf 15235342531)) (node (lf 127008761233574) (lf 7674593216869081333786) (lf 127008761233574) (lf 127008761233574)) (lf 3342697))) (node (node (node (lf 2483134469) (lf 12482723880) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 9150395803058917769260) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1495237412451287052) (lf 1080989262411497568) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1728691) (lf 96764003074096) (lf 1728691) (lf 1728691))) (node (node (lf 1433735) (lf 13422559304) (lf 1433735) (lf 1433735)) (node (lf 1062946280693858444) (lf 1053941275965521972) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002018649834406036) (lf 792708305369038856) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3162395)) (node (node (lf 10256777044238822162438) (lf 8412490002516081475612) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 93696104703966975552176150) (lf 8412670162993851039802) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1794207) (lf 7674566191972782178324) (lf 1794207) (lf 1794207)) (lf 3293511)) (node (node (lf 10805829783) (lf 1080962874132037672) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821732469624815622) (lf 9150539935839179931724) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731139051561) (lf 7969930276531855818784) (lf 57731139051561) (lf 57731139051561)) (lf 3252619))) (node (node (node (lf 1122439) (lf 116559775957036) (lf 1122439) (lf 1122439)) (node (lf 31338833158153) (lf 8412616112101741101100) (lf 31338833158153) (lf 31338833158153)) (node (lf 5436465223) (lf 1103463281961631756) (lf 5436465223) (lf 5436465223)) (node (lf 16712106200) (lf 118753161936958) (lf 16712106200) (lf 16712106200))) (node (node (lf 11879456909) (lf 126458065109076) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672361) (lf 8855337975369133785142) (lf 62125695672361) (lf 62125695672361)) (node (lf 118211661586583) (lf 7969930263337716285448) (lf 118211661586583) (lf 118211661586583)) (lf 3309863)) (node (node (lf 85232590831888008332066826) (lf 8855274910680699322396) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136901614297269) (lf 8634103149472806371386) (lf 136901614297269) (lf 136901614297269)) (node (lf 15369789635) (lf 765693307493105684) (lf 15369789635) (lf 15369789635)) (lf 3342673)) (node (node (lf 2885984291) (lf 1080966172666970152) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874311) (lf 9150666036628746534988) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307900137643) (lf 828752498369429540) (lf 130307900137643) (lf 130307900137643)) (lf 12483354682))) (node (node (node (lf 106507) (lf 125356405981236) (lf 106507) (lf 106507)) (node (lf 129204361732267) (lf 8486484153190006341676) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912656949392) (lf 7969624018563054534664) (lf 114912656949392) (lf 114912656949392)) (lf 3260675)) (node (node (lf 12013707411) (lf 136354072559706) (lf 12013707411) (lf 12013707411)) (node (lf 3557187619) (lf 9150548930943806783542) (lf 3557187619) (lf 3557187619)) (node (lf 12691900407449987481672) (lf 7969660049559096819724) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3260721)) (node (node (lf 1286173) (lf 8634040082585348653084) (lf 1286173) (lf 1286173)) (node (lf 1432179320012783646) (lf 8855392028460266979400) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 130307497681061) (lf 6494019608349008805910) (lf 130307497681061) (lf 130307497681061)) (lf 3318163)) (node (node (lf 55528894275619) (lf 1117004865827602472) (lf 55528894275619) (lf 55528894275619)) (node (lf 119311039013063) (lf 9150611997831264501844) (lf 119311039013063) (lf 119311039013063)) (node (lf 16175161575) (lf 828753595465138214) (lf 16175161575) (lf 16175161575)) (lf 1116992772206690358))))) (node (node (node (node (node (lf 286725) (lf 1026937272333533268) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 1035944469373550632) (lf 55528894341157) (lf 55528894341157)) (node (lf 972891882211819656) (lf 8412697199984778100822) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1974447) (lf 828753597881057318) (lf 1974447) (lf 1974447))) (node (node (lf 42334217805837) (lf 102266795671606) (lf 42334217805837) (lf 42334217805837)) (node (lf 837765199746654370) (lf 1080958476085887020) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5839167571) (lf 6272559592575707807752) (lf 5839167571) (lf 5839167571)) (lf 3211529)) (node (node (lf 12013756563) (lf 16643981408) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 1026920777310273590) (lf 12148170899) (lf 12148170899)) (node (lf 1117012018962530504) (lf 7674539165976971395084) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3424565)) (node (node (lf 1279039888305635348) (lf 1035913683048071196) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1507488) (lf 8486466154184659615816) (lf 1507488) (lf 1507488)) (node (lf 1892455) (lf 972859988790247446) (lf 1892455) (lf 1892455)) (lf 3424613))) (node (node (node (lf 1597575) (lf 109961632350236) (lf 1597575) (lf 1597575)) (node (lf 1026919682631049348) (lf 1080989262411497512) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 119860459299010) (lf 1035947767908532314) (lf 119860459299010) (lf 119860459299010)) (node (lf 974931) (lf 828755794488393770) (lf 974931) (lf 974931))) (node (node (lf 918828892453707908) (lf 119859250413626) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 95119232770189) (lf 900818887963639860) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972369477) (lf 7674584199774221926408) (lf 48933972369477) (lf 48933972369477)) (lf 3178773)) (node (node (lf 117110136283269) (lf 954848888546983964) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973625493) (lf 8412616119798322495546) (lf 101716973625493) (lf 101716973625493)) (node (lf 120410684874907) (lf 7969786150348663422988) (lf 120410684874907) (lf 120410684874907)) (lf 3547567)) (node (node (lf 990879889489084556) (lf 94564442800168) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55530505183301) (lf 8634103157169387765832) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642343) (lf 828747000811290650) (lf 66528037642343) (lf 66528037642343)) (lf 3506539))) (node (node (node (lf 9463472261) (lf 14630469672) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 8855256905078282829868) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793849485) (lf 1080992560946430048) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007221) (lf 7969930285327948841008) (lf 2007221) (lf 2007221))) (node (node (lf 2214731789) (lf 136352864600136) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 7379535399074901999670) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 7674674271766769500168) (lf 48934106488855) (lf 48934106488855)) (lf 3440925)) (node (node (lf 118209782145171) (lf 8412526031313100505116) (lf 118209782145171) (lf 118209782145171)) (node (lf 101167352135846) (lf 8412679170193105797178) (lf 101167352135846) (lf 101167352135846)) (node (lf 6510288929) (lf 738671706910261268) (lf 6510288929) (lf 6510288929)) (lf 3244363)) (node (node (lf 1318945) (lf 954863182198259752) (lf 1318945) (lf 1318945)) (node (lf 963880284776317062) (lf 1026932871938179148) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108807456308923179341512744) (lf 6789149506826970382372) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3539321))) (node (node (node (lf 9740061023700435124228) (lf 128654404042796) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727649128457) (lf 8855355984270085161004) (lf 57727649128457) (lf 57727649128457)) (node (lf 62128917192781) (lf 134701181108260) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941725) (lf 972886377069330500) (lf 1941725) (lf 1941725))) (node (node (lf 11879587985) (lf 14362083414) (lf 11879587985) (lf 11879587985)) (node (lf 11879702701) (lf 9150503894947532996662) (lf 11879702701) (lf 11879702701)) (node (lf 48934106603593) (lf 5903624713299868942348) (lf 48934106603593) (lf 48934106603593)) (lf 3195179)) (node (node (lf 102814874558611) (lf 8633977032190565351452) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576050203) (lf 9150666026733141884986) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772442819) (lf 828743702276407316) (lf 15772442819) (lf 15772442819)) (lf 3490133)) (node (node (lf 12013838499) (lf 981894675969933352) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852101) (lf 8412697198885266473044) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175177963) (lf 7969930278730879074340) (lf 16175177963) (lf 16175177963)) (lf 15301927012)))) (node (node (node (node (lf 286731) (lf 1117012563415990362) (lf 286731) (lf 286731)) (node (lf 99517413499043) (lf 117654187327528) (lf 99517413499043) (lf 99517413499043)) (node (lf 118761216090248) (lf 1026938369496318038) (lf 118761216090248) (lf 118761216090248)) (node (lf 131957100691630) (lf 972868784883269670) (lf 131957100691630) (lf 131957100691630))) (node (node (lf 95117487743109) (lf 117659958689846) (lf 95117487743109) (lf 95117487743109)) (node (lf 1053944579064422562) (lf 9150620983040286703660) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6107586579) (lf 6051207670890045292552) (lf 6107586579) (lf 6107586579)) (lf 3326217)) (node (node (lf 46731190509587) (lf 136354743648356) (lf 46731190509587) (lf 46731190509587)) (node (lf 12550824099) (lf 8486529194683838267446) (lf 12550824099) (lf 12550824099)) (node (lf 136354006221000) (lf 738667309266403340) (lf 136354006221000) (lf 136354006221000)) (lf 3359031)) (node (node (lf 88521223397525) (lf 9150611967044938924060) (lf 88521223397525) (lf 88521223397525)) (node (lf 1597507) (lf 981894676372734024) (lf 1597507) (lf 1597507)) (node (lf 13208400238713586335782) (lf 972859989864153110) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3359079))) (node (node (node (lf 873787397950718084) (lf 125354795368476) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811084653856798556166) (lf 1117019159478976552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128657491845314) (lf 8486529214475047567450) (lf 128657491845314) (lf 128657491845314)) (node (lf 679987) (lf 7969885246033140170794) (lf 679987) (lf 679987))) (node (node (lf 647199) (lf 128655343566906) (lf 647199) (lf 647199)) (node (lf 130304007577765) (lf 9150485879449511854132) (lf 130304007577765) (lf 130304007577765)) (node (lf 1531272257522516036) (lf 6494001586253917896712) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3326229)) (node (node (lf 954862087049461892) (lf 1026906483658653724) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098979476296204436) (lf 9150485882748046737466) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832853149) (lf 909804097522712588) (lf 14832853149) (lf 14832853149)) (lf 3260741)) (node (node (lf 2214846491) (lf 1080958476085461032) (lf 2214846491) (lf 2214846491)) (node (lf 97926681079912863791333380) (lf 8855473093253559795784) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500754985) (lf 6494001599448057430048) (lf 66527500754985) (lf 66527500754985)) (lf 3482023))) (node (node (node (lf 11074117765) (lf 15704342568) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128487) (lf 837764095133827116) (lf 57727649128487) (lf 57727649128487)) (node (lf 1062970472298815690) (lf 9150621013826612281444) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7986798679) (lf 101162049585208) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473609) (lf 128656551526476) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 7527172402059630149686) (lf 11879702695) (lf 11879702695)) (node (lf 119311441748167) (lf 891787497708224520) (lf 119311441748167) (lf 119311441748167)) (lf 3244321)) (node (node (lf 963870385950048390) (lf 7896026204447548293148) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1515577) (lf 9150566947541339553850) (lf 1515577) (lf 1515577)) (node (lf 6913040483) (lf 738671709728833556) (lf 6913040483) (lf 6913040483)) (lf 3457357)) (node (node (lf 1297089471455674384) (lf 1026920777309929512) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1035945575395639430) (lf 8486529206778466173004) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 747687705076613156) (lf 1925227) (lf 1925227)) (lf 3383707))) (node (node (node (lf 9740205152083120300038) (lf 102266661453876) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1400875) (lf 954857685445673004) (lf 1400875) (lf 1400875)) (node (lf 101553901350691461298454544) (lf 134701986414640) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 925793) (lf 118754235842628) (lf 925793) (lf 925793))) (node (node (lf 1204243) (lf 131955757547606) (lf 1204243) (lf 1204243)) (node (lf 16174686381) (lf 8486457137089800208438) (lf 16174686381) (lf 16174686381)) (node (lf 66526426882121) (lf 6493920523659648335884) (lf 66526426882121) (lf 66526426882121)) (lf 3440941)) (node (node (lf 120409073901723) (lf 9150503880653881835548) (lf 120409073901723) (lf 120409073901723)) (node (lf 12550815898) (lf 8486421118188385828936) (lf 12550815898) (lf 12550815898)) (node (lf 55531981545509) (lf 7674755343157132083220) (lf 55531981545509) (lf 55531981545509)) (lf 3277145)) (node (node (lf 15235080355) (lf 1053952271081603112) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 1035944469373648980) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177957) (lf 6789167522324991524902) (lf 16175177957) (lf 16175177957)) (lf 100059182333963)))) (node (node (node (node (lf 548899) (lf 131948912312327) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 1035947767908483112) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979623499) (lf 1117010363385905238) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454063665) (lf 891803992664358950) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 95118293049477) (lf 126456051843126) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741897609229) (lf 819754094670823476) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916691) (lf 675614717875765256) (lf 14295916691) (lf 14295916691)) (lf 3260685)) (node (node (lf 10182981046450943836164) (lf 131957099724906) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1387139475112869924) (lf 9150620988537844842550) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 190221619183642) (lf 6494001588452941152268) (lf 190221619183642) (lf 190221619183642)) (lf 3391803)) (node (node (lf 121506572230805) (lf 9150666010240467468316) (lf 121506572230805) (lf 121506572230805)) (node (lf 5033746499) (lf 8855419050058031251528) (lf 5033746499) (lf 5033746499)) (node (lf 15504007335) (lf 6272640667264605274138) (lf 15504007335) (lf 15504007335)) (lf 3178857))) (node (node (node (lf 2483101701) (lf 11543085096) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298467) (lf 6715425585324827770924) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336231399437) (lf 9150666044325327929434) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007219) (lf 7969930282029413957674) (lf 2007219) (lf 2007219))) (node (node (lf 1302673) (lf 116561655005256) (lf 1302673) (lf 1302673)) (node (lf 1062946280693907620) (lf 9150566944242804670516) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311307530389) (lf 7969741112153366380552) (lf 119311307530389) (lf 119311307530389)) (lf 3277079)) (node (node (lf 47832446984211) (lf 7379472334386467536924) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339772698647) (lf 9150503897146556252218) (lf 31339772698647) (lf 31339772698647)) (node (lf 995415378645057692) (lf 7674539170375017906196) (lf 995415378645057692) (lf 995415378645057692)) (lf 3211591)) (node (node (lf 4228112411) (lf 981883680853491752) (lf 4228112411) (lf 4228112411)) (node (lf 56630687899719) (lf 9150666034429723279432) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454227497) (lf 792721502327144480) (lf 62129454227497) (lf 62129454227497)) (lf 3473779))) (node (node (node (lf 188423) (lf 100067101294636) (lf 188423) (lf 188423)) (node (lf 31339370061861) (lf 7896107278036934131756) (lf 31339370061861) (lf 31339370061861)) (node (lf 1062970472097464460) (lf 9150666050922397696102) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8121032761) (lf 891813888269008952) (lf 8121032761) (lf 8121032761))) (node (node (lf 5436219409) (lf 119860995244116) (lf 5436219409) (lf 5436219409)) (node (lf 1433767) (lf 900819987475267638) (lf 1433767) (lf 1433767)) (node (lf 119311441649815) (lf 7674737322161552801800) (lf 119311441649815) (lf 119311441649815)) (lf 3211559)) (node (node (lf 50031738724379) (lf 7379535384781250838556) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524279119913) (lf 1080966172667281466) (lf 66524279119913) (lf 66524279119913)) (node (lf 6913024035) (lf 6494019607249497178132) (lf 6913024035) (lf 6913024035)) (lf 3244369)) (node (node (lf 88521290514576) (lf 963872580610506792) (lf 88521290514576) (lf 88521290514576)) (node (lf 57729259987013) (lf 8855473095452583051340) (lf 57729259987013) (lf 57729259987013)) (node (lf 1630361895557480490) (lf 6789194542823244169252) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 11543830572))) (node (node (node (lf 900799099506311300) (lf 117659824472116) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90068884478223274941366282) (lf 963864884700430380) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132505178579089) (lf 5460866824533992112136) (lf 132505178579089) (lf 132505178579089)) (node (lf 3195139) (lf 936859780147445834) (lf 3195139) (lf 3195139))) (node (node (lf 5570224147) (lf 126458467762266) (lf 5570224147) (lf 5570224147)) (node (lf 1466419) (lf 8412679167994082541622) (lf 1466419) (lf 1466419)) (node (lf 66526963769417) (lf 7305577262904345001996) (lf 66526963769417) (lf 66526963769417)) (lf 3178801)) (node (node (lf 981886983952629915) (lf 9150539909450900865052) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 34638576148527) (lf 8412670170690432434248) (lf 34638576148527) (lf 34638576148527)) (node (lf 13134550210374361710628) (lf 6789149499130388987926) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3440987)) (node (node (lf 1351717) (lf 112156629106728) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 8486529211176512684116) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676909) (lf 7969786164642314584102) (lf 15906676909) (lf 15906676909)) (lf 98965106982964)))) (node (node (node (node (lf 1335429) (lf 10469310492) (lf 1335429) (lf 1335429)) (node (lf 1026919682631049378) (lf 128649974775848) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 120410282221763) (lf 9150621006130030886998) (lf 120410282221763) (lf 120410282221763)) (node (lf 16174948529) (lf 972868785957175334) (lf 16174948529) (lf 16174948529))) (node (node (lf 774704907479523460) (lf 109963645616186) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1351106279510409228) (lf 7527172400960118521908) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14698569923) (lf 6125057697579801018376) (lf 14698569923) (lf 14698569923)) (lf 3244303)) (node (node (lf 117110136283283) (lf 810733698323644444) (lf 117110136283283) (lf 117110136283283)) (node (lf 1387139475112755220) (lf 7822320309438543102010) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14832853147) (lf 6789167508031340363788) (lf 14832853147) (lf 14832853147)) (lf 3244351)) (node (node (lf 121506840682637) (lf 918828887084204072) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161633475) (lf 1053952271081799752) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243941) (lf 7969741122048971030554) (lf 62129454243941) (lf 62129454243941)) (lf 3359083))) (node (node (node (lf 4630618117) (lf 13422362664) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981531652230) (lf 7379517379178834346028) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1495239061920055308) (lf 1117018059967332448) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 134155586912434) (lf 936845484885573680) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 1433759) (lf 125357748158536) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 1080962874132398132) (lf 1433647) (lf 1433647)) (node (lf 1098997070630109332) (lf 7969786148149640167432) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3195163)) (node (node (lf 10256777044239291965446) (lf 8855211860285916020764) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 101717107957927) (lf 8634031091878768312378) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761439) (lf 7969714097152671875092) (lf 1761439) (lf 1761439)) (lf 3342663)) (node (node (lf 1319071) (lf 1116991671687872552) (lf 1319071) (lf 1319071)) (node (lf 98531217821735768226848774) (lf 963882476886474828) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642313) (lf 936836690403262496) (lf 66528037642313) (lf 66528037642313)) (lf 3375481))) (node (node (node (lf 1237127) (lf 117659287601196) (lf 1237127) (lf 1237127)) (node (lf 57728185999397) (lf 8855337969871575646252) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302214727) (lf 1103500665894404116) (lf 5302214727) (lf 5302214727)) (node (lf 16712106168) (lf 108858631045182) (lf 16712106168) (lf 16712106168))) (node (node (lf 14026940557) (lf 128657088397396) (lf 14026940557) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 9150485880549023481910) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430036119) (lf 936823496263729160) (lf 14430036119) (lf 14430036119)) (lf 3326247)) (node (node (lf 85232590957989897410068490) (lf 9150422815860589019164) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622839) (lf 9150611983537613340730) (lf 16711622839) (lf 16711622839)) (node (lf 15369789603) (lf 792714902841458708) (lf 15369789603) (lf 15369789603)) (lf 3375445)) (node (node (lf 2886000675) (lf 1116994970222805032) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 963886874932985940) (lf 44535120453641) (lf 44535120453641)) (node (lf 15772442827) (lf 936838887815807012) (lf 15772442827) (lf 15772442827)) (lf 13422878792))) (node (node (node (lf 221195) (lf 126455917625396) (lf 221195) (lf 221195)) (node (lf 102815948431523) (lf 9150566939844758159404) (lf 102815948431523) (lf 102815948431523)) (node (lf 1080978823225868432) (lf 630578721601978376) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 3318163)) (node (node (lf 14161191059) (lf 15301640288) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 981884780768084022) (lf 3959873587) (lf 3959873587)) (node (lf 119311441764553) (lf 666609717644263436) (lf 119311441764553) (lf 119311441764553)) (lf 3309873)) (node (node (lf 18143888236565) (lf 8855401011470265925660) (lf 18143888236565) (lf 18143888236565)) (node (lf 1432179319744348190) (lf 9150539933640156676168) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 134156258156770) (lf 7453250300183650320406) (lf 134156258156770) (lf 134156258156770)) (lf 3408225)) (node (node (lf 29140078370853) (lf 963886874261880872) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455614601) (lf 8855473099850629562452) (lf 114912455614601) (lf 114912455614601)) (node (lf 1974507) (lf 7305739406784581795878) (lf 1974507) (lf 1974507)) (lf 954873077803057159))))) (node (node (node (node (node (lf 548869) (lf 1117009264881107028) (lf 548869) (lf 548869)) (node (lf 88253503491431971867082756) (lf 1080980466318344232) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114362699792520) (lf 8486484176279750525014) (lf 114362699792520) (lf 114362699792520)) (node (lf 1925351) (lf 972868784883220518) (lf 1925351) (lf 1925351))) (node (node (lf 80999653353768227677749252) (lf 109963377180726) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1053937981860438178) (lf 1116987273641721900) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 6107603027) (lf 6493920521460625080328) (lf 6107603027) (lf 6107603027)) (lf 3227913)) (node (node (lf 14161240211) (lf 126459138850916) (lf 14161240211) (lf 14161240211)) (node (lf 12550856883) (lf 1053942375477149750) (lf 12550856883) (lf 12550856883)) (node (lf 119311374647496) (lf 7969687071156861091852) (lf 119311374647496) (lf 119311374647496)) (lf 3473717)) (node (node (lf 1279039888305635340) (lf 1080949679992864796) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1441952) (lf 8634040106774604464200) (lf 1441952) (lf 1441952)) (node (lf 57731273482279) (lf 891795196571336726) (lf 57731273482279) (lf 57731273482279)) (lf 3457381))) (node (node (node (lf 1335443) (lf 116558702215196) (lf 1335443) (lf 1335443)) (node (lf 30239724216359) (lf 1117018059967332392) (lf 30239724216359) (lf 30239724216359)) (node (lf 128656552321218) (lf 1053962166686449754) (lf 128656552321218) (lf 128656552321218)) (node (lf 974899) (lf 828755796904312874) (lf 974899) (lf 974899))) (node (node (lf 253969) (lf 12483035194) (lf 253969) (lf 253969)) (node (lf 130303739125925) (lf 8412616116499787612212) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933972369429) (lf 7969732104954111623176) (lf 48933972369429) (lf 48933972369429)) (lf 3195157)) (node (node (lf 810733704834072708) (lf 963856087935942684) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1098979476296319140) (lf 8486403096093294919738) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 990912328639266970) (lf 792710507210866700) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178821)) (node (node (lf 990878240020267148) (lf 1026915279751708712) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042054213) (lf 8855464086054305038408) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454243913) (lf 936833391868379162) (lf 62129454243913) (lf 62129454243913)) (lf 3539307))) (node (node (node (lf 10000343173) (lf 786472) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241189) (lf 9150404810258172526636) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871693) (lf 1117021358502264928) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147495) (lf 936845486496284720) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473613) (lf 117661435084876) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 837769592691966006) (lf 4228243499) (lf 4228243499)) (node (lf 47834326425623) (lf 828737105206640648) (lf 47834326425623) (lf 47834326425623)) (lf 3490077)) (node (node (lf 118209782210711) (lf 6863008536317934354460) (lf 118209782210711) (lf 118209782210711)) (node (lf 101167352135830) (lf 8855401027962940342330) (lf 101167352135830) (lf 101167352135830)) (node (lf 6510223393) (lf 738671707312914452) (lf 6510223393) (lf 6510223393)) (lf 3260747)) (node (node (lf 1297054836638056464) (lf 963870381587218472) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1035937878814244998) (lf 1035940071327137868) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108807751456828358694338600) (lf 7453232293481722200100) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3187075))) (node (node (node (lf 9740205138888510980100) (lf 131952938975276) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 57728185999369) (lf 9150503889449974857772) (lf 57728185999369) (lf 57728185999369)) (node (lf 62128917192777) (lf 1103483074916057126) (lf 62128917192777) (lf 62128917192777)) (node (lf 16376496348) (lf 108858631045188) (lf 16376496348) (lf 16376496348))) (node (node (lf 14027071633) (lf 125358687682646) (lf 14027071633) (lf 14027071633)) (node (lf 132503030849709) (lf 7896161326730020814902) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426882133) (lf 6051198665889813790732) (lf 66526426882133) (lf 66526426882133)) (lf 3244331)) (node (node (lf 120407060603027) (lf 9150485866255372320796) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414162721943142426) (lf 7896125307828606435400) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772442787) (lf 81370840285204) (lf 15772442787) (lf 15772442787)) (lf 3539285)) (node (node (lf 15235063971) (lf 109957605818408) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874309) (lf 8486484175180238897236) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726117) (lf 936838889426518052) (lf 15906726117) (lf 15906726117)) (lf 15436144742)))) (node (node (node (node (lf 548875) (lf 125353386082400) (lf 548875) (lf 548875)) (node (lf 125905692565667) (lf 1026938369496236072) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 1035945568885276758) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 91266444984358) (lf 1974385) (lf 1974385))) (node (node (lf 95118293082253) (lf 119858981978166) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 9150638997438796218412) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 6124994647185017716744) (lf 14430150867) (lf 14430150867)) (lf 3178765)) (node (node (lf 46732801187861) (lf 128658296356966) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824083) (lf 8634103147273783115830) (lf 12550824083) (lf 12550824083)) (node (lf 136354006204616) (lf 7969732107153134878732) (lf 136354006204616) (lf 136354006204616)) (lf 3424567)) (node (node (lf 88521223397517) (lf 8634112140179386712092) (lf 88521223397517) (lf 88521223397517)) (node (lf 4765294659) (lf 8412697192288196706376) (lf 4765294659) (lf 4765294659)) (node (lf 108203214755541699262988326) (lf 7674566195271317061658) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3408231))) (node (node (node (lf 1089541) (lf 128653330300956) (lf 1089541) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 1080992560946429992) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 9150612001129799385178) (lf 1679437) (lf 1679437)) (node (lf 1666396739890462770) (lf 7674755355251759988778) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 647215) (lf 131953878499386) (lf 647215) (lf 647215)) (node (lf 130304007577741) (lf 918833286473154612) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531272257522515988) (lf 6789149491433807593480) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3162391)) (node (node (lf 7822230220957683957892) (lf 1053928081825529884) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1499191) (lf 7896125300132025040954) (lf 1499191) (lf 1499191)) (node (lf 14832804045) (lf 936825695286984716) (lf 14832804045) (lf 14832804045)) (lf 3293509)) (node (node (lf 2214846487) (lf 1116987273641295912) (lf 2214846487) (lf 2214846487)) (node (lf 97926681115941660810297348) (lf 9150620998433449492552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273269289) (lf 6789149504627947126816) (lf 57731273269289) (lf 57731273269289)) (lf 3359091))) (node (node (node (lf 11074183301) (lf 16107044904) (lf 11074183301) (lf 11074183301)) (node (lf 31338833174537) (lf 8412553061706957799468) (lf 31338833174537) (lf 31338833174537)) (node (lf 990906280989769868) (lf 9150639028225121796196) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7986798647) (lf 936849882932084792) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957257) (lf 131955086458956) (lf 5435957257) (lf 5435957257)) (node (lf 1450159) (lf 7822320307239519846454) (lf 1450159) (lf 1450159)) (node (lf 119311441748119) (lf 936823494653018120) (lf 119311441748119) (lf 119311441748119)) (lf 3277089)) (node (node (lf 963870386419851398) (lf 819740900531290140) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 31339772813353) (lf 1026922976333529146) (lf 31339772813353) (lf 31339772813353)) (node (lf 7181475939) (lf 6494001592850987663380) (lf 7181475939) (lf 7181475939)) (lf 3490125)) (node (node (lf 1297089471455658000) (lf 1053942375476805672) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1646665) (lf 8855464088253328293964) (lf 1646665) (lf 1646665)) (node (lf 199018786078794) (lf 7453250307880231714852) (lf 199018786078794) (lf 199018786078794)) (lf 3178881))) (node (node (node (lf 110510650499205) (lf 109963242962996) (lf 110510650499205) (lf 110510650499205)) (node (lf 32438613270563) (lf 8412670155297269645356) (lf 32438613270563) (lf 32438613270563)) (node (lf 101553901350691461164236816) (lf 134702523285560) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 211114286514272) (lf 7969930297422576746566) (lf 211114286514272) (lf 211114286514272))) (node (node (lf 1543675923) (lf 136353804124246) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833297) (lf 9150539923744552026166) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287332425) (lf 6789068428839538032652) (lf 53332287332425) (lf 53332287332425)) (lf 3457325)) (node (node (lf 120409073868947) (lf 954848889352650780) (lf 120409073868947) (lf 120409073868947)) (node (lf 12550750362) (lf 8855355999663247949896) (lf 12550750362) (lf 12550750362)) (node (lf 57731139018789) (lf 7969930269934786052116) (lf 57731139018789) (lf 57731139018789)) (lf 3342681)) (node (node (lf 12013887651) (lf 1080973869248479272) (lf 12013887651) (lf 12013887651)) (node (lf 57729259970569) (lf 1053958868151566420) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177933) (lf 7453250308979743342630) (lf 16175177933) (lf 16175177933)) (lf 109955994943499)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131950455947360) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 1117012562409111592) (lf 125905692565637) (lf 125905692565637)) (node (lf 99739700883462732043010058) (lf 8486529212276024311894) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657386792259289136) (lf 909818391173873702) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 112710479093893) (lf 128655075131446) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055082509) (lf 8412535051706494795828) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698602707) (lf 6125039683181291503624) (lf 14698602707) (lf 14698602707)) (lf 3326221)) (node (node (lf 10182981059645083369476) (lf 136355146301546) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1387139475112869908) (lf 9150639002936354357302) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1558295504352788506) (lf 6789149493632830849036) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3440955)) (node (node (lf 121506572230797) (lf 819749693805658152) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624729795) (lf 9150566955237920948296) (lf 13624729795) (lf 13624729795)) (node (lf 127008828350631) (lf 6789149501329412243482) (lf 127008828350631) (lf 127008828350631)) (lf 3228009))) (node (node (node (lf 4630585349) (lf 12080021544) (lf 4630585349) (lf 4630585349)) (node (lf 819750800901554310) (lf 8043591158634331406380) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388872717) (lf 1035953265466703968) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 972870984980430890) (lf 1859795) (lf 1859795))) (node (node (lf 1433745) (lf 117661166649416) (lf 1433745) (lf 1433745)) (node (lf 1062946280693907596) (lf 1026919677798645812) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510599237781) (lf 747672311913824264) (lf 121510599237781) (lf 121510599237781)) (lf 3293463)) (node (node (lf 10256632915856606773254) (lf 7895981168451274506268) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307581975) (lf 7896161328929044070458) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794263) (lf 7969687075554907602964) (lf 1794263) (lf 1794263)) (lf 3227975)) (node (node (lf 4228112407) (lf 98962489376808) (lf 4228112407) (lf 4228112407)) (node (lf 98530627489893313900199942) (lf 954875277631717452) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 828750299346173984) (lf 66527500738633) (lf 66527500738633)) (lf 3506547))) (node (node (node (lf 319495) (lf 102266124582956) (lf 319495) (lf 319495)) (node (lf 26940786647049) (lf 8043681230626878980140) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062970472298815628) (lf 9150666053121420951658) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 66527500640313) (lf 936849884542795832) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9731940489) (lf 14227865684) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 8412616117599299239990) (lf 1450033) (lf 1450033)) (node (lf 14430134471) (lf 7969885227341442498568) (lf 14430134471) (lf 14430134471)) (lf 3227943)) (node (node (lf 50031738707987) (lf 7896044218846057807900) (lf 50031738707987) (lf 50031738707987)) (node (lf 1405154423445291048) (lf 1116994970223116346) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 15504023779) (lf 765693305077186580) (lf 15504023779) (lf 15504023779)) (lf 3260753)) (node (node (lf 1335331) (lf 102261024309288) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 9150621000632472748108) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 7969786163542802956324) (lf 15906726091) (lf 15906726091)) (lf 12080701492))) (node (node (node (lf 109960357789828) (lf 119858847760436) (lf 109960357789828) (lf 109960357789828)) (node (lf 90068884532267569981440010) (lf 9150548925446248644652) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132505178546321) (lf 6124949611188743929864) (lf 132505178546321) (lf 132505178546321)) (node (lf 3227907) (lf 972888577166475338) (lf 3227907) (lf 3227907))) (node (node (lf 10134659219) (lf 128657491050586) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 8486466144289054965814) (lf 3691421747) (lf 3691421747)) (node (lf 12691792317210438565960) (lf 7453151215494289850380) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3211569)) (node (node (lf 981886983818403986) (lf 8043744272225569259548) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11732412989545260630046) (lf 8486457146985404858440) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1603336999258325028) (lf 7969741119849947774998) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473755)) (node (node (lf 29139809902627) (lf 1026932871938015272) (lf 29139809902627) (lf 29139809902627)) (node (lf 57730333745161) (lf 8634103163766457532500) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906480301) (lf 792724800862027814) (lf 15906480301) (lf 15906480301)) (lf 1116991672695062580)))) (node (node (node (node (lf 1597573) (lf 94568469331996) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 131948912312360) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129206375243971) (lf 9150639020528540401750) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507057660081) (lf 7453277332776530870314) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 918820095555379332) (lf 112162668904506) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318390292645) (lf 7822320306140008218676) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 6493992579054663139336) (lf 14698569875) (lf 14698569875)) (lf 3260687)) (node (node (lf 99516339626117) (lf 819740897712603164) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973740197) (lf 7896107285733515526202) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569931) (lf 7453250294686092181516) (lf 14698569931) (lf 14698569931)) (lf 3277119)) (node (node (lf 121506572181645) (lf 954857684640038952) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235375299) (lf 1080973869248675912) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755045) (lf 747682207518474266) (lf 66527500755045) (lf 66527500755045)) (lf 3391851))) (node (node (node (lf 2483200005) (lf 13690830888) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 8043600165833586163756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510062301387) (lf 1053968763756265568) (lf 121510062301387) (lf 121510062301387)) (node (lf 2040053) (lf 972874282441408560) (lf 2040053) (lf 2040053))) (node (node (lf 95668115996806) (lf 126457259802696) (lf 95668115996806) (lf 95668115996806)) (node (lf 3288719403) (lf 1116991671688233012) (lf 3288719403) (lf 3288719403)) (node (lf 1098999269653364884) (lf 792708308187611144) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3244315)) (node (node (lf 84023517546408279781031942) (lf 9150359765465805717532) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107957911) (lf 9150539925943575281722) (lf 101717107957911) (lf 101717107957911)) (node (lf 14631485598) (lf 6125057704176870785044) (lf 14631485598) (lf 14631485598)) (lf 3490121)) (node (node (lf 10671579287) (lf 837769590141796392) (lf 10671579287) (lf 10671579287)) (node (lf 118210990497987) (lf 8855401037858544992332) (lf 118210990497987) (lf 118210990497987)) (node (lf 66528037642281) (lf 972865487422292000) (lf 66528037642281) (lf 66528037642281)) (lf 3408249))) (node (node (node (lf 1368199) (lf 119858310889516) (lf 1368199) (lf 1368199)) (node (lf 57727112224777) (lf 9150485875051465343020) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712209) (lf 134700107366420) (lf 1712209) (lf 1712209)) (node (lf 136905573990584) (lf 114356189265982) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10805715081) (lf 131955623329876) (lf 10805715081) (lf 10805715081)) (node (lf 91882494582086001678942224) (lf 918834385984782390) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 972895731106496662) (lf 972852293282758664) (lf 972895731106496662) (lf 972895731106496662)) (lf 3457321)) (node (node (lf 87421711769747) (lf 8043681221830785957916) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622837) (lf 8634112156672061128762) (lf 16711622837) (lf 16711622837)) (node (lf 15772475619) (lf 7674638249566820237332) (lf 15772475619) (lf 15772475619)) (lf 3391829)) (node (node (lf 6644129827) (lf 918844280247222312) (lf 6644129827) (lf 6644129827)) (node (lf 57730333745223) (lf 8412679184486756958292) (lf 57730333745223) (lf 57730333745223)) (node (lf 15772442795) (lf 90166933356580) (lf 15772442795) (lf 15772442795)) (lf 13691314252))) (node (node (node (lf 352267) (lf 128654940913716) (lf 352267) (lf 352267)) (node (lf 129205167038635) (lf 1026915279752134700) (lf 129205167038635) (lf 129205167038635)) (node (lf 131955422757008) (lf 5682263782215928414216) (lf 131955422757008) (lf 131955422757008)) (lf 3326211)) (node (node (lf 10403111059) (lf 15435874400) (lf 10403111059) (lf 10403111059)) (node (lf 12282405043) (lf 8412697182392592056374) (lf 12282405043) (lf 12282405043)) (node (lf 136903762043093) (lf 5682272791614206427148) (lf 136903762043093) (lf 136903762043093)) (lf 3326257)) (node (node (lf 18143888236557) (lf 9150548916650155622428) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732412989545260630046) (lf 8043744296414825070664) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 134155788370084) (lf 7969822184643240591382) (lf 134155788370084) (lf 134155788370084)) (lf 3514795)) (node (node (lf 55528357437477) (lf 981901273039798312) (lf 55528357437477) (lf 55528357437477)) (node (lf 119310502125705) (lf 9150621005030519259220) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175161519) (lf 7453313359374526644262) (lf 16175161519) (lf 16175161519)) (lf 1035937874518523976))))))
set_option maxRecDepth 524288 in
private def p32869 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1914194432d8c8a0cb2193c645064d0f2603083c8879701841e54eaf8c8a3aba7e7c39707893a6e0248e9a9cff017c73f4f0180ba3c027e6cf5b00c93c860dd805d1e413f2e03e80f102fa05627e4c56500593f1e2f486669f8b0a6c7e1c7070ddf1eb43774fc18bca18827dfc05d0376052232dc5010cb53ef616180d105b93c060228f009f7717dc2264f75836a015c19b8f748f971f2c1bf43cd80c20f327bec0e708f93d2e7a587218ef61c8236dcf7d0db51d2639187489f7311c422646bb8f8e1aea7dbc0ef026d3ed60dd80be9f670f0c26f46e58dca09da34fc05b009201d2058c69f01613c8e022805b1e453ec60248ea29d8f01247634f91808a3b1a359c0e9017d01c6011801d00e11aae3d486aa8d3b014c05880530d3a1eec3598f91026d3ebe39986829f5b1ec43c74f6f9ede073279fcf3f01613c3e1628f0e8e871f243a14fab859602fa7d4c2ef017d3e9e07281d49e8302c47a081389f4b036c7d1c05f059a02fa7d0c3e908d13e7e0da807d1f3d3c7e19b8f1e9f3f03cc19b8f569f3b00c40454679819a117433c4f9b80a60f741dc4f959f2a02c27ccc75108d53e5e06e82ba9f2b1a7434380688d471a8c0584f9380a604e27c8c32f046d3e1634387548cf309941f180530cf11a6634c80b086f70d941bd4225844a08b23e5cf8501611ec63e587b10c5d3e3e0f182ba9d5b013c7564f8d80a6091401a80649f171a1c37c4f898196092c1608f1e9f0f014c01b83ef00cd3c7e0298f4b0ef61b6c1158011000a3c7a7a5c0530d161adc7a54f3f9e7e08c27c2c69f0e3f1ea438f46e98ef61ba27c1c05d0386134c0a54f7f836a01f47bf472b8f761caa7c0c1e3056d1cf6391873c9eff0ddc0ac87211efb1dec3614ef79dee3d7234dc69b01613ca61b280b11e5205627bdc03300a6032c0be80670d4e044a7adcf5b038d3de602980c3010e019c7bbc6870d253dd607981369ee7122428a4f0580be3c1238ac7cb0e293dc602980cb035e071c09b8f6f9e861b327b6c05b008e3c027afc05b1ebd3dae3ad87230d2d3d4e06d82ab1ea53da643f88dd021e20ba7b3c2cd046d3d9638386df8f5a1b7a7b1c0b501723d12782c2cd1e091dce3e587728d431a84058475f8f961d7a7b0c2f9062d3d7e0708f449ebb0be418a4f2787163c1e06c8f068d4f1a9c3e486848da7035c36946e581623c9c37246e38f8e1b8a36bc7bb0dad3d6e36686878f761a1a7acc17d038d3d5e02a80b11e8204fa389c7cd0e253d1e3728f4705bd1a463e486909e173c2c16f4f558ae63c4e3178f130f013d4e026809c9e9f1f243724f3f9e7e1b5a79dc0571e9d1b4e022809c8cfb011402381a68ce71b4c36d86730cfa1a0c39d8f3a8e6f1a74058467981621a6434e86730cf21a0c39b8f3b9e7601a27a8c7bb0e6d3d3e0ee822c9e9b28bc13889da9e97019400181369e93021c16e86911e8f1f2437b4f45808e01c279ecf3d01613d0e3dd86b29e831acc79fc7bb0d393cf634f8eb1026d1bf633e86fc9e77001c1dc4f0783323c1a357c7c70d5d3ce602a803501963cde0328f0981623c2434146c18f521b0279ac0d907153cce0bd81c69e373c6c3694f31836604da797c6d30ce61bd416e4f2d8f8e1b4a35ec7c90d793cae0f1828c8e671f1c3994f298d7a3c9e3e4869a9e4b1b240e44f2381ae01c2790c0f702911ad635a87a90db13c7e09b80651e3b1abc78dc7c70d053c660e381131e2f1b2c78ac7c90d4d3c4e3e687ae9e2319f436d479f8f961e7a112c6db016219f4350421d843a00741124f0f83ba08aa786c0ff02f13c2e05886f51e131f1c34c4f0780960272782c1e1046d01de02d80769e07007c015821a9e03037c0384eff8c8614bc25c4eef9dde1c4a32fc64309fe197a77ec1eb03da18f2768c5331da13bee31f85030cb53be604884569def1efc381c7cb0e053bd63228ef4899319341da84c89deb0bfc1944ef383ce00b2778c04d043d1c363e6870c9ddf1f343804eed890e12ba775c52b0ccd1ece3d9862e8ec31f043b0465d8c7e19723b8c0e707151a0634087710a251c6e3bc877f0e353ba63e687709dcf18fc32d4ee58a2a3b8e31787750f821eca770c36d06de0c341434edf9dae18f276ec6c50e0b1f043824edb870e3b6617882e9017d3b5e01380290ad13b560f88ed385a60a1a768c1d301220692767c6311d1d3b3616882869d9714bc2f9844c891b121c24683ab002e1c9c3e386709d9312142564ec780b603840384323864603ec0934ec5872e1092761c4d11d4d3b061cb842c9d7f03dc0934ebd9d7a336c1ed8cd69d7b3ad466e83df19a93aee093802704413ae636987c70de93ade0e184dd0a7d3ad61f883d919b13ace39c8eb18f521ad2757c301064d079e0f281e70c790f1603083c49d5b0c94093407380b6039c20080729d570b3c05f4ea981fa1282753c1bd0a7d3a9606f81bb03a93a8e06f8ea180b601c274fc0f702513a7631f865e9d37016c07080749d3306f40ea4e9780b60ff41e34e9587fa0f12749c3fd09013a4610c821100593a3e29986669d1b1764745c2d305111e0e3e587829d13105428b4e878b3239fa742c10702e53a0e31b859b05aa08da5f0cbe117e2139c6094be189d613c45f04e81892612540164e7f83d20b4411f4e7d8912144a1fcc4e908c20fe273dc46308ce2f2a1fcc3b507f1) (ReplayFast.packedGroup 6 0xeda00bc749002d42fe07380d919f142f61ee83bca177013c09650b98b3208fa85bc6c10d2a02227c2cf8508d542d606784591e813f8e0208fe28d4f0fb425586a700cd42ce07780f319c51a9e3538114a163112c05085f108fd42be33a86849e8301547a050ad85d617dc04982b6a1570afc0ed829104e942a60df80ff02a1429e26883caa14b0abc851c0db014135de183836a8667380c1998d76a14315342b9509f890a138c257509d8f1a1e027aac54d1ea904c607c8170825704c400d812aa137124425c50998bca199a84bc397078d42562b890938efe1e82848c5ed0c41423e2ae820f0b01423606e80a0a1171c2c18a50898c72160225dc529092212ea843c75f0f0615c431484aca10b124425f5083842a0caa840c48f097941fe31b857ca0fb123c25d507b8f321baa3a5c7990e953ea62ae855b00590b9e1738fa8a0f3181405f507782460caa83ac6f3053541ce1768386a0e309fc1b5506f85f20d9a836c1e3050d41ae040807f20d3153c2ea506780ae1cec7a88f110e6e0034116506581b202fa831c01b0435418676880bea0bf14ac2934fad9f5a16327fcc1c71ff2021a82ec39507c6416e1dc8faf00d141660de905781ce02fa82ac03900aa031482887b920a71abc34750518306021a1bbc2c306ed413e01b80cd04ca0fbc034504d85861f2a825c0c7086a00f40455049806e0f5c1dc90479f5e019a822c045013d410e167861d0c1941060df80ff02e140fe2fb8454a07b1484742503b820a0c040b85039837e052281bc0c9007a10dc0454ff58bce3fd281ac40100f140ce30e84809f93159c7e45031805203ec07e83cd0b27164c31e502f8ad218f2816c38101ca3c1c0cc804b055e0aac04f9005205714bc3218666a05314c43335027879a101a812c3371fa1408e1cd83990c793ca603f82c71e511b9603f82c706ca1b927bac3371eea1ad411550218892067404f501f891e12e2388c2af0e2140763c887750a253f360228f5305563f3280dc4870a253e360ec8f8d1e3608aa80cc2ff064d405e1ff8074a02b00c41f484372027019c808cf770111403e0e18148a01b17a42f14f258d5e3c92805c5590af93ed602e8fb48c3f187c333500986ca06d40ac50078bde3a3a802c129026203ec193500389fa123c77f50018a8611a27ffc38f076d3ff6261814a9ff717bc3334ff98d221b2a7fbc22d002a0ee27fac5590bc53fce35486929fe305fc0e3435786ae3c3a7f7c6bb02b53fb621b80889fd7150c0e4467b82723ac433d419f81ba067c224809e9fd3079c10f4fe78c7e199a7f2c22d0daa1b74394873d0e460ebc1dd84e70b8d3e6634c8f989fc712ac08a4fe18a86240a7efc52f0ccd3f760f382229fb71a1c0344fd98cfe1c027ebc5891fab0e3c1dc4711889602821abc6d90e220d5a7e9c4710c413d1e15f8f4704e93f36050853303453ede3a88468945f17a42f78a2e9d9f17cc767857c8ed31da43da4f5b9eb6019a7d0c1ad02fa00cc7e64f9f8bd60ada7cec68b0dfa0b727cdc0e703a93e4e0ce866685630ac43334f8980ca3c747984f7b808e3a827bcc2c104823aee063803b052e3aea7a4c0e708f53d161d184ac9e7f01247504f3981ee3ab234ec05f0d393aee03d8f48844b015c112448d80ae3cfa245c48b091919e604086788ce701643394eb5835e3ce23e7c0cf1f411f3616182e28f930b247cf47c781e23dea3e0c07b1ef11eee0278eba8f7306bc7db47b780c21aca3d9c1af1f251eb60d78f888f53116c7cd47a380f63e723cec3f31d6901a6029806880cb014c032406b80a601aa033c05300cd01b6029806c82b301f40ac422b80ae08aa045c07b011509d603f827482b701f40ad415d80fa05721ddc05907750ee602c83b8810f01ec0434419810210621dbc059076d0ef602c83bc845f015c117423380ae08ca116c057045908c602b8230827f015409f413980aa04e209dc055027504f602a813c826f015409b44178102105a044c07b011109de03f82768837020420d465b8c7e196a3cbc05d1e891e463e087b28f0b1f043c8470f8f821c3a3bfc7c10f0919de3dd86768ed71eec3cb47418f761daa354c7bb0d511a663e386988ce31f1c33847258f8e1d02385c7250e151bce39286f28dc31c9437047798efe1de23b4c77f0ed11d963bf87648e9f1dfc3a7473f8efe1cfa363c77f0d8d1e6e3d687a28f271eb43c9474d8f5a1d323c3c7ad0f0d19fe3e6867e8f331f343ce478d8f9a1e32391c7230f351dbe391876e8eb71c8c3ad47318e461cc23bdc77b0f311db63d4876c8e231ea438846cf8f521b3a33ac7c90ce91ca63e487288da31f24368466f8f9e19ba317c7b90c5d1ed63db862e8f5f1ed4317467f8f5e18ba00bc67f002d19ee33d80168cef19dc00b46758cea005a338c671002d3f3606580531f993f461b281b5058e0dda787c0571e1d3cc607980551e613f2e0d68fca9ecf017c7b34323809e0c8a74ac0611d293a4e0718e92865719141954e8780be3a1a11bc05f046d08fe02f823e8477017c11d423980be08e211ec05f047912ee32184ba878f01841e3414980ba05220a7c05d029d054602e815080f3016c03c414d80ba05320a5c05d029515f6320857c8b0719042c1457f8c8215fa2c0c6410b01130632184c0897b190c25e44b98c8612e225fc643097d01d602d80748653)) (q (ReplayFast.packedGroup 6 0x121c25651c78a2214fa8e2c52302e5470e10d85809ff303147fc51c187ae39aa683c18302fa341a75dc2c11d75021e14b8086a33b0b04066919ca37f092c160919ca33346641f483ef1ce146f60db9186a37714ac22951b98306031404451b78a6241f28dac43501111f5e01c80c50fad46ce2be91b18c6e12fa8d7c50f1fe614328c7c3db231d1eb619b87ac81170a5c0455199a332398a3e9c2530fa546b60ec822aa3571d9c385831ca3530f7c1f58ccca34f0f8c1f08d72a32b465473283f71ccd46561f69194a34b0f5c1f183e11cd9468e0ee8224a34337ac2bc519f87c20f8c1ee8e789e770b1479d4f8d848a3e328cec1b71e3d1bde36886f6a32f33641e98cd299af465c66b519b835e07328ccc3f51ccd465e66883d519bd46561f78e72a327464c1f983f51ce5464e73783f71ce11fa63f487e2a323196433f87bca31f0f54667518d8aae16028c5c63709bd1f663ec8cb6a3131914747518785923c7a8c2c703063945de0d78ce08faf060c3eb505b8d5e04da7f9c48f1dd714bc25f47e9817219ac3f547df8bee026c22b47dd872a105a3ebc0891fe604523eac015000a416a3e8c705062902e605c845f00c2016c3e884070fb91f4632e835f0fae1f4c3f180b908be18fc02d802100321fa477584610c421f7c8bb82ed0faa199c0fe852f0a6604b43e88c8107ea35328c1c5ed0af9460601b806722ff0eb48bcc7290d09422e2a68570a0930bb41c54fd98a5643b2775c7e30fd211842f787de9c2311a4336846a9b930d7432e4dad86be197265fc5f50ccd1fa63f184670fd132f61c7904899673f6418a4c9f8482091465e4c99a116428264bc2f70402153485087e78c9e3c4a3f2c729075502e605c8ee68fb712dc33347d9848232fa05cc7d30cba02e41af835d00be006401187dd0fb2325c6e487db04421f947758e1b04521f9a64bc7dd0166018402f805b090218043f382290b5e385465b83d71c1d1f96030805f07c6094c70847db80c2017c02d8cd519ba32cc2c485bb0fce3bac3f2477d849a327a05cc65d09c2140c3e9835f0171152664b824d193108be12982651b5902e68bc865b0c7e02e40598021003204b4117877d0a920e1c29f81d50166006429681690cce42c40d3477d838a0e1a117c0b9045e14fa2a4c34d0fb61f8c2a4877d0e061f5c7ae81f503fa08043ea8fdf0fc935862968666990f358464382531a9d45f687e8f60a2f7017c02e8307069545e6030805b080d45de00c802305da086a6e4c05f00b645dc8bc8dc904a632928bcc05f00b6091c12f8cb2a2ef017c02d8cdd1c3609146f351758fb21f4c1a787d69fbf17d42c14eeb80c2017c3b4c5570b35132632687690991171e2f78fde845f18fc05d80b30c3a0bcc86b85f71dd5082e0ec87350e761b44788877b041608bc1a885c6a2e73a8400e8236a2e31a2439c83dd076e001c033437783620dda339c673045945be31b863b03e545b68a6828ca2d706fc26a814aa2d314b40d45167871e0f4c1db51658a6212e27edcfdb0ea9453e022914ea2c7007c012802b1d0212f28b0c4590862105c1d5915f8e561d128aecdb5049636ca8adc52102f1456677e8236a2af0e7c31e51558a463b128a9c10309b605428a8c193026104fe0db813ea29f035c03a514b8bba261e1cf8426902f1e6c3bb47a58f321c023bcc14b0695189632386490c961894311866b0cd2452c3d28779102e31045848c130a6e14f4614860b0c0e145428980bf188a054c20a8bc91da2261c0aa8b55229b0c1c1b6514b902e31045848c130a6e14f4614860b0c0e02fc62285cf0ba210541368bc9215a2a141388d7716a91f8643d882d021e23623e8c7d10fc2043c3eb514980ba02fa8a3c2fd02aa3b925e6c54f0aa22f328a2c48f0c79450e1e68408a283011c03b513f874e44f62a78570a27718943139100a273080418c87070e121e1c3b285730c5212ba89bc665226b06940d1804b014144ce2108454a2631d3c3c450958a9e42542e7512f860a0474195512d8aa2173a895c5f701360ada894ccaf1bf60f5c6fe51278a9e15cc845d08b0f154496327912384523eb2890c5011d39447e1d4911d8f6a446e3b284aca2331d943da51178bda199a88ac5731bd71e1c3834d7b85ee0c5a681c10b034d34066bd83371bd533fe67f8d01066e340a889c1ff2223153c2b950fb82aa43ea887c639065544362da8572a217153c13885d0a21310542895107882a09c42e94e2989fe3b9a6bec271082a35f47144dcf882a373a6becd7d066e37ba882c54f04e2440e20a85d4a20312bc87fc31721fb1c2c3b350fb84e243e620a8da09b2b09c46ca50f789123a2287ac03100c943ce13883670ba21e6c38c50f18f0e15c2877c1ff2141417622e905ca1db191433350eb892e149a7bbc03100ce3ddc3d14d05830605f46824d0b8302342a874c2d103d208e2873cf8721cb3c7409b50e381ca43740f082cd043e0bcc870c5ed21bf155c2be50dd859a43624f9ca0313e60e944f050db83de07c431e50d983c208e286bc0e908fd435602b81d90ce1434e13290c71c09434602580db05420282867c0e5219b06f405f50cb85960a7c864c1e30509431e8638cbf049e37da863c2630492098465b50c58b6e16c45d650c38b4a16ac2cf8ba6a183153c2bb4433886610c467950478a9a15445874749a08e) (ReplayFast.packedGroup 6 0xe8c23084ad08721d343b15303890e1452980c1a3034e036405052fda29a058497e52ff890e3a2297ecd770c824b2c1838ed50a7e4bee26c863ca5f319042ab863ca5eb4bd42d585ad13c14bde27884f311754bd65bb85c314092bb6325864715d94bce16d8298a5e30d541a889c4a5df16b455452ed9856121c5f952eb920a231427788e0a57f009c25092bea4270c341b544ed89da484c45b88e089db13b497692ea89db2f745f984ed16e54bb627384f317014bae5d084e518294ba60a583488ef34b542988779256a4b26968853e8ef314c43bc8123097e124496447798a62445c3bc92e90cd619b456152e9957e19a455e52e78aa21742972c87909d621d2971c36b070e0b2c06d82f2a5c34b842de85bf13654b864dd85c315552b062df85ad15814b7e186836ca5bb241496dc669120522de27584f5116d4b6645d84ed11c90c36186830f005942d604090b48ef34b5429883130ef24b6424792b5097e485690a818d259d4b6696781610a7d4a8e4758415118d115621684548ef31904183836b25b20a1c2ae90db25461de296cc30725af0b4c1b552d582d24b3a969c2cb050d4b460e092b2a593123c96452cf9dc20b4c1b752cd8c92192c57952cb860e4a941a552c98c760db4963c1c10a7d1de624a863b229a0dac0e089330ef14b161b58ed50c794b0e08a8f170391445e3209116a5830d4444852bf8c820c342ae863ca57b074c1c352bb8bda3f9a95cc3070ef14ade0fe8314a4ef49dc2be52b5891e13fc25c52b3817a3b82958c5f321bd4abe0f3821aa55b0c1c1b5836d126605840b287789a07020c68146d38da6101a955c5f10ccd48f691e8426a4d3081493452a98052007c09352a78ac618f2952c93306d5171e32185c6934708144d152a3860e4512731c3f107d60f7c73152a18e0a0c6c94fc10b097d4a7688a831ca53714a42489299809e12fa1cfc5ed073d2fae5f58a6d23ea2802914d229050d4a5e143836a94d31224534529583fa280a88dd13d22361e22949c48725231214605528f88ea3be62998ef8a51b121c53d528b869e0c52843c3a9210d4a260138286a50f35ec87e84b2a1ff43fc259473b8ef61cea92fd25f0f114a162708ee6a5070bdc940c64f0cfd49fe2d182291b9949f63d0877f23ea26da93dc2f7062949e61678620a4ef18e41b652758a0e3b9a939c63b06e510ee21d91310aed49c60fe8a18a4df1c1418a926d869a1972935c04d0149455e1ce9156a4d308044d2526789e230321cfc02b003e0e7a8e1c085053541d683a9068873f0e7c8e15265809a027a931cdeb0635498600f809ea4bf1d94259525d8402428292dcc3d09c6306292cc3a91d91495e1cb8426a4ab121c2428c04a4a7139c6085251a4520a32927c52f0972124c248842ca49b170c2d58a22a4971e843bf913c8e371c6c1b35249a49219b43348bf2a4932fc43358c02a48f038c03a52458052007c0965243803e0882920c473017d48fe3b28788a4770b4c91d523d873e15f2914c1f1245148ee146802b085948e627884f3173d48de0df80ff02e548d63df87030ebe0c5c31684aea467039c2405185a30a1efa75ec49b0c791e7675e879ca4631c143ba522f83720e1a916cb55240a2d42777d06f1dde3d72915c7910f421752914c1e30b01489e10b8580a44b11c42035223837202fa910c2eb0575487e087882aa43b19a4622521b86a20d5441c5219a35612ca89fc5b3227d485e0f482d1051948561b08384825f03e4097521389de13c42718b8aa42313bc27188b6a41f13ac469520d8cd6220a905c4f1110548262ce8c98a1a7018c8694f29836a3ca2372c1b50dc93f3606d8fcc810f03440435171819e45c28b0c0df00f145761c89160845f08bc8ae51d5819607227bac2c91ee9467e22f919ea3a706e48ea51a58bd6474a045c03b0115463e1f1918ea32b46948ca51338a5644ca8a2c643228942c606e90b0a18b167c8624fed81923fb2828c03920a13f4e2f78fd2a02b032480a47cd81a21f323e0c0310f8147be0f591ee9277116449d5207838247128dcc03923711f7e29987dea2d703fc8b552058b3a428285cc2d5217140e607f90388e230374388502181b240823dcc0550f711e8e06187a2a4070c041b5515b8382456a81ec1c12079067e025819e9dab177c76a5201a10a10a28ffc5510ba947f616980bea3f7081414d51f983c208da83ad0750f4d4436100910ca3ef13f425c51f58b4643ba8f9c2cd047947c6013801b044147be19e823aa3db078411d51eb8ab2179c2c051e9819a19ca8f3c30106d947961c783baa3c703740514fbd85223ef23eac2d30bc21832339c7d50ce53646027812e9a170ea48604d079a0e342c6c851e19216233c1d488dea3bf16cc2d385bd1899467e1ee9198a32723142d288be9d7b464c75e479da32633743ce8cdea327467c8c951dda3ba2ea42df89e8a3bb17042de8a26a3b70ea41d389dea3b32ffc1d48bd6a3af16742d985b1175d430e5d490c31745456e083915a8d6b1ad409e504581ae4112766c1e3043d04c60e08130928b158c016493b872210c420b493383d23b32496c04307ce15bc1d6491d923a24b44998201127524b60fe81ff1289247648d892d040a24728eac19103a9474e13f82b4a3a30b3411c51cf80ee007c1e251cd8a6606a2043c183010d472e0c7809ea393))) (q (q (ReplayFast.packedGroup 6 0x31149568601160e30fc2a68cb28047059432188090fe619a42a7877502ca1fec3fa92ad259a008c53a8a7914822a1424482f70b8e1d3453140238fea1fcc3ba92c10fe61dd496687f5040a19a42a781650a620c4c05c836d06d6058413682d3050e008c40988030dda0a6416b894586c20e0a409c48319664d2458447f382ca190c40487f50eea02e454382050ff630ac2a78c1509124ab4585865105ee1fca408c63d101b15844a247f98bde3ee23fac77502ca1fe43fa8aba8ff3059432187f90cd21dd43fa8a39157a0db4803836b0c0205a4557826d15722acc20a927d20d11fe63ba80b90ff22afa3bac66b02ca190c404877490071c1494f831c8eeb4ab4401816501721fe41b688830cda054c4778f730eea1ddc3cd89170912153c9988b190b8e0dac572826d2205200e0b286431006202624792c490071fe405c81650ff630cc2a78c0b14fa14c44018205255a0dac581826d266a1e842e8480381722ad43fdc16906d91fe63fa81648fef13f483e47f582460cac98b81e306d51fce317870b062a0d3c51045158752497c685416582ca145400c88fc8a2b19ac0b28019017224320b2d2c90a6e1fcc28a87f7259e054c0b08ed502ca1fd45418a3914f229042a784870c961fea3fac7f510264d2490e47f58a9e200c9a486010fea20243fc8811040a121c32582f70b3e3c4c85048038cd230a43128abd1612121c3fdc2f71dc91fde3f980b910064d1228ad2c90a6e1fcc05c8c47150e30ac97692cf265a054c55f81650a2a0814585877505ee1c1418a834d26991fce33592c922f63b5405c87f714762a3c2a787f30a6e29f4967815302c24c0c9a4877515221dfc88689ae8fef45ec964880d090e02e476a92cf02ca054c0b085150eea1c1433687f7040a4d341a6831505ee1fec9a48b18a69b0e0c1c2934b859e1fac86747f78fee4d24561480d817214dc40692cf02c24d24971c66d18693b563228301259e05849019317258a0b4c76a89330046135c9a4859b0c194b2e7749302a2f719ac9a54165a59e05840b28d7722f60c1c96582d31daa4d2426c8287017e18f400e81d30cc604b497181a8a497492c993534b8172201c9a2d2cf02c24d24924532d86021914967815324064b141368483264e205c28a52d58b3e16e450d4cb385ee0d44659527789ce239289fc7830ebe444499684ae976f103c83440b980322edc967816101724d2447e866d12152ede9a2927712024b2496781531b5a44fc96a927711e2196c43c88d724d2121c99d8515176e430289fd277120249dc9648dad0a664ca429b88f1259e054c32d887911ae121c28a87750eee1dfc3cd932704da0dac17a926f040a2a1489f8a58a4ef49dc9a2ce29259149de96492d50cda4b3c0b080b9268a49dc9a4c6051db24d1e95e80bea4ef054c32d88f911be49dc80e83a9074e2dba9a2d2cf2592054c96a866d0a664ca432d88f911be49dc80e83a711854d0e242854f22394b26967816925914d0691f8d0aa67f37ac860533d840a07fc4db533b87520e9c5b446818d021e0299cd11909614cde04b91cca66b0bdc998933389064a824d1c20113454cc617b86510f2144e62da91388e7f1cfc3c4532f8a664ca21adc35b0cb94cb608581f506554cae0fa8326a65317bc7f353278a9e1742992c29b0de61e2a991c1ff106d4c861029126a63f037c0d4531d8aa24bfe32782290b194afe8ab842ca577205c2e744a180561282945c4b1247e44f280ed28b26053d16102927a951715345454bb79dd21e023e8c6211d8e101a3bcd0230799174e1d491c9247e15e20f8c3a9223500663bc86410ba6006418092cf02d2480c98b893305a607c40f1832b032a445c306863d203a135c2cd45d38ba61de446b8641176e174c76792cf1b5a054c0b492c90cb6232c47884870a2a1dd43b084871dce1974270834d1e8a2e7452c89e715aa2a9497f81fd05ee1f42880c2f7090e440280ec02b257d174e2e980190cda1de480e92cf01724aec46f531985aa456280ec5d300324c6488b92cf0172407298dc48522394c6696a85d300323b3c964865b0cda245433688cf0cda23e421c88c28ba71de4767830125aa4b3c0a9866d0cd636b498b920303c609b41958195222e30d42e98c5691a7234c45a44e589ca22ea98bced324054c563348c28a60b126474845d397b610542e98c03102e4bfa97ec4990c79139627288e491a713a446952fb823e086419552bba03a4aea945c7750ec247225eec2f717b949de27788c297bb07f49454bb7860e4b2c6bb92ad1daa4bea576c1e10b35006696a801890032acc3358ab4803320045768abf0cda00645614aed900219ac33487f5176e2af2400c80115da30ac406866d259e4c1461a4aed8cd619a44048bb71851200640089050cda006448c47d18fa21dd2400c66b0cd22f7497e8ecf15da121c40084150a261dd4382801916122a1417b8351062a07f450f40198bda445c93b857d0b06157480e8019043520064008bb717914c1680e911697bb204c6228bb7a22e40749674aed8cd61de4924880317de2edc88b92fd0c022bac5f68aed05ee15443a68489260a2f72989c3c308154c460f192d2a61f19c439383aca61b155c2bf530b8bda160a80ec16120394c2633588d0a60f12b4340875ca60b4b3c29e901d83223b6a3a6c415203910e6243841509de) (ReplayFast.packedGroup 6 0x3cbaa1ec5f30b0550ee29884bea3ef123c8fb543985a6415aa1bc2c904610e8620e83a0a86b13149d5517f806e0e4421a917f1bab030c034425585a60a32124c2551baa092471c82411c0937566ea8259048e37c26eacdd5049a371212ac25504c609741288dc284ab092412182551bed09266ec8dcd0492376aa19c52f098150be1d285709a7b007c03a4d3799f634dc0bf8d3c952f290ca178a27146616745164a43a86650d451285a5144528d651a8a9703fa290a51ac20103fe28d2a1ac59f0b6228aaa19c5ad0b7216fc625543180924abaa17d42f18a216a4626542f8b4616d462a542d8496346aa0bc035282d50ae132806ca85300d40335427a0c6049aa12cefd047124f6334893ca84703cc09c542181e6056aa0fd0db050950760d78f5aa8370a4c15f82dca83302f4179541784ae0192a0ac35f1d39504e1ca845d077150460188066a81f040c0a8540d810a21a2a05c1c102e150260e1814ea80f20cca02c66910613dbe0d78f6f026d500e3988696a06b038c81a54018092088410d93ff8bea15f27f5c0d31fd54ff60f482d1046d4fee8fc8049016e3a829b7c0ff26dd04b6023812ca7f30e5c1e6506785fe0d6402783288417162410583b8844b419c1dc800f002a08929fbc25f190540061ec9000a7eb261c2bf53f380aa015c19d458f8b3e163a9f8c5f105694fbe07b814ca7db0b5411e53eb821e35ea9f4c45908d5261e31b89870a4d4f9e43084f110b54f967788868a7c717a47f353e18a5e115a9efce8109714f761b783870372415a9edc3591de94f661ac9018a763153c3c3879b276215ca8f4c2c123d14f5e1b686351d1e17a42fb8ee0a7ab06e40b84f9580a63e529e9cefd04754e3e01980f102fa032c0ad938f00cd24b6218892ca7a3116c2629166822f1ac478a8116a79f11741ca83b6a0270fb421a90128d4f00cc35353cd871e0f4c25583aaa0a746e482987b8a7971004071847aa7930374221809f003e10929ddc59127760cea725c3371c954f1e9e18f60a78b35ec9e1d0fd213d4f0606680688feb08043fa53bf840248229dec68900cd4eee263867ea77317842134f7382aa3dca7adc0cb1eb54ede17c867ea76b42742c750afa15e01a29d9c7830f3e42849d8d32703ea09b415a53af8b3618e41a553ad8b324c5a043c039010d40fe04d903e9d1314b474447f98a5e1fe291dc5e1247544ce2f985808117031c045509b8bd244ca828c0c520a1423e2fa908ea09b14a484d420b84ba082a79ec0551e7911460d8904c889f1144332844ea75706bc9b0517187d200dc0334749a2e20f7475887b30026000c3a453a980923bca9d3c2eb05ca02fa9d2c04700e94e8e0878f60a7430c14194539f85a64b5c1b7810502e54e761c2838327370b3c867539985760ae4172828ca443023c9104cd7a32a335a9cbc145078e137a9cace3b1d794e4e06b80a0a72318e41a3538f8d7a1a129c6c491092a05e29c5c1b902f14e261858178a6db15749b6538789320e829c2cde919be091470e535384324d4a9c1c27105314e06027821aa6ff09c49a687a58f4a17429bec5ed20154dee0e081a09c43124c25f4d25a6f6388469282951bad4dee9bd8291052e34829bdcd0f052637429bbce3b26ed4de62ad857ca6ef125c31e5375873e10b29b9c39f084d4dc605a847aa6df06fc0a552f5a5ea13c42798b9b0b5a279a9b6c5ed0b013fb601e8feca6d7078c14553698c7215f29b3c30106514d968a691e706c13bbe1388eeea0c7009c8315363940208a45f6536181de04e29afc2ed05754d761ce8424a60b19049ad86411d7a4c129adc2ff0c794d66138829aa6af0d9441d41678a5a127c0b39355884e149a948c02325222fa29a9ce91265a046419453518066019a96cc7990ba122de45b92d8a69f07f4134534d83fa3d729a2c1030c79330e1ed83f519854cfe2c086390ab615741959335823200b2996c303060a00b271dc309061600b2704c47b0c41332e71d8ccb0496382298bc2d504714c0e45a84f111754bb671b8e6106ca36a2964ccc71c72092c702415f82be0682960c49b061618f2469d21111a52d062428b40a18f431c133826304a232b2959c0fb01fa18f2956c5eb0ccd48761858344997348746f8825319714a7e0e081a4a07f14cc81f527da32627bc5d685ad1769498e17c82f7158d1b960ee86e4a42b118490a524b811e069290ec24d04ca32ba90ac3a309de39a283ec5eb22f641f432085eb1d1d45ee3208d60a0fb09fc2ac85eb0bc61904212802504fe17ac0cbd07d06de058405f82e5056e065c33351038cd22f8283ec08f05d60ada7dcc8d509ce238a778c85b09ce2172772c4410ccd3b5680784de9d1305a42934c278a9e173a608c5a118a9302e2db85b90b6227ba604c7bf0cb12aee243848518112ace2428a0a82cb0ea40b24aaf8c360e1a534c201133d239e136924a90370584959480f9e2648123bac16106d905961d38b708173121c5344023890e12245f14019804600643ba880f017230f433481651875204e40b8e88901313ac473480383c63bc23bac66b004602e400c881b0cda31440b2d2cf02c24d22011c1650a62008c31d80b90eea12fa3fad33f06291fce102926321811dd6183830124291bb630a8f0a8047059432188090fea1dd40118a83040a1fec61380b9188e304424486490cd2)) (q (ReplayFast.packedGroup 6 0x4e92a3fc4ab07a622d2656c2dd04b2097c1238caca8fb0f741e88cd29cdf0f9c737547b81c201e2659c64b196534de24284e7095d341e6838d36a5770f342014513882a4aec2894d4f84a609946a75479852a0a4c6a152d98bee3a3a391d38304e24b6437545cb8062172c6ea87230d1946661f191989b87094c132825f1b8551de9a68fc39f864e0aa3acce70ade33ca3bec77d193951ce0bf81c8a8e300ac0148310a8df17c47f353318912105499887a10b9d46c62989116a26714bc8d89132a8db00a424e940b20bd51ae8018b9ea44f17d491354698572036c04f54678aba083c8994cbf8c8232fa0c3ceaf26ce013c0c354658cd6518e3348b08a8c3134c9b74fb59f6a0d341c2534b9d8e0e2a9a3c66d12092afe3368abea5e3037c34f482190d6222c08788209f6b3ed490d52798cd621e254ac66b1529486e1a68382a2eb19ac4234fb5869a18d40728fb522ea49e490d8fa3068949e61a8834d0c6a190c0dd81d1068e208408792f0a2eb18fc9a54fb59f6a45d2938c1e1275945d631f864511053ed632292b70cc249e40de80e5069a18d48ba8fb5068d45d632291751db149a62918ea6a41749a49388a7e8fd718ac18a457582d2453207ac63f0c86191407a88e1110623bc0878833120a18fc3f585750a7a4d222bac63f28b503d631f86430c8a03d4439920b10f103d607a85748b1b4e9c9a345758c86129e33588d681eb13c425384ab28c216344238201053223fc323854d0aea1e0407a867f05f2229aa30c6410c86236427888fca8bf0a6447f545b8cda24627d7cfaf279d4f3622180dd08f94d3e13f8d76a5b715347898570a56f19a444051d3858208b24b0cb73021e25827b2cb7b0cd22df25f1c0930575281e7d7806a940b1db4403c4f70cd613e2402c7330e4d1fc626e93f88fc706dc9b04791819e45c23c2c66d17411c3e48689190b662312301c883040a24322e8c4f111fd164627889028b1b16442c685d11085163631f86430b1a2f8a2e8c6410c7e23bc2dc92668b23138432085910c061c3c279883d109216c42cf884f0ba2212a387c6030c7e2142337c4770c41180e270863f0cde168c2dc85bb0b6a1c3c3c289190ba30f0c31984df0386198430185d122911e1631f89128e1f18fc462466f8c8218fc337890c8d8b037406b840a8cdf13842c884f10c8223f22c8c6410c7e190c33086330e1e1b145fd88050b5a170c2df8bf516ea16443378bf88d8b18fc32186610c66168c2dc85bb0b6a2ffc4038b7d0d8a300a387c6410c7e190c33086330fe2280c50485b10b6e167c50389e1140a1b161e1866f89be070c30180bf0ba311dc31080e108151646320864316ea0f0c5fa458d8c82190c5ef85b913f90a0e02093cc832f0be41388366830f09fc141821e81eb03d42c68359112203d43f18187120a065c96d458da3ce4d9c1c28383031a06e47d34197853223fc32787e301ea061c482920304da17f4a2f89010aa217443d087850b1a08a4423418786be4e7207ac29911fe1f8c43c94610c7e4e741a6835d108e224411482f701ea240c2d481871202065c43082db256e0cee7b2934e830f0a6447f87e3273a211c48185a906ba22442e694590c1a516c47e80b705ca0b4c2fa838706de474c7f340f590f251843f1939d06ba224417b829911fe211c114834d0c7e194c30785fd0cde2404357855101ea1b143d085d104da0dac1b7830f02a607049a48ed9105605cc1c3851d038a4aac994818710c2021446540f58c9e1c3c3c2879106720cec2c880f5036e131c09c5461920a19a448187e30bfa517ca30838720e64b4476c54618c0a17f43f19461037a3b6482b8620a8c31f8c2f885ed0bde218400c92cf267a0874465882b037202148328d10a8bf0a6447f85ad108d51761b4903d2589065e2f5827f032e50faa2dc29911fe24042a88861108e514e17b864f04520d3c95b858d0f1a1c0296ec08f05750a66303890125ba516c448860112060a6447e88470b6a514c1af945910f140a63219028a8b70a6447e884728a6516c100945ca8b7514ca2d945d86b221e2a2dd45b0c0e2402a2dc60112060a6447e88470b6a514c1a6854f22221e043c587990e163d744538d7704da1742a2cc201069e0bdc893545789a23f3aa2ac39d0a3e10b2a29d4530cba2412a29c60125b5513e1008846a5bb180496e544d8096029214cd2b10531511e2f9857c853318044818299288d1eae2fa8f028c2f17d410a918c8533185ca278ee70cba196c77d860711ae2394242834d09c2155c1af8dc910f2224442382f727fe240443092b703fa1c1c38486ef0eca0a642578271243e006445346178c02240ca23944f1196180448188bb08c6211c2e0865d0c2e1eac381944ca8a317d42c0544d869a0d7c6e48879108e224417b92b72899513e3008903108e0b6ca26c861289717d486f544981be0752a23c669120938fe1f48e3ea72b4e5401647d983820db237bc49726b90b7616e87d919510b7616e824b048a376216ecdcd04ae37da103c0cd057e076c01a829104ae0b7437b82069f3b505c12b8f9ca88b190ca21c5290ccd4b0e07781af2585510633282b6a7bf14c49ef515f872210648af83aca72701149c94681890e153c1d48571082a1a02884c489221150fe2f5827f06de0dac31c8105240e178a99ec8fd267a2182797c297018e) (q (ReplayFast.packedGroup 6 0x33940218c7484cf0334a0b425d9e1601aa105c1bb03723e7467041eb84160dcc05a801d1d4207aa105c0b5017a099c8b982670416338405a834119de3a84024825d19cd082e743820b04cd3a1e05a80bd046e00740f08ea120ba31d2105c20b016a08d40998cfd00e233b412c8f3f19cd082e05a80bd0415099e67e8c75017a097c133826519ce33bc67691f906823384743838119c90dce05e823919fa02d41b981c3037a33847438ce486e733f47508049261a51d442441eb99e231d40f0905d03d233ac0f590e719ca06e4671837326ad439e67e81c31d0e338282ecce704be33f27c4c07d1e793a1e63a80cb035602f4743825f19ce47e419781c12166439a743ce8718ea032c67880bd18b63e241978f0519ce00d49f6823727fa01942c2859903ae33ac3418efd19ea0b1c371905d19ee51540e085cd2906338a7c4cc75019649c467380351f1253160e08ce2a4e331d4065927119ea0f8c036868303821abc7cecf3119c53a1e63a8cf1035602f467682c31cfe0cbc1be4e7f98ea099467882c3019647e467380351f3a0a3c1488ceb03d23a1c73f828719ea16142f0905d19ed3ad675a8f4ba7fa01fc675437d819609947a5837ca1cf439c67954c3865e08da266cea118e9082615f8ced04121332a51c2c319da50b60748fa280e3038416682391d4233840218ce5285233f400f802f009251d49868cf1285a33cc67e8cf907ce010c67280d300aa038403c94a307fe33d422d838f00e21cd47a88729294e0eb4675842f277235b2a51ccf919ca33ec2a188fca85b33cc2c2804319ca038467e832f206a33ec1f5807907fa33d4262942d1d664792a4ec45907221062a4ac2d50c19097612e8cfc8087525402153e985aa02fa7f2c3fd1a7a3a5a4d3c6151ed50f7e19b8f0f0dba1cf426291e485bf0ff467c404399d233f406f93e919da09340218cf505be33ac03c8fb107fa339ca3a82b319f20a444d386150b0617b44d6404399fa09340218cfb19e60e3c1ef85890582037c7508fb1005e339ca3a81d91fc9010e67e80df206a01e47d88cf907fe339c0218cf4a7d3016c9cd4043808633ca785c3ef19e51b461c8892c85bf037c02d82d32199082603f859919ea016467e80c1016a02dc1048c7501c6037ca568cf919ca33b422d8615057e0a4412c8f0b05be1bfc3ad949d27d233ea104c1db03ea166467a8cfd018200d41f1825f00d21a0c34294a30da233b414894750411528e0748cf92946530622d94bf8b3233d2a51c0e519ca030403f94a329730b1c67854a380a61a64a14c1b119e1454e2cc8ce89e37038463a803501d233e406080b518b602bc22c845b19ee33d41cb84dd078a4fe41e791530b320cbca518ce904563c6c03444cd81c231d40728ce501d233e406080b7297233a426694bb0471133606080e118ea039467294b919d202dca148cf5099a08e2a14c0e519ca038463a81af00a603a467c80c107ba50a434394bda94e33c2266c0c101c231d40748cf901ca3394a5c8ce903d607b40158c5b078e0f3426683cf19f650a42a186890d9e466aa5dcc5b08b2116c67b8cf5290a4fe2a5cc1af048a52de8c38cf0a96b0f8c67e465799f633bc74e865710a152ce1e780c119f2038c63a94b1a85633f22cbc5970c7952be06f8ce501c633e41ff8cfb0a86211aa56c05b01c202faa55c36302f605c2a54c1b105861a62a53c07f058e1cda74ad0231d2952961cb8e94a947096c1228cef068233a2a50c26719f901c61dc85850b1233a40389316a93f03541e887551ed6185467e549d835606bc0d68ce119c6134c07f814aa9373e0c67d54998386052aa4bc58919f9269e6758ce719da0acc14889a6a927316c01581ed03d6524c0f481f501be038c0708ced0566525a4d3c259134d525e0f48ceb052233ec67c8ce50a8633f412c89a4a9270ffc26683c4841701c411c4043871e524c22d80430ade33b430a820b0b1233a4a4ac2d501be016c866473b858633c2105c73b0771010e679838f01be524c22d8ec719ce51d4021838119de09741058ce91d42007498b930d109111b606a861508d9524e1e88cf28e771cec2e251a380fe468a760c5231d81454e0a891530202164a78fcf1f19c152469fe8ceaa91f43a4675548d84ae339aa45c0ed1f7d4c0e1238ec719cd44de2f79136a5d74bac97bd30325ee13d446b5489904e20ac27888329deb0c9c77a9487809e04a26aec26504ae37a26abcd471aae0a446ae44cd899a18f2a42c4d71df93d1e06a8f468b1f15342c753e78196071a6b5d3e710d1216e42d881f021e214a219c4331ad535b6a428d6d086a33e2a42c437086233daa41c36504ed3f6e0678fdb1ed54eb69d6859900560f328ecd1d9189950b60d784c502794fa622d854307b211b2964c3a92517121494550c78cd628627bbc0c31eed3dae21893e89b9b20dc420810f1039370e0dd81b90211353e7b5846a9a2b10bc23d4cb98886495a650c16d23cd327663e8ddb1c0a09146634c7d98fa094c1238ca098fb371412f8cae98f331e46e68267193931e612d825d196d31de63e8cb918f2093463b4cb984a6099468a4c7d9a4e50b463e4c9ba18e32e49644549838214740ba422f845e152464d4cada6d20872643d03505b91df6643877d1916092c6a94c83820a05c23becd4f049a320a16ec2dd195a370c3be548181c6) (ReplayFast.packedGroup 6 0x338407684c302753d3e0588ce101da06dc09b4d3d859e02c4670830d01da008400880bf0f6e52b406080e519f231d467281af026e3cf475880010d1234f27a3c59904711b6e01394c28dab0cbc11d46c398ea040e8278cfc82031b0c3909024816300a408080b10df633d2058c0b105aa33a408182d319d60774186801b016e0b3c67684cd292e08b2266c24b0999040e05882d519d2015c07f8ce319e20b4c675836503ba0b3c6768e871e8e01f418680ed00521b5436b8f4f0d7a1cdc13b815d08ba1734800410181620b5467482d319d607741678ced1d0e33c407f8ce3020604041868c5b0b0a164c67a8cfd049a3e5436d822ca00314442168cf69faf099467e4f4781fe338c0da8cf0816302c4678471f99d21b967b78cfc816302c43608f7501fe338c7a38ce9020604040138c5b0dca16142c98cf519fa3dbc7ca871f19d53e560da830d01da00a40ee836523463cec0ae845d0daa144467b8f4f085a173413b4f6f802209341298ced295a31d238fc6071edd1b960148f7501fe338c18681b51e8e33a408081030042004405f8f9501621c7c01386e51ede0dec67546e580ae316c2e6863d0bbe1b946754f9598b61bec67a845b19f23e5422e8cf69f2b3e5423a8f898bfa109a37dc4dd079902c67ba80ff19c606d47a38ce900ae01f40818101061a316c05886fb08b6116467a8cf709ba164c9fc46fb80520404081868901fe338c0da807d061a3d1c67480571eea02c40108011017e1bec36c802718b633e435980e319da31d412582e30c1e3e2467a845d19ee3e542c28f3b19d617847b74f958c1a17762ee863c9f13316c2c994b3078d3dd60108011018202fa7b7c36d05193d1e081810118b616543b54e9b8d421c847e84e9799f203a40718ced18ea0f8ca15430d861a181c7eb82bd0ed7009c11c437d8052009c85c85990bba0c2c75e83cc861b0af4013830d051a52e4675430d857a00847eb80290036009c62d830d06fa08e42cac5950c790df6014802100360c34083836c83d300440a5413399ca06bc1978ced0022018c0758cf129460df467e4071836e1a1c02a8373294e33ac34187330266002c009869905920b0c6748ced00e231d43b590e880e307a403893fc8f5306dc02a8373125a3a5c34186870e661abc09e81370986004c9d68cf508b61ea4a538585291d3a5e1b98d3d83d6019a496c1b7000e000c01a813719ce1ae486e873d0ed716143d494be8ea3092c9e046b5a95a101a2ebc73d19e60dcc0088c5b058a33d422d93d122ce400467084c3085e452c2e2c14b28120c2c9a242c5872e01841e7854309c20dcc22f8c5b19fa103430a846f085e495c8a58ec5058a17342f085d72016147c6738ceb009217141e6859303ce4cb4a0045c5809218540308c5b26ee4ea40f3863d21720c141118ce9051e09340ee8f4688d30dcc22f8cf71ada116423442c599fa09640fa83cf19e651d467886150a860dcc22f87cd0df21bec37f876b0d9e1d6c2e2919b08de161467087f11ad9097600882cf295908c60658066841733f4105839719e608c467c844f1ada0f9c45942318416038c69e420b878e454c0218ce5078a137467081af09860f1c2c28cfd041633c419b86b5286d082e123824d19ce3a6c6764011841631d400883cf04b907ae1fa8cfc802308c467c837303d633a4008875118e900461188cf90022116467b8e9719ea0b1467d83ff28ad0b160f58ce9046233e467881c319c20cdc0de8ce5038242cc1b985431edd0046678823119f20dcc1628f7503d633a402b823119f20dcc49681ab05921cdc36b83370466004479e492d80fa53123a8d0e719f90dce06780d306e50b162c28e9719ea08c467c8f9518ea010c67294b707fe33f46798cfb0a863e2474b8cf5046233e40f58ce900ae06ac16293f929061a643a88469085e14e476242c5846233e40f58ce900ae06ac05e8cf71ada0e4423487550ea61d4439587430d3224b420c82c50582339c2e68ceb19da078c14f8286a96f3a5c67a80b51a7a0f1a7cacf95290707ac7ebd48319d13e562c28e9719ea07ac67481ab19fa33cc12980371f2a3e260408cf70a7a4fe274bc1eb19d23e246708cf1059208c467c81bb19ca034c7eb8c7507ba116c74b867326af094c67e4fd79fae0972981c3d11ffd3f5e1188cf908b63e2467081bf19c601f40d581eb19d2015c0dd8ce501a633c416487371ea23f5a7c4c23119f2116c0f58ce9035606f467280d3038233c467190b305920cdc7c44fd7879e33f47eb8cf29d2f07aca4b8ce8846307ac674820b18ea33f41188ced260608c4676820b18ea4d5c67e81eb19d202d47638cf119ce3a8416481d9003e3a5c11653578dba1cf49ab8cfd041631d40f58ce9079e10041fe8cfb19ea33cc2c491e5098a3dd2118ccfd041631d40218ce503d633a40d5824d058203449ab83cf08020ff467d8cf519e616241c7822504621b7439e81c3077613146704e978b0a162474b8cf4a6af082c12e8c749eeb070c670425d816a01e2105ccfd03d633a41299357019633940dd81b919c2338c678833704163dd475880050d120972a41c2c919e1505e7c38cf2a6af07ac67490e784a6439a938d0db051945ce341806ca1cf07ac67481ab038652dc6704231815e07ac67485890462070c6708f9d866e33c2785c6650c413a1e06880cd06e7))))) (q (q (q (ReplayFast.packedGroup 6 0x33ac6788f3b1d721f3212ec1eb19ea33f41198ce90b12016c002801104b633b430a824d19f202fc67982d307aa33ac67890351e7633ec36e83df0e7a33847fe91e484b7016c11fc0111d5508ce0218ce505aa43a498b90d9285233ac00e8ce71d4201fc0f58cf500b233f406080e101c633b467c82bf0522096422d86ec83d708cc11f825b19ce07ac6749493262d07ae67e825d19da08cc0718cf90c2a07aa12dc23f19fa0974676823301c633e430a80b721b233a40f5c2c1049a096c3ac86fd03d5096e11f8cfd04ba33b411980e319f21854743825b295e0f1a11fccfd04ba33b411980e319f21854743805b000a16142cc8ce90582093411f86f90dfe1b5c3ad822d03ae07646738049005a096e1cb8cf319ee0f9c7b5423f84ba33b467e859919d20934160823301c633e430a81ea846709746768cfd0086339402d8011017e0af416a82d319d233ac678824d03ba08cc2c2822d0dae1be47de87cd19ce185416f869e8467010c6728cf103620b4c675807f04ba33b467e82d519d2093402b82bd1d0e08cc67c86150f9a1be437a86d70d323c3c22c833719ee1fc4670423381c63f92083c10702e107ae74382e283d30b0422d83db0b1211b43aa8f510dae3fda0b7c00503d105760218ce5000a150ca4d413d809201da09dc45b07a23f52099c011026604ec67d83f318b633b40ae83cd09861374a428ce11f2a1a0c357823b065e08cc09e415d80564c5a09dc1eb09a233cc9fc803719ee33f409d8ced04ca18547ed413b802204ce0808fa2820f0d8c1bb4101a3e64374673803501ca33940748cf900a6030405b9429017633bc12d80650d0e08e487494bb297a33aa05dc32f068233843d48cf0816733840db8f1e816317ac15d40618022017c9f4402199ca31d401080b119da1874678806119ea117467b80a9015e017c67480bb0166316c19b8f8d19ce0bcc1568667087e11fa010c01104160082058c05f016100866728c7519da040400880bf004233a40998c75020239fc67e410185aa02c667480218f5a33c2002cc5b0052001467a802119c6041408380b108ba33dc29185dd085902c60588e871eea0b3c67640b1816233841198cf1000a33d40588ce1027633a419b815d0202525c186813b19d21b94246415d82ba01fc1698cea82bb0b3c67680b7027633a40588ce100aa0c3400d87370dae0b4c67584cd1e1d04ee16a802119c6041c08280b119c20c34076802718b63dd409d8595020208fc19782331ead04ee7ba802119c6041c08280b119c20c34076802718b604ec63a804319ca06bc2ca8101047e0cbc79e413b816233842618f75061a03b4013813b04661a7209dc02119c600440408cf70a4614fa080c02119c600a4013807f010233ac67b85e1051a05bc2164021820204ec67480b119c206cc03e800519ea0c34076802100220b3c7ba80bf01d233e422d8f9d1e7904060588ce1027633a47ce8ced19e20404743813b19d202c467081b300fa001467a8055061a009c008815d0d361f2416283730e86130c6758363051a17342f08cf7072a471c20d415d800a33d40588ce10042004422d80bf19f2038c85f8c750f5a3392080ce87027633a40588ce10366001467a80ed00520b4c6788ceb066e0d9408082c502ba11742888cf70c1210b209dc02702760b4474391d119d90b4609d837d004e0dfc1688ceb19e21b54162437f82761daa1bec00519ea02c46708021004e004422d8cf905aa415c359823f017e038c0998c74827704ec67e43738162338403e81b3061a01543e542c58162338403e81b3061a015474d413b99e2001467a80b119c2008400882d51eea04ec22d80bf19f242fc74b80e901c633943418ced0d5e3cc41978e7e827702c400282d51eea161467081b300fa33d402a830d0042004435086a30d321c8439e86830db602fc74b83db07720e5467b8fd106fe33ac1b185e1242d01a616a8236800b33c403480050162338419b915280d302c467080ed00520f341e384c3027633e41fe8c7500d202b405481391e3a3d1a034c13b19f200140588ce1002201a467680e919e23e8c19b8ce880d300a41e3813b19f20ff463a80b119c23a1c1198068827702c4670813b046706dc678413b80520f34058813b18ea0dcc1e383cf0986338418680ed027242d47588cf70d120df4036935719d104ee01483cd09a233ec1e383cf098602c467080ed0086339467981af0a8604e435c825d0eb633b4162846880d300a41e383cf079a130c0588ce1061a03b409c8f411d6200049de4005803601a40028cf90276491c63a413b805201a41e284d1046633b4743802900d20f1467d813b1d621a2467e83f7285508ce0028cf900420044105c0e91d5500160148069078e16141e2830d06e6134467d820b18ea175c09d83f319da1adc7588d3d1e221a246748067000a08ca2ebc02900d20f142688cfb02763ac41f986891f2901a61e78f4f1d621a242eb8c7500d233a469e8f9519d9040e0818cf29f2b3a1ca584f47a82e33f21bec0b1004e316c85c837d06163b04a2a81089a7b009c1668f4680d3175c63a8f4f1d621a2435b8f11079e0c34800806919da02a469e45d79e9e1ae43ad83cf00860ff41ff8ce519f233cc67d854308d2175c12e8cec80d30f3c18693571f2a01a2800c24b0ea23e56002822a9e9f3d3c678413b8162) (ReplayFast.packedGroup 6 0x40c48288e109c623ba099c1c102f1041e18393888207040c93b88d6820713c4907410185da0e0a05dc5f10bee11f2059c2f9040a065c13891fb03020c6a057c3050232420a055c4bd0c6e460a038c6a902290186273925880bf054c837405d8bd609fc2f140438426049419540258bd217dc00c40218c720d12008c5510e45003e06d804d01423a3c7a9400d808e405a005c00b1c460a546ec400b852e0a4c6e94007a18643148eb8bb48007101c287400180160cbc02e8ce9004a33840008003000e3c1467382092921001e0038cec801700040068cf1000603a467c805d19d2002c0128ce1001e31d400080af0156030449680650d0601c482d400b800602dc38f8001001e31d40088cf10586528c6768cf9001602eca508cee801b1cec67640078e76000601280030182003c63a8001001a008485f8043000e33a2006c05f19da003c63a824b001a33a2010c001001e017c00180eb004a0084670400d80be33b4000800f18ea0034a46405f800202b40128ce10006030405b800f18ea03a467c804319d233c437291868087010c67a800f18ea16640994043804a3384001800f08b633e485f8020801b078400180b7001e31d411c800d1fae33b2006c00301d2530467c400586020caa000c02519c2000c060800f18ea33c40db8001008633a2000c02519c2003c63a8003000233b40728ce5000a3c146738eb50017003c63a8f0520b90006002800f18ea000412b824b00c2339c0f08ce88003000c060800f18ea00946708cf1036e00048c38ce8800300140078c75000200d467381e1000602dc11b4001804a338467881b7001e31d4029800301823cdc0028cf1004a338400180b700fe00040068ceb0016339c0f1806100be1a0c79680b323f233a2059c3370455018600180b7001e31d4125823719d1017e00180c1001e019463a400b800a00946708cf1001e31d412b800b19d20cdc3f6400b9e960016678805d19d233cc02f800b00020cbc0128ce1036e000c060800f18ea001467680e919f20fa48728066800b017c03e8ce300160cbc0128ce1036e000c0078c75000a004403090bf19ca04dc7b886b702f61c840834061800603040078c7500c21a2c37e8cfd04ca01b630a82e280c3003c361405f865e009467081b7000603040078c7500a61a6439b86830d923d0c030805f020633b2030c02519c206dc00180c1001e31d40298005002233e485f80e919ca33b4798845119c652ac9f3405f801e31d40128ce1065e1ea202ec02519c233c40db80030182003c63a8043a6ae461a012c025008633a2012c16f00ba000c01280e9001e31d462d810106820d0c67785990b2a528467a84cf0816469c41e405d8086017c674404382de010c02e8733000600940748cf902de130c0078c7507ba116ca4b83bc80bf01743998003004a03a467c816f098602dc0078c7518b60404782858519ce45647b384db03ae33d478d90bc80bb000c0078c75004a1a0c0748cf9018245c4679402582de0094021c4dd19e90096676802519d20b040078c75049605bc26180430d061ccc796805d292e08b400a83ba80bb05bc0078c7507c2134c67d4043801e31d4676802519d2092c0b780030182134c67d83e100d900960078c7519da00440028149068233bc1308cfd002200140a483411f06195a001c05f00c233a4160800f18ea092c7438003000f02cc6784003800633d4002801109ba052a001c0050022001c0568002800f003c63a805f1d0e018467482c10496525c0218cfc8007000c7fe800300ba003c63a8011017e52d402f806119d2003c63a824b19fa0b4c2c48ceb1e761b74796873d0d060eec0038750800707ac67c805f00c233a4160800f18ea092c7438ce1004a161467e83e3008619e467b8021044a33c41258337286e1b647968eb10d0604fc0018750844b130c75392690a36069c74c402599c207ac67c805f00c233a4160800f18ea092c74382d7002233f42c483e323d219e467b8021004a33ac79d8f2d22e50096a1c87d50bc200943ff8fd3084d07ae02f806119d20b040078c7504963a1c1ee845b292e19ca0f4c51d02e5017e676805f19f9057601b83e91fb5017e0078c75047e017c3e98ce880870f8c339400f801e010c12d8cec8087003c119858503d633d467e805b000a00440218cf9017e33cc16a82d307aa0e3c6748ceb19e240d41268f3b19f61b741ef873d19c23ff41dd4043801e33f402d80110c2a4fa4156400f846616140f58cf519fa016c0028c5b016e03840718ced19f2116c1ed81e919d2003c12c826319ce33bc02491f903c20cf40168595071a0e7467983b919ee3d44a4f400f99fa038467680e319f218540f58cf507b6116c0218ce5001e33840ae846d0eb21bf43e68cf0801f33f40708ced01c633e40f58cf507b6116c1198585001e11b43aa8f51027633ca007c23301c633e40708ced018216140f58cf519fa010c672873b035e0f6c22d8059044a1ccc34c800f0771089630a83db0f2a19ac2e441e983d633d467e80e319f20f6c22d80e119da030405b82330b0a010c6728f6f058208940f4423383d633d467e804319ca08cc674858904ba02dc06080e101c63dbc6768cf903d20b0422d83db044b05748bb822484bb08cc02d801104ba0ab47558cec855b33a402d8011017e33f412681eb19ea16240218ce505a6)) (q (ReplayFast.packedGroup 6 0x48ca1d50858a5242128ebc22f030631da8e8c5110849472e31d84bea38317d481451b3824643c28d5c09b0459469e05380669e3b3c7467651a3824650ec31d8328a33f17c4876519b87521cfa670c55319c1462e12b8cb48ae315342ce8570a153074c92550418f021e2c38986f30e1602ca0dfd04101fe42a40df92b886d318f41b4941ea30f19ac5cf517d8cca452a8bcd17922fa31342dd8baea2fb16bc2d18ba8a2f327c451385a114593bce7798cdd238239c28bbc669143d45ce33491718cd6287a8a9c6390c764c642cd514b8bc60b4ca0f4ef3a33e3bcc66c51378cda2d92887c5f30a5e46ca87aceed03ea46aa878c5310981439e0aa8a83045210546cc50e58aba07842c05055987209c45a74d099a1206040bf8d3a9a1300040be8d089ae336f469790551ae1302e37993828e1f1c3c60591dd174e170c51250dd989248e45f850d3810a0002862c1a1003205e2737c3d51cdd430e7368e7307a239e285fc437007a0f441c7813b100a0eb26dac10706d605e26d1c66b1875349e6da8d2702fe368a85ec6691f3d42e688887870f8642de3128658a16b3a0425f50b3a5fa4e521d7c4ab00820eba844c63d20df127c24e802ca0bb012475080b721b2078482e82210aae500282ed3fb06b24172833c509080541767638fb10715416e29a8666a067139c2788a0c9c6301fc0408e30a04b15442894f9f97c224624d3c27f1f3d035606a83e7134d405e05a84809def3bdc32c500ba9320d2a02bc05500ae35e2800c9a50cda26b27fec9a50cd626ba7fbc831021e22027f5d47900013f967f281a0940f0f5c5034fe5a2d234f27edc0e909013f5e45b88c4940f3ffc01b8a069fab0d649ce4f4b8bea3d2a7e8c3a924be09727dec10f090a0ea499c45cf891205542e74fa38b421534a174f9d8b46449a264c4e909121322798cee709c23cc432e48d38b46234a7cac15527464b2c3804f8da1fa3bb27bac1c102e93dbe71d802d0ace45127abc24b0d453d2e7a5857c9e9f05140844edd878e462a0c2c15527463b740c24f4b9f523d1e10b85829e833b149ae84de9e7b030c87a4f3b836a06cc6c14823904621b2798c34d1e5f45f47764c8391c220cc08788829143320c76f81709047208c08788a09e5b0b241638dec9e3f43f418d4f1b8cd619a46094f17a816149a788c10502ed3c3e3368bda99e306b46784ce58ea23392162c30b05893c360d6938e9de70f6ca3e4ec9883a51b275dc0c72835163e323858e9d7306bc9f34eb5819a50aa689c24b1a251f7622e87dc9d3710c4a4e43c98c620f2274bc0e920653a3e22d93029d0f17dc7ec4803854a200a73fc5992929393606194109c4f0bb49f84dd580623752711c4fd210137ae2f8935e891b06642464dd388025202266c18d099936962f3900a9a7b06fc7864d2384963aea02dc05b2751344e16b90d299fb19149ad44e5a422139267dc309254d16de2db924c99f30e6425f4cf781b2472a67ac523258d33ce0278ef299e30314a394cefa09a04aa676c1b3284507a60e080f9032a07a2675c523085924b61fd847a879318e41e4473f8a9a167c273892c87f31cfc1fc4ce98a9a0eec2ce923f04b9339e2f8902899cb4b6400c4ce38c7614841b64ce18a9a15549874ca385ae0e1a64ec2f10cdf17b43374c9983c6095263cc53123ed31d616a91f8925b24b47644c5b846a07ca625c2f50f6130462fb9028953b17dc33349f78a9a4bfa4f9d043070d24b6878876291b7124494d8fe8830b043c0c248d38ae637ac3d447ff84823cba3fac53b017d1fc62af856305191fb69cd86208fd7234c27288d68fa751c481147cb89be03dc76a47c98b524c723d4c2f906351e566f683651bf1173e20a88130b9d1dae17f93048eb33bf498b47518bd23a3a3a4c2fd0f611cee1d984de88d7116c2354723807a0eaca0180888e3f08143c187030fd615ca1ddc4e324b1094612883ba8dff116c3a446f9835e072237ac61b0ccd1bb626994088dcb18e48c146dda55215a476b801d024d1b6e29e90788d67167c64c46a38d461acc4fb403b806200ec01e8ca28db3408c1e246d5803a009c09446c3954e2a741d48a9e8d6727cc35183a313d11a9e08f811910191a8e8ed89f28d3b03640514679821e4862339c4570a5610b422740a98e6a1a141db80a900cd195e12f856f00d645e41d745dd9fd63c5c7f145d781e21a9a2e8c1a50096068a2d9c27125cd16262f894448a373ea410a9450899f03e40b944cd81f206e40b9448d81b211f6025809e88d3021413884518452344a1e4d0230791106e10085b925390f7e33283bda1120caa1dcc3b90b3a169c4f44251993a094463c43b993d616cc5114007800e477c1dc85b70b56312a1dcd1df077231421ddcc9d18f2093c1218ca8877315ac8ef8c10873b00ac1bfc2d305090df601e80c502fe42dc0ad43778be244da1b9c0270036087a186cfa90afd0b7e2979328841319ac104865885a30ea43fa42c5a29a35dc07f90e906950afe2f882ed0c410ab62ff80be84c7443c2bf425d875215c212dd06727b108fe7268e2706ca3692119c3c30ed1082610486010c4908b62fb82ba84570bfc9ec835927b60e0c1c28345009e438a112c933069508263238c2483d72a44543846514cd05be22184288293174446d400b8016349c68882911a4504fe0dc9448826f) (q (ReplayFast.packedGroup 6 0x279a3dac7b501661fb4613835d1b5a3b9c283853d0a6e4e7c306943f0ae22b6c552482592be20923dac0b3216614f43da86070c16163400c47b58fda309c1ae87b50ae22aac56dcb69175a27bc56d8a5d0a9a4162555c7ed1b5a2a96552866d15551ed63f680b3004a42cc29b853d0b1a18243da8b6b171e2e8c5d28487204942ce93a87ed81664d1483c90b30bfa14f436d8a5f0a6e0e1c07387ed057e198418792cea16702cc9a290b30c02433c0de90cd0709433e0599345216618048668a5f070543361b090b5860e35dc16290e9201542ce83c83010fb2480c1808a5f070e17f40ea80e7016e0afc836828721131b541955079a0ca0bb4837c5fd003141961c392bd03a23022012cce5004a18d41b587751f564af477cc0e91df141863348b88861f40f40b9830f258941662d19452a0af036c0514fbd8be20b9c31047b58f6a22ca3f4c7e921693eae3f491fc9f531fa49114f978fd242227b7c7e920dd3d963f490b29e971fa47b74cf38fd233ca76dc7e91e951fd63f487f48fdb1fa43f6430d8fd20c3228dc7e90a353b663f490cc901b1fa440648118fd22042353c7e90d4d3aae3f48eda855b1fa415646db8fd21b6a105c7e904153a463f48eaa8b1b1fa42c64e838fd23ea2740c7e927bd38ee3f494389c131fa49094c6b8fd24e9a631c7e920ad30263f4907897671fa49cd4baf8fd24f725d4c7e9267d2e763f493528ed71fa43b54b9b8fd24cb2596c7e91c752ca63f49348964f1fa49204b258fd24b7a58ec7e91f552c6e3f490ce85cf1fa41734add8fd2419256ac7e920c12ab63f4905894bf1fa476c4a598fd23a4205fc7e9017d00b63f4802c93d71fa474049678fd23a0a3c7c78f25fd25863cf878e92bf043c43747b591822e9c45c46c3a6de0d1a168c5f721d908ae2d19458816702cc168853724e902ce4f582d10a6e0b445d5822b0d8617f429585ef21da257c5d487b517162e845d98967155a043c9e3909f069a1d8c3ae87670dde1c4c38580b30202297a3dac66b17022e7455284850c92153c17c89610f6a1d9469b46c38fd22eac11585ef0d864a3c36d46c385a208ac2958bab0bde199c2fe8f6521da257c2768505175229643358bb3155a1b0c52f4a59973a296455286c384e20814635936b18c508ae4f582d10a6e2c8c56e8bab12be13b458e8ba915aa08ac30086c305f22c9458d4b1d8be20bb45d48b2516e22ecc58e87630f0e342c15f8e0903ea3e5a592c66b26762e0439f8b9a964717f45d54add8fd20b445d5853b26912b5656a8b8b17662c7456e84850a9e1d9417e86510f692b56335933b17022e7456a92cd090a153c17e911c963b2dc45c583bb17412c6e5b88b8b175e259c326854d1f79279e1ae835f13cd203e2a6864d101d279e4f38ad4955319b45c04a99a10e30224afc2d1165a257c54c852b26512a664af8b2d13a60b4458e8b25163636b454c82011552168c3008b2695532c8c1d485790f121d941dd8537163d257e5948b2a91a717dc7f342d1916a22741688bab212a37246d688bd265e1804554895f154627945c88201021e15344694aa9a65e221c41e848725ce4464554834f1f294b9e4a18c9712c544662a6864f228d2e6e3008b9aa12b231483dc66b11753f562a891189ecb0bb48d5912b03c617f412a4c0ba3f641ec8344bab96d2230a5b9c53327c52da633688ba93cf2a944f38b9d0b6a5162594c66d16450ee66059110857317dc04d82b885a322cc45a8b69077217f445e8dc916522dcc5c98ad305fa279432e834d06be0b445514b7387522e9c5b98dc915b12dce2438b730c022eaa605cc0b0f152dce2a682fd0c9e4a1488e4b2996422e9c5944b6996e62dc43358b6896e70ee43008b7326712e363358b8c96e72ea42fe89eb090e2dcc5d9854f0a252dce2cf86810cd62e724f5cb7d0cd62dca2cfc5b90b3e27aa5b7c5ad13d10ee61dc8b6f0cda2da2613c7e927390ee61dc93348f0b121488d43b98ae21e141dc930f174f10541d48ee709c247243b18b998f36309a1dcc3b9176219b45ce47858f0a4c125cac7e91fa91e167b283b925ce1e145ca8bb10e1e1a023c2d30307724b9c5cc85b10f092e661d48b99082a42525ccc669176515c65d3866d1731128601384a08773181c459934507722c745bd8b7516ee278432e834d1b920d7c5678a9f05fa4efa1dcd345117a0ea42b883b9172915c698c9345117a0ea42b85345a68a461c5da53458cda19a45d043b9975a3b9c27091c90ec61e1c84585a307714ce65c6866b172d2ea65d4866b17314cd65ca93198cda2e32987cb7b0cda2dca3f3c25d05fa1f9a2b8cee709c247243b187870ae219b45cd4b2d965a19ac591530596e219a45b753038cd22e5a973cba90cd22e9a361caad153e2aa43618aa70e7e2a82744c63b1d114b2e102920882cb2df40b28ba8a58f18f47e4c7e91f914a762958fc6a4ef037c16e43b9877227ba92fd38b0351495e2468199024e04ac07e8efea49b1fa408f9334a4970e3c1d55247842a0aea908c2f90d6534b621884371a59483e7748f72a3d312143a451cba3960caa83bc12320ee18eca1d4aaf955e199a1bac03528390ce684c8018844f17bc87641cf85fa089c1ba83388397073c05381ca999304a41954c9399260cdc66451df8a9a4c6a14ec0850539325e2d18c96a3bb19042f38666a3b7) (ReplayFast.packedGroup 6 0x3a010d0d90695003e2d890e1230618e42ae931714ba47ec2d885a50c0a17f487085ed0c82003c83f81e7262e460c31c80212016418c9209072801f17b432091832402156c0e1800e94bb181464e80bf1367070c1a545a58b6226cc5608a5d173e16ac2d2930f26092b0624786410aae4b0467e87aa93db00b474192fc936729744d989ed172a169656085a4936716c459589b293db27b44d9cfbd25ea484c2d585b10bda29742be855b23fa0f1c09e814509a6296466b92ef1365484e7de85ab23f74c2c2d84fbd94ba16c4320855721c24b0497091fb27b13d362a481089763183416a834a94bb2e7c52e85c3062616c46d2860d016e0b545d88f4d069613742698f3f08113d3631d863906120c2ca239193280228ac93384d108192ec66d2860d05aa15fca1e863914560d2c26e84d308052e7e2e185b1165714f43028c9d017d29762e189ed8b62155c87092b107861da496f8b6693a7126c9cb49bba23a297c31045c38b86484a007d11d1f7a188400786728f57155c986857d0f562b4a2e1c6690b6243843358b9f0b86287a4d6c9eb097116462c888de8b7f472442245bd935a16f42df899b13da09c44e949ad935a170c5d88b2b04e229724d6cf4d135926e62fa92468b4b26e42d289baa61f388c08e91faa60b15fc131855b0aba2a9a97fc1e123264bfc11c5303817a02d417952ff9456409a8c9c029003e3c0c2fa928e975b14242064a2b816e11fa2d5c5ab0ca6464c4f785ad175916ae2e185bd0b5628aa819cbe10b7e27f681989fc96cf2d9c2bf52e793d64be2569c6410afa199456950dd89ea437296fc47f01ce435c1c34771a1ae1dc423f52cd8aa2173a95cd3790c8215f431b8ad2a51f3a0c2be52778cd624aa933c64100b6101a010c55d0472008259bcb3709d62ce2912d225009a4fe4227525fa4ca0ada920c38124633d248485223827a160a909d2130b5a170c45f5213907a16ac4255209a0fe3bfa900c5ed0afa47f631c855d262e0d2a8fdca590ab61daa89ad11d0c413b762ad8edca23b11d405f4a939526499c5ef50b3a0ba102276bced72581305e015801f043d2fd687490d905692dbe60b8c37213e2fd22d8c5b10b6f16dc5b785ad218d2dbe3358c368b6f19ac96a416383a214b40b191348b3f16dc2cf85b716dd3f7624885291e8b3c5c07c85269e3f27ac31e4da38cd64cf24dac9a313690896183801904492e968a6816d257116c630085b0844b45346bb923704492e3e0e981a296ff190c248863c96db19ac4eb4b6b96d61032260c40d008e13025b5c04709792d9e82e8406964711dc05f49fd93fa13ac5004ad98cd60a6256bd36f23cd2a9e0928aa68d870c1c361836c93830ad44e082b695a733cc25f4a3d892228f2566c0f902ed16e63358c408b6327c42dc85b122e12b1648184eb11d92a9e08e802c9527139c46c4a5ba6de0d2a51ec64325363f724f8c6691b452796242810f1e3e12ba408c499102122f607c8128917317bc7ec48a1813614cc0d242df8bde4622059d0951b9202cc5d590950c860b7c3028601047a2284294853b0b12236c55786f5017e49dc41e48a19c5218be2fe853f1d4e070483992ce85bf02cc5d5909505be02cc5d5862f13be22f441e8b231172087429d8a5f0c0214a4248864327a6228416e85272282480245ed095016638a40598bab212a0b7c84a865d069a18bc45c89df164627945d5883d117a21644378f450e0e1e1c8fa88c10a9e18045c88b8526622db24f4c2fd0e3527965628a3d12922a4c5698ad1159a2b6417c871b84e21c6a2f2c5e52055277e6d690949383013411048b99756425445c8601117a17f441e88bf0b4627c245cc2ed06be0e0a317cbab0166190c2988ce7213200645d580b30c864254673911d043a18bc248853b2876297c8a0883d05ba18049e9462f81662eac6739095265e4474321853121324ad44f48ce70a62216443789c113be2f7417b87070e161e6c460862f163e2dfc8828b668c5f153c328862f091222e24efcac515a62b445668ad9102f441440b9108938308144e989c113ca278c4f689df05f2194485949e994b627a456b8b8f174a2a9c5c18b6b17ba48c4884511d86be468a88cc3070fb1433e91b834a97330c545cc8706a19b12248a350b384e2153c88284150f424ccc91547198a9e1c5c38c877f0dde1e6c2bb91fb086a175282cd45d1aed2e8e1388da0970319ac5c04b7984e248aa409c1550912204a5b7cb6f17451c6e20a848902aa1c6c28b433999ce190c29883389027204c8824b778f021e649934b75891e20425b4c27120d1125625f91cb092a124c109820d00592b6e12a82b6829f06ec0a742a9870e0aa40d28acf82c231aa555c1d303a23a9c7d5816906dd0aa615782a9070e063c1b74aa583a6074454fc60b017d27c645e886f110e516446049e783ce08824f0c1af0fdb00dc7ad4571a4be069a272c9ef0cd227c2115d4710db102ce3f68dad184e0d742b886010bfa02cc5ba8a9f13c22b3c5bb822b16f102ce05987ed0ae217f43da86051b5a18fc4af821d259e0704a2e8a5f061e0e1c29b8add09ca141c692885892bf18148398aad057d206e1148d528f6b2ca40e89073103515c63f68c2706ba0d346d6857116ea2a7c4f08acf16f616d410082f7241251645bb860716f115c63f68c270f6a181c2b888c30cda)))) (q (q (ReplayFast.packedGroup 6 0x3f6c919838a9fab0bf47ea539581ce11fa91cc32706523a7e0278e9ea2670b3c30650dd9b5a395e62b8e4f8cda311a661ccc31ca9331672b8cc507de393a7e8c54d1fa12dee91c90dd16f51156899852f0be6388422a804d0fd2519c04e80dd085a3b2a89fc66b158d18a631484b097c7428461f42e78bde14f430282e717c602fa1deceed02160ef2625c6590f7e153c625913e904715442438822a2f717d48bd52dd85ce4b7405f538f86a62a629c5cd3718194cae2a787830f62444417a932aa7134bbc29a5377a6762964a1e535f8bea43b29aac49126a9146e10a851aa6bb013c766535b840249ea313c3150c4e19629abc55722894d4e4208a99107d4c7e03c914f22824c7a9a4c12102363a0a5add3fd24052cce5ad8a9916653fde7fb88dea67f491c1df8b9aa5ff14f405f52c381a64b0a057c0af1db52ade3358ab68a3744bc28d94510c72010a809c0c3202545e631d92fe9dbb155c76e459f8b3e45e237fc0cb0dfd059e0148166a677156ca23533989263baa3ffc2c10ffd3cde0298f36a15f014c8574657806a195a20dc35508353bd617f8ef4a66b02f49cf5013807a404a46dc64311b54cce06894a8a36f0b34a124b9d973a490272ace511caa0f4472b414da7de4e840a64b37824646da273cb3709ce228a996c63b06423baa98cc4271fb94c3e1e1848f09fa3b528c8c09700a1437632990dc9e3f121417e9190901b203478f530589121d2297fc303154e3baa404c4f505310d5e71b8e5906ae38722b0c645240651748f3449d9dda30121e0c80911f90e862b083c1093a0e8297ac2112111058e05a816280d301a411952e18cd62c22859c12320ee50ec10c90b2a5bf22641a9884ea1470aac85149678cd6240a1ccc02b0732259a755c6451d55271e32589c6a2a708649864eaba2a60f045cd4ae795ce3aac5754ae789e213ac57352098be648222e1c66915b2170a8b8c10f1a6d170e2e185b90b5a45c2947c2f7229149de324864b15f12b2617b8ac8a4bf048c24a45c38b6e0afc2db85c308ee3024879c1bd20e5050623b814118113aae2738af29ac734a431d87d89a5305b42934b258be2497c713416b8052006c7048b2504f205ac05f4d218c6a454a5d4d37b0a7d27ce2a890f28b6f161c30089f3236216da1bbc0b503a207041bb49f38b8618042c392e10c8617b48c192df193a18e498584fd0ef23a644f987d08b0f170c970800f0ca6161c69083611d9e057e64e85ed0dca4bec5d480a1251e302401481d102bd34861c1838503a2297a411c41516f1161e2e192e10bda19049778587259e199c32ac51d0a69161e97085c3193a4bbc05186db0caa348441185c325c24bbc300800f27da161a411c5ed25de327487685c59d5614ec29a45878b5a194c2848137001e04ac1b092771ac634a4701885b1ed2208c0c085870b8a0bf48794d218ca64b842e18c9d0db6142409b92ef014618043358eab130a2d4461f8a81178e02f4138808505123482977c5ed08e250f48c18fd31ea6156c33952e783c64222970c6010b6d2bde3238af68da717bc23890030a5e1fe422b93f90da54b7e2f6918326f202ac2ae930b009e2a9c10d4eab83aa3aaa664c02b0052007c10f8cc8a57714c495cc3c309fa123c3e587f6a4cf09349c152478c760c1476a5241864e0cb408f8b9a82bf084452c924d02bd484e193832906e6521a844c30321112bb65768966938b19ac4a745c5923e26c44e285c513852de617e8b78a4034dc46314af78c92192c57b51fd8bde51128fdc66b187d46663358984a3270bb4832518fa4be0ad28a4c10f21fd42fe06c82b6a16708444f5507f86c2309a819c5f720550c3e0e0830e9f7b13d44814b758c862dd2729d199231e33341f38cd49987330c66283e31ca538d606e92649c5b19ac5824ad38be63f62560c49b14b11eae09580008b8b021408780008b4b0d84080423581ce3ea20a0c1d120e500860e08a5e801f16c46d2800f0b4a16c42e18021046a17d486f85830afa4da410b8e830b8a42145d881410a7d171607b8bb08b5703dca4c42358b62169400785c3046a2b0401086410b560bfc108821913d618f42ad8aa7210a183405e853e8b572b04010864120c63c0c2d5857b0b8a18ec56945ab9582418c010864126d215f495c86370a5e50c497f900a846b16c42d2800f0b862b0471690df25622b040109063046a1eac94d863b0b552b06010930d158100863728021261538b617f821104324b9a715c50d097933f69b7810706952d9e2128ff48d6b3a8407192ba801f2e5400745bda1661da22d5c5570a7e02d40e1847f06964eb45b3400f8d6a16f40078cfd0b5616942d886531c5617d49479193211e17d49b493170a120d2c0a08c6b070e3ec48a14e2b8b7a169435a8cfd20c63c0c10d8b2d03c2402a67ec00f0b56169400f80492286169432985088b7b16c435a800f0b4a194c81985090b7a155c2be82358bea418c781821b165a08d480545bd8b62155c2c2801f009a085c0248da5288e182c8368d770b7a103486b8aad070d16f62d88da50b4a15ac23c83c50b7a38ac6908e35217e38b25cfc04d009e06a22e2c60d176202f42e246b58b62003c35a85a5158350f48f5857f0b0618e4332860d176202f49b793f50a7d1ad698685b08043438432087790c0a00840e1914916461ad4337400f972a) (ReplayFast.packedGroup 6 0x95c1e48cd7078a00a491c42d1825246cc2768587135604a44d091b309da14cc168850a9357095c4d08129236613b48c4844b0a660b447ed870f16b5268609491b309da095c3f5c4790b0f02cc1e4c9a107920f9c1f48cde8793336c1f78e7884b72ed45b884651741095e12b83c904b604a4a0a8587234613b408091170a15161e094825b282a445c1e4832521e213b48cf850b982e142c05943c98252096ca0a91170c8a426483b90ed233e17bc059861909da335c4d086a3275a161a12dc1290a62141c094853104b64384a0a918309da0f247c5425b825214c43f589aa825304a4613835f04b614349df44939992266212dcc2713be0c94249835f06b204a42869163097a18dc8c183c515da096a4efc129184e124c4ef835f0a1a180412d4ad9870e13348f349dfa6da17b42c086390ab62b62249c49313bd2d6e6988e491bd2337c14b8d5d1069124e249802b184e0d7c12b81710a170f1466b44e9918622cc23288ba892704a4274912f18f602cc613835f025213a42498b5b184e0d7c09484e9225e142c63dc263024a0c325adc50d1dfd142e249850d025212f425c86650a15124e31d849315b32a9c195450b984e0d7c56c817108f2142a56cc129096e43b2274cc2706be04a41928ad904321c3c12b943308f205c427480b295b327ac7154ad7a29a4dbc1a449a9961623363368b18841b083448184631195200e7a98f268a171c3c274c9a119be0fa473c417182e23f5a130c66925bd096ea0a80b302e22b6212bcdad0a1908362308467119d05c645b84e8829b334463d843719b504a60b885fd0252453c0b8813d27ba45048e7807927b242241af832b23d602dc05a80df01c2038c28584ed01661c3c11b903b1bd205346988e491a0e3de20a6ce131c1a0f4470c4129825217f40b841299b5a142c09484ed02e247ac387908927b2095c6e1412982e20534180820d04b636b45ad850b09da04a456b836b0702369438788031c3a337c6c68d311c92398406391be82530c049b3804f025203e41b6420d829a05c46d68385064a4d141068fcf1b4a13b4285870f280e36fc6b981831a6201344018dd7201a0174052420d9b5a142c2768cd6829b05c46d2820d029a13b44d4838106b2142c3878cdf1c92370c1258e1d27ea47e20a6c1711b4a0834276814d0a161c3c72c8cdf1b8609841278e491c3a3c149c888cc9b8745cc42849a9841a05c44d483251b4a13b4285870f016636fc6b99407030634c402688031b86375c2f1900d0bd602926ebc55f15b1370e7e78cd6935326a46d28170935326a40a6820d09da1c3c66f8dbf071636340d78e5906263d4c8658d310062370c1b98ef51e0a0d5c1278e1c9b870a3c1098ff902fe060c6d488bd1ae526a6106850a903f3944059420d86be4e820b8c171041a26a48a78deb21124f748a0807906be0cac00280b505e2037c28584ed20760a2c6838d25103d33269fa8236994f09547134c9f857e37ac0cf919e935305c46d6850b09da26a44d5c0b319ae18041e549a9841a4c2c0b849a19cda39a41fa8cd08b0f4e142dd8587121926667b38386910f221c64f8ca70496375a443cdf52316372a171c2e3135615444d442e3935e26844cc8997133e2bdc78f420d827a05c48cb820d0a0e0b8c18f8381110e42449cf488785c60c7c192919702e2221c10c91831f3618dc6e18e82910f0834283941509da05c4171831f110e335c0594887878a0f2c8708cc885c70834283817128020b8c2f6939685c750040a69197041a141ca0a84ed02e218849cb821921c60d2417194030f3a221aa01d0e107954e5e9098303043e02cc00f9396a80305c430e8382841b465c0b882ed057e0834109810106be467c8108f9b27ea51040dc828d26ca0e0a8cbc387232e0e141af850b063e191436c879d21294e7e66480b3272f0f143ce51978c3a05c27c5ccd72129392e7798e3f00cb0b040324e3f9c7e3912703c54f0b9d0cce1998cb49b0734947fe4d7f8cd6269219ac04f03ce18f4679855b043d0cce70683e91c310cc66e28d17052a37b2171c2e30662392c6bf4331866a0cc46c142e38666381a032c0cd04960b8c7c5806484af337c6f4938504ae3d9c724507b922e27be334866b188923361ac91968ba7237448488f70ba6233249ecf05070505c64f7914f273e194c276850b228204f403b8079000a422400d80b7016a037c070828d02e2341c1598d2512792b661e58cd693df2b6497a939f0ca613b428585c320f64f642bf930d04760f249c28cd70cd227ba83dd39f0ca613b42e1850b272e41ea12dd3db04b622f48a64ad9a73e02cc32984ed0a16335c56c83caa72f337c3228e6d19ae0fa473c9397063e1b629fdc029003e04a29fac0b7017a07521abc3571cb148e69bb847886af363470e833506ad05360a682ff24714fa651993e78cda2882988c29f26214f8ea0c81d4a7bf2a443368a86a7534d1c48c51978c8a4ea2779c03300620002729c0cb039939467298ef2998f46548cb4aed8c6e2bb2662cc6b056533066628cc707ea0f9c6604cc7998e0fa472844e9920a13a447753dda28204f419653c18be640aa9dfd141027a4ef6195863b09794ea69ed92b31de94e9e4fd8415142d4e7e9cf835f12320d7c9a353a18a0e3a729cfc507273e3a749a3539f9d3a24629cec27114e54e6e2308bdaa72f)) (q (ReplayFast.packedGroup 6 0x55467f4bfd9fd63502231c40908c5127669b849c8847108c553406197aa306c0308bfc998f3f24663863d00563aa2663cfc9005a455c2f18609050932d624383a925b5327e57f8c939ee62bd263dc4910a52048c7a24ba1891e1914190811d024a4b1a5bac5e920552dc62f7847127c12cde05e929687e713f41e1924707e52bb63348ac495b314bc7e3417189c2407c0b849ad824a26b2560cb5d04e22a222c5ce9d026d15ce2a6858b213a15ca3cecc01273a2cfa2b2c0e308fd107e287879c873b15941ce841e93f3121496d49df93f2398c4ef8e6b07b2399a4fcd0c31cde39a41ed8e6493bf0f941e98e70937351a415a49ab935626e45fd437f86fe40324dcc3a3074e2f424d5c3a5074e2eea4d0d17d1e2d096e73d825a9027245c41988ef11f622c448688d1102621a239fc66923c21cfa4cec66912cd1cfe476891111be1cfc485499b92321fae3368c1516ae2c2c61e8c2b18860bf43f5442388463f72408c3cd08091fae244880e8b0f4ce486b8406883f107c80645818752300a2bdc66d18551396193832d27b200d499f84fd20090cde15982bb0bd649c201ac03500f2038406f8386844f408c26f4207987e28741148b06829b11d406c844e806b00d4613414394b24de43328e2082534c2446541198cd62b7a01ac03502863b3c01a81430a66089c1af8129023202cc7ed8337023f143c1e4411986be00d40a18533044e1c3c1ac812906260cdc28792eb1c920464192918901660f242259233239904663878cdf02f637a410380b31c6e0f249fe8e1d0902348c0488d30806b050c0a680af02520d641af8143023e0e040a684e5023211e485992eb0a1e05ec189850b0af619940d481a3214a40e45cf8035268915ee2bd8639063e16022bdc32b25f6428c7f28edd0af9142e6d28018829b0d7c0948143066e143c97587eb0252050c19b835f0a1e047c17880b308f60f2208fc143029a4194859835f0a1e11e41e493448233046408f414d82860d7c094814d0a1e0cde24791da829b050c1af8129166e05349758586829b050c95e847a8287142c0a6835f02520cdc9bb933b27822b4c6d2943d288e143c7a98edd085a050c105844e866f04a42bd83370af6142c0a6835f1fb6171c287457b8af6124a34ec61f1fb515ee0a680e902521b6c240450b8a1615ec10a8fde8af705342858da510220844969920302521a742698129063e0864192899b21da15ec1ef499b8cca15f431b8f4d1d052046285869d06be098c2bf855d0ab62a9c287450b82521a7428583368d470b348ac469d8a160f24094814d06be13949a2450b829a03a409486db08f1139617886da89270f2405944638b3e02ca12bd3a7146105360a68257064a0c7c1af8359025219141c38463043208447f9933b0a164fd4975850f09260f1c34e92330f3a49f466f8e491c3a092c272469d955a4242231c35f029a095c19291af08c60e1c05992330791118e1c3814d0bde118a1fbd3f515590f7e322863d25fa2b021e4c3df07920fdc1f583f1199d167e66b91952352331a233d1d70ef90cce424935310a1053612b8325063e0d7c1ac81290c8a119c199838727ea3d240a6821904224244285860c829b3d249fa92eb0a1e1fac30782bf0299142e2ab850a8667119c1c393f51e920ccc2cf90910c19167e12b83871e920c94094833721010cce12b838702520c9418f848f26ae12f47a48336829b47e41b9869d1f7e053405983330b3e092c71f414d996a053464988888b3f0ccc725814d1926270a233c35f08ce4bac2878257063e0d6409486451b4a1a8c8f6859f1c3a337c7248f571cd91a8e2af863d09ae2bb2285cebd102200b2233c257063e04a4322848f08ce156431e411781de045c9b044339ada10cc6b4446784ae04a419290810bfa134423c881e87e7157c8a243df87920f7c1f683e519b90f7e66983f31cd5095e12b943d06be095c1ef832b265a143c97583590606124c44380b308ce1c3c1e48d7319be48cc80b8dbf20763e846d4446784ae17bc1c38463a7ea2ab431043df86be0f7c28792eb070e118c919858688c70d641c393f506be0f7c28792eb2112124c44382570bde3f6456c8c9f1e0e266a1efc2570252123c77f83870b8e48cc19b425786be0d6412b832b0c760c14181850b0a1e0f7c05983871f7e3d2424984631e1612fa231c70f05ba118c66e8e5f1c8e362c8ce8e1a87bf0f7c8e5446388c6118423389f888c7287c23189f48a17095c1958303060a00141af83590a164bac351838727ea124c44381bd15ba26e44cdc2851b051a8e9758493070e221c7df86a31e9233447348e5b1b0a383406791bc8a174ef412bc35f02520e1c7a482570a1e44bc63d8337816613447284257870e3d2424683591e424fd41af825725d642242498887066e26e48f582871a4a267c4d2899d242a266a19bc8870d46396c6c28e0d066e272c33589d084af0e1c7a493f5064204a4322848f225e049412b84ed9d0618f212bc125225e04a4190835916ea08f416e835f01660f2442884f5108d04a612b812900f2074c070838684af36b4286941504ad0b468ba885084cf213c3368846806b083466d8d891bca35bc01a80ef02261aa435586cd0d123ae41338dbb0702391212bc12905a246cc276850b04ae4d12186c57f04c615742ad924c823f047c192830c8a17) (q (ReplayFast.packedGroup 6 0x1b541e68473080d0cd60848143064e1fa401a8771066a305c813433582860424193811d009e191410889eb06691fa67b6934a8dab0e0c9f183848bb72bb450f401192ce45cc722835310aa221444b8011112917162f98645198d050e08485c50286176c45c85fd0fd21b54270904d026d1b56192810b16d21b54284828b10a224345b78a7314ce2a3453b8a8f0752168c9454b6f83fe22c46e88271122d2da63228d6e93e707fc48b854f116209c42ea8dc10f421e9c3bf86f324ce44423f4c5db117217f41a6810b15ee170c3f481370cb21efc3c1875f1d7a26b44f4c9e916d126b65b7866b27162faa3f4c5db117217f42e18af7069a14a463d9319081e00ac4d684e10cb21efc3cf87e913e62dfe5ad8b698cd621825adc5c30cb21efc3c181ff23ea44448fd49f38cd630dc53f905523fe30e23f4c5c30cb21efc3cf8ffd218e19ac50e8b6913ad1cfe23b83cd1ef610222edc035064a0d3408585db0b8e11c428481370bfa1cfc4348851121a07fc6f289050a8e3a9c6d5473f826e2bdc2e186590f7e1e0c3af873f0fd227a43358a791dda29b24f4c1ff23ea444448747e996de12743358bea8e7f2bdc2e186590f7e1d7c3358a011a6e28322edcacd064a0d342ed8509026e17f439f87e88bb7176c2fe88128fd321a460c89e903fe1fa22edc325159a0d3457b85db0bfa1ad439f85b7078207fc42ec86109d6217239fc34d15ee1ad42e181f28d6b1ad437ac84709d6210a2edcaf7159a0c941a6864509c212dc84c86b50dea176c16e45498cd6152235ac5c30cb21efc3cf8ffd218e19ac50e89f513ae44145094143821217141928acd152e050c28481371b8607ce70e8de9270a09047af8e488287050c08485c503e63b241e68fd9006a31ec22084071eda3d7c1c341f3952e0c940f98509026e37a44ce890d10d207fc42841f38c8a2b644ce89f321b9050e2e28109064a2b3401a814303e64fec2849143008e1ad20f9d12f024a31eca2285f908463f240f941438b8a050c09b873f18192b368f98e5b0479050e08485c5152e0c94566814310a22dfc4344143828604242e2944d152e0c948b98aed16b6176e7b1853e8287042456685c5064a513454b93ef096e43b42fc8d9310a2246443482db02863db47af8dd30016391c7208d270bb634b44b6414390a2341c1c391f30285364e270834d143f2a5c50f4d0787024fd411e82dc94d707fc6c98d0694c3298454c8a6a9e1726040428bc29e0f424c8824d93a3ea476239fc5c50e7d2dfe4868833116223ec0ff81551b252d6e9c291f316b517160848325006a2dfc72f9117193a50f42e24ef58cda310a5bfc109064a44bc09293c126163a0c8f5899d21ba2dfc6c4ccd11b121544194866d131230545ab85cf185539165768e449dbf138c58549e993d226ba4fec9fd144228442718a089d7b19ac75cca1913ea280496a8a989d5303a423d4e7b9d06460a737c54d228d27a650b8a31126228444e889dd13d227ea4bfc4e312fd0426084832b1cbe421401a85091cca305c8a180491d420f3423b84029cdb19ac4c14e65806a3274731c53b1811397e4ce93a88acb100c2b284089c9719b47258a869cb74fd41c34d99842219142ac8f9694f72654408c66d13110ca67878bca82130ca4195834d006a04246cc8a7b182e142409b88111c7f07d42fe87e89c57314c2d18a30902317bc23885fd0ce63c8c4084a7b806a445c2fe9388947f28fc1148a7a9b330cac0fa899d12321fac19581f5021238844ce8d231c563662691c9191a4621a2715c5f321da00d419585091fea4fe421f84051f623b1c1c34d9990d224640fa86450a6a199c2f38d23a1ba19b47254c1b9b4a170a606cd23121927ce41989131162226c47d89f310d12f8e4f788f9082a233a0a1c8d1106622c444d88fb183621a2084c329065607d41a68e2b0212171c0a187e90b6e204a4d5c1551b3116de2db83c1133719ac48091110f021e6445388611196441447847e990262bdc2db86590f7e19ac3c187730a9244445f14549978a303461c8c23169e38fc4c14143842208644f589ab02850426194832b03ea0d340848a9713362bb450f4109a8120cac3f48549042208644f581090285392e5108c4316ae004616d80109c8b2bdc2e186590f7e1dcc334866b280a27bc78d8bc918522d5471fc15521ed38ae2fe832b065207d46d28e2b15da266a715ca97069a266c50fcaf70cd219643df866b0f06287c61d8c4123ea2a12710c2d321911fa610882190fd138665f983a91795384e897930e9c1b160417e8df58ca24d0a553c645092242149538aa6901f244c48c880f11dd375e4c88c1d1ee630c26ddc97512fe427c4c449f385fa05544f949aba8123dd40844573876a15ca0b2c9ab02c936265b08991183a30c458a8bd713d22a326c2cc1d17fe2f5c1dd8c428b0316045ed4ac19582313a60ccbd1189e2d744c68b13185e2a244f48c189b07178c30490c89adf4c648ab8fdc9adb52641a34d698166143c23c83c713bd357624d8ede9a47348c44d4d2595962c4c5238b03220a2c5a691c8b105fa33fa683c577218215346294cff9136234448988ef11c2193c66dc54d090a447a66bc8d1122623bc47d891709124092668cc5717b62c646108a91132a30d44f48b6483e7176c0f94c1b810a306a664c47f081913a610684e89837) (ReplayFast.packedGroup 6 0x1c6c35a8aee8e373a1c38ac2fd1f3e49243368329188630541d489f88dd3496c5fd46d5893a077c2db801106ce008c28a89a91d0e160617e92490cfe1b5462a8c210b02477a36ac66d0652310c66d8c148cff30f43368c50893b0e4c0efc023220651940ef85db15ee004401183670a2a2a5c9248e8700c319643df875f0cd227c48438061177e15348f44367804600442fe851506ce0e4c486849d0ada19fc4bf89888cff127435a8f9f0b6e4a44256866d0cfd1ad676f8afa8adb0e4c24e929114f626a42db84ad02aa451c80e854d0ada1fac62a467f9cde310a256d2e3185512762db929117fe25d45778e6f17d10e4e89b8b5686cf17f401191030022008c2fe8515152e176c4f88261039d077e1a99172839f2bdc32c87bf2492073c8cc854d03be1d244e241df890e12144bb41cf95ee19643df87730cd22aec0e7874916023dcc57c41cf8a9a16e2086ca9315ee196486387bf0f7a1d7c3b9870d0ca21274736875f24aa12b40208773021a327c17e81cf27e60bf43af8715095a1d241c983ad0e5e1ba433f815506ce077c13a467f985a202c670465197ca25c47b98bde8bb719a43358b548ba719ac4ac4587890e2d022b2c66b169d145610a91ea804717f49d480230022191431d93d30a3617aca2285fd152e3c44335917728c64c54453851502aa20aa28acd9f045223fa05cc5b713a202e450b4023802217aca22802306ff17f49d443058cda2d5a05cca2d142224c42a690cc8047004428d86450bd6008c33385fd159a2a5ca3290330cd602e20a1c4eb114502e68bb931515da0cd457b80430cb21efc3c1871501720bf441581550cd20d9c620826d214207d44dc40b996a248b411481f51c3a12dc19540238022146c2fe89f08023004431d8305028600d4011837f0a2a159405c85868b6f16dc57d864d162916de32786511839161e181828b0c8a18ec9e983050a1204dc486891710a221a40ff8587182e016c8a145879b9637441388b6104522b2a2b2c0350a563f6478b93f90882419a05cc011028600d4011837f15ee1454322863b27a60bd428481370aca45d42db867f0d6a170c57b8e030cb228fc3df80b90f624cac5454565826e170c57b834d0cb21efc3c1917513d216da28ac5c722f24cb436a8ec908ab02d429f437f860618e4322837f1f8e2b649fc843f20cd008e0a184550046108e09b8c0c80470044181802308460a2c0a184550c8a18ec9e9830511b614a478b840f10a224344f98868863f145453e402388aa008c0a18812804711540a180110bfa008c61380110bfa115448c8143121a00d454b86390c761914190831f097e1994428886922960b6c0ff93f9084a18246ec82f301c2161a22ac011028611542118565026e11a457b8ebd16fe16de33588fc8acb236c29491cb0642309a211c0350286004418286390c7619142fe89a127f2108c284856488470c0c46d85290846472a22ac14300220bd42db85d315ee04dc2ed846908a9174e2e98c268d6b0d4c42a467f88d22d6a2edcaf708d21ad22e9c0110b6e170c0a18af70c760d3419086b5097a138432c87bf0ee62dfc2a445b7984e17f40a1834d0bb514565398a67151a2a3c273c5a30d01008e17a88fb121a008c67f93e510a207fc40744558b8619643df87bd0f0611542738a61017219fc2a78a8a89cf07fc88885d288ab129422a8a6e894b23cc243867f12121544483445597ca2ee44b88bdf16761c6c5fb41438022050c18f8c2688a34fe42014143802218e42bf4109a10a1152008c143006a004408485c70232484a0c5ca2d13a227745088a09126228c450b8551090a451a08cc5fd25dd0426008814302120c9c401804f03ea24f408585b70eba3b342fe8119094a27f4228818b0b46244a0c5cb6f22221e243c586c70eca1bcc6dd879d09ce151484f818b14ee02145e044e7982a4b245e544a5894a11442738e2b0b462ffc28a8bd689cf139c88887890f161d943798dbb0f3a1454257848517811e76539879d23862eea228cac117a226346268b131512021422844e79802314c7e88bd8894b27ec5138a090a2a28c208ccaf70b8604644fe8a9315ce3bc4273835305fa19ac44a854f222209c43c08ded1c4a19fc252936282332bdc3358a1f135a0d4c08c8b0715d6145458249ad8cd6170c32c87bf0f061d7c4d68b5b22222a0a50fc9f5143a280428a8a18912b494c5f7475da22e399429a45b78022050c0848327009e047473d8c170bfa4c642db88128b8b349484991f48b6f050c1938109009e004408e8e7b182e17f498c81f50b6e050c19380110212013c08e8e7b0bfa305c98c8e3f08d319ac19ac84706a62242008c143066a484c00883350212050c19381f502162b4c23485c50eba3e7c7258b6e8ebb492472b92931c9612bc61a8b6518422654907875c8b8b2bdc335866913de4924a328a1f16aa310455d8fd488d32b4c193804f0c8a156495985c480230cd40a19213066a050c08483271006013c0fa893d00222da444a936b08d24fa25b7cc1f188e138c60044698652395c7258a9116ca315458c846913292da629a90ed0bce33446c48e4e80230cd40848143064e013c0858011112a2bdc13090bd0b8619643df875f143f3c6c69b9248912b36641934011866a050c19381f50a6a43b42f38010866b050c193803502121fa419a93c1182e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ad4362472f8c8a491c6ae8ed48d8b2b7c57e8b0721f6290235ac2071502298c8738a788ba708a420a89aa840f170c0ff820704e2163e5bb9110840f081c61f858f213a47d22e7cbc5184629fc61c841502aa41546d0458793ea284c50e90fb134916060aa8ba289cb1b6c178919f288203641c343f38ba610a433583df96a2275c5988b4b169e2b1c5268b530477021420a822903fe34649358dc6824b436c12a40b987e62462034c011024a01a430592b1133a246448686070a7a4bfc86e823b0172214211dc5f718d642b40498f8f04a908565288a4b149e29242438c4a824b01a411d8a97287a04940fa82150b86348a11dc3df00222b3429b8f750cd222c4489881110a2226c114823b1b3d0f7e4b389188433121c17e9124824b01a400885590a2a47ac1ce821917360f7a034c069024a24621f9c90d0b6a4f9a092d34700d3049403486070b8501a603483f30cd21644312849c87e700440928035078601a427e83f325724c3c709853d0cca009c1b9825518d60adc362918e824b049448c801100d213945668125152e4f9c1c985371eea244c44d82fd0c9e08a46cf823b130225d44c68cb512d913960928069152e0044322848f0a6e4f4c7ba84e518aa30d458c8b65132a28cc114858089cb004429b8f75024a191424793d300d221441c987771dea2a5c1148d9f102208ee0aa857a824b01a454b8011024a19a42c89465152e192c24e4125891e14dc334812528ca45cc2dc84290c8a4f4c1148be31c2d049601a84fd024a2e848404125806a13f424786451c461dc4092811d0f96103427283bf00b501a601a80110b9e01a411d84ed0b0e14dc12a85351eea4d7c35a86d50e5e315462b8c3515222c645b28995045205546ca472f8e5e1dde3368b0a8e5f1b5438dc66d188e310c5e58c2b0e2b10543bb46d5945a27444ee8a311412285c12b89af0c9e15442438b788d6b004401a85cf00d213b42c385370a6a4d7c3348651a5c2192c33589ef24922a146208b551852208c5e445cf842213b484445878bce43b429b853489db00d4322848f09fa388c092811d267e13b22c0c1551b3d004600886010b0d07c65a48b57167e2d742c08b6303e22cd22c3c99d0022161448c866d28bd16064ee8b650b6a2d72252c66924ee1276335917328ca492461d938f1791050e0a188a686cf2bb42e189f10cd249dc2b6866b13de519478d87bf16aa30a42a79304817302e443441dfa7d2243443489190172245a0c5d1531d55043632489c6817316d40ff82db07720c12030c66916a9008ea22908518f617e4092841d17362a9a008c011004602e401a80610be20bb438d810d026e062c0ef890d1fa616dc1b38aef15f62c5458b8ae5075212142d1911a86cf0bf41b3854f093a168c60e8bff23b24c6a24ed3b10eba1d8c6c243679802307c6298e2b090a0d9a0c5c5b7144e062c4e889dd1d0e0bf436a4367845215347d641df8e5e2d72086c01100c20bb438d85f1006a0f3c05c802315ee170c1b3813703be15b43df87c30ee6127445c810d0aca4ec457f8c9312a1043624e842f15ee170c2b687bd0f861e4c3df8773051e0bf408693b1094a1942086c3530b8604344fb890e893b2bdc2e1856d0f8612742b293b11c5915b623486588acb19ac583449d8b862bdc1a986590f861e4c24e93b1263a241a24ecaf70b860d4c32c87c30f26237438a890883bf170c57b82ed0e3617c424e81df0ada22e42b2858718960d4c442456d8ada44fa24ec66b16a50d9e01185c315ee0044030871b05da17c405c878f0d6a2db41b3849d1172173c2c082fd1071127624e90c68f1f19ac50e471b8be208542c1471593ee2a645e946b58a9e154451145818f5e4ec4424456d8b860d4c32c87c30f2615b49d8931d16b115b62e18b331679018605c801100c21c6c2c08aef15f62c545858b190d6a2c4c674856d1d0e2b922c0c0110172018438d83930046395c54b85b71b860bf42c085f71fb24a44486854f2246244a2c0ca970b6e19fc38a85808eef44b44b087c8839f0bf411485511f59018605c910328ca02e46e180230b861c6c00885db24922bdc1a982fd00c219642fb8fd90f7a073c252471b9b8602e401180110bea08542848137159a4bd49cc8f23110e0b96172860c8b9f121c55944c78aa21d2433487bf17c242da0f8c48509c607c205cc0230022146c263871b233e17c42e3852905da243405c872f0f1e1ddc57d8b1512a62c5c5728b03208e173a3c7ce2b0b46153c4c88c1d17ae173c61847778e5e245c3ae93b10eee375a397cb6115962d8c2d1875c817302e44ee471b898e4ea22a4cc430cda3152263c0110a36008c57b9033098e17c42c482ed0dd21c6c2a4872f0cd62bf45838af3129e381c56f472f85fa19ac2e1872f1202153c3d7875d184a1224607475d8a9e4ecc3c7472f8f264ec44fb8c3e8a932bdc2a48b0f15fe2b844a88b0d259a2bd22a4c3c10b860d4c32c87bf0ee6152238dc8490cd6284c50e892b13ea381c50644c78022008c28d8aed28ca2bdc37489f122e62b34a04866b098e19a462044c78b860d4c32c87c30f261efc2a682290e92163c6bc84c71e351ba633588a6804717f401146d5945a284450489fd19b627ea24ec66b13ea28348cd8a1a86cf19ac50041df8cd62ce2011c01106ce008c28a8a9703be16dc24e86d50dd2) (ReplayFast.packedGroup 6 0x12140e740af80d202bc0aa85fd0b8614dc57b8157026e15b43df878302f2050419a83530aca444c42a414195ee170c2b687bf0f0619ac0a04179826e2bdc1ef4157802202e40344155815e00440348a970a6e2bdc05c81370cd212720a4d1f3070d050657b886111fa47d41b340b982464212057c011216601a429690ed0bce14dc0af85db0cd24b7c3358af70b86304c5848bf11882311424284c680d3055c008864500d20b7c2998ecf25b23f1c0ef406982821804008806902ae05e40578141029202e40aa41f994122fec2da8c0282ab02bc92483290cfe0854256414999ce0c7a0a0c01102ae01a40bc80af006a07e40a48a9702820afa0a4c155029217c4176820304322f5c5728bd10eba2f6210cc8fb121a0856340891684070bb42f88aef17f62ffc3ae8c00829305540a4820317ae2b945e18bbb17b22f3410c42038cfe23ec10186811cad080e5778c0317fe1c5460041f9806a048c29887f719ad05e6303815711a2055c00880690bd640a428a85fd152e05540bc867f0752152484587810f1a27dc44d417982ae004403485eb205217f45f9866d180505564e889dd13f6282450b8a2702aa28b2034c157002205e40fc80690406299c5398a7d151e35ac5448487082a0ea4983420380d207e4008817902ae077c30086d50292245c1018bd715ca2f0c5dd8bd1179a47d432782fd090e3c4a101c91704e223ec20a8203162631345fd82fd0aa2193c243922a84073c1c535406982ae00440af93df0022055c0af8919006a055c008817903f2057c034864503164afc1018e8b27ce0b6c182866d179630ac623841504e2387c30890d71c5d080e74593df042a315c5ed8b65040630d210ac393095a19b45e58c47040710541388e3280d326a436a93df072612b438d8c57180631540348bda83f317f4008817902ae369430389a9152e22c4256867f05fa492424383290752244c32792da82f3048c29890b304d615c40fc80b502f22e3a0fcc2d90141055e008815703f20b7c13041f98022055c16f946508d2191400881570a663f1c76782df25b210bc01a849507e645cc10a89ef0766153c17e864b0b860f3c85b90b90f7e1ef40ff820303f21e0c3cf87490e1a44f483593f3091619ac53c4215a2e6192c4f783b30b8608540ff90b8892b11a400881571d9e0b7c32285331f8e4b6424a917309ca0ecc32585c3216e1efc3e187830f2627dc92489ef0a9e444c946874889cb45cc32583b30b8642dc10a87bf03fe1e0c85c90a116bd12568c4864525b23b3c2998035024650cc13584bf0ae2112c791915b080e3b0c0d144698022055c76782df13e10fce299803502464aec25f915b1d4e068a1ccc04d21450cd644983531091055e335829902ad0c7e09185312052181c24a85f8847717c496e415780220e640ab86db05e24af20abc157073245d41de823b15ee04dc2b687bf0ebe0c7c1a98335111a224c44583bb11110c7e57b83bd0cd60c7c47e43df8cd60cd475c43bd8bfa170a1ccc23b02ae45cc234946507320ece33485908733192c521856d0f861e4c4f889f70cd60d9e5f68a99178d0c7e46b8a99119508ee0ab8011024614c4814823b0be20ddc135857102f24c0416cc04d20ed09ae1b9912e847700d4814853102461fdc11d85eb06cd08ee5218af70cd22b142b687bf0f0645cc433866b13e243bc6204157806a004432281570c2e155c859815f0c0e062c2e1863d07322e741a686690b2242dc3df879f115e081e135866b13de2f248838c2882af00440578157002242cc334865102bf057c01a4157802242cc01a83cf0a2a17f4103823b063e19a42c8815704d719ac54241578b7219ac6148b09103220541148353090e16b432385e7216e1efc3e1875f0ee61d2436f91c9077a3bb41d985530aaa01040fa81570cea09a4135868505b2019a1d9c5e70ab2121c28b83bd081e360a18fc011216617f4924423b8bfa176a103c5fd22e505562a684870fcd052659a8b61167e2d345ae84e716c501a62a88487082a193c5bc4011802214dc0348601006a01a400886db05e23f4c03480110db60bc401a84771f82055464e8acd085214d48cf823b02921b54489890d0a9a0c7c53581ff0f021e2c3cc86f3040e0ecc4b6910513250ece3ce889b090e0bf4940420798663c2c9ac414980d2004436d82f1006a11dc7e08c9d02aa170c0a494890cd60cd44b7896b130a260c3238a98829319ac0088069159a00d436d8c9d05e211dc7e0842902aa081c29a919f04761ad41d98f75066a173c2c386c50c960bf41ef84e1029235ac397854d23ea120c78943df8b862d6c5308a6315061a04536423b847619ac1ef8958840f4b9c12a4155802214dc034860100d200447ba848f0c8a4f4c01a86db09da400c27e84770bfa10a409284e50e5e0ecc103823b02aa24c44c88953132624fc4c685510f1d05561f9858102aa2c545728b130b8a291a0aac3f30ee205545338a8f151a174c53e41558eee153c138878f17ae30c40aa90f88f1f193c11485a3276a47d23bbcc53186608a40aa8d9d0a82366a3b8cbd1189a30bc6278ac1045210546f745819616310c5e58c2b188e2a1c114841504e237ba1f9c257142e28c42c089ae84772cd45b089dd159625745a68b6316ba08ec529420788520fcc35a866b125624e410389828d6b3dd433585870b9e)) (q (ReplayFast.packedGroup 6 0x183415d86610b2a06fa19ac3f3080a0cd41ab845107420804334866b16aa0be4359912707bd0d5e202835688a34d3c6bb8307229a446463582791f5640f410183870c1a037c15d86610b2a0b721f9c40522e610141ab845107420804334866b28ca516493183f2874310141d04451866a10141ab8653000a50fca3292b728b227ba211c4f3054d101619a8e271bd607e42fe8255003a027c06c907283f309e40fc9072866b194c002833506a6101421192b722e60804334866b150a2d5417c932107e50f7e1ef89ee88470a341a98653000a35dc8a6945d1b463192202c653000a17f43008405084608646bf82050cd6275c17c848a884717f43008653000a108c100866b08a2122c315862d05f22cc45a984690a262d2a245d3210d6630fa234c5370c0217f45a1864902862d6a228ca4d24222a02211c87f048607fc2c7866b04e22a6a202c601060e453488c82c502be05cc29b8ba487e727bc35983df8c0e31021d0c653000a4ada1b9d1f50f021e344fb436785ee0be44df4335851a0d4c19a8357851a27c219ac3570ca600142fe90c7156e19ac53f933d178a260c5a7833526990d5e32980051aee4534a2e864302561f8462f4335a0aa0cd21a9c653068f001483f4335810a3f12199c32923490cb6212805c8657240427588ea865309fc567836e864f3194634824518b10c86a389156863f11547d54313828a0d1a186c30714b60db20e7c04b039d0c1631b93492875081e1d98019216e1efc3cf866b0cd2081c5aa43038cd219aca029249054e2af208dc531070206940d4811b1b6906fe8a6834b031614dc0df430183760d2217ec1d1017d0846108908485c70c2462d42dfa0b245320f8c66903e10b660d082a1070d0a9e087913b246a1962151c55119650a562fa918c851b4c2c4ce426b81c20aea127c3610715090e3358a38843319ac4db42158bea0aea108d2a92631080e1c381f9837a2b720f8cfbd230d077e335866928ca0d4455e41dd838202fa0e7c9b908fa02dc146418ba19e0db20bcc66916f5057e874836a82af213441a884b0b6620ea0aad2d306d505063298005972a0012091ce51080e02ca08ed2c5021b13641a540af8a563fea02bc40d00ad01a642e8868807f277c05940179f060d2a008c8fb082a2342002c0170022001418087750c8a00d41b582d319ca4bfc2c68b29257a4b1486b94ad0996135c2024005802e14dc0089203000a004400b83010a7a133c1b64005807e0044002829f0602420c13c827f002e191401a836d070e14f40b98e8525fe037c5568d5d0b26101a02bc0b3078e167a00bc0110602005c3fd87750a7d005e00880170ac23a1c02b830106d63a1c002829f00473a9c1c3401780220c041b5803f002e0a9c14f83870c8a199c180836d0caa06f4a22853e802f00fc0088005002e41cc2468dea802f0044757834d000a0c041b5803f04fe0db49fe80571942008c82688bd026e011c00b8c6b110e21442e18137110e04341994017800a0c0400b935e8047004401f800500ae3abc180836b04fa1424a22802305460e1c7b68d071b85015e180836d0fb2133a021c93113f602144d7403f8ac2004201dcde71a22377c6f1803b22b9008e180864500860474406401783d20db2008c0690a6e02bc0348e87002e004405782df00d2050456980230a1200fc5698373006a0e84305864500ae14ec02d8b270819015e3058056807f00440348017006a02bc1d0860b0c8a490401f86a7064218f402bc53b0a422b5201fc32b173614ec99b81d3017d005e05780691d0e050400880af05be01a41898ad328122a5c01f936b23da005c09183250a1204dc3f48e591c3a337c1278356802f0b7c5698a9700ae305c01a852d21da10bc2888645210a142409b8d7302aa38dc70e8d8d1cee38c40ee80ef079a39cc00b8157005e14847f44157834e112c201407f83ce40ba01fc645002201a405782df028200d45698a97281214b48768313007e048c28481371bd20554745807f0c760c849e98e591c3a090c1ab41558882114203fc011064e02bc16f806915a62a5c3228141281200fc0918509026e3634217851102f639dc7458e370ef239cc3ee87470d8201fc2908da91e76508203fc34d1bd2048c322905f27a6064c0f98d31052a0b8a01fc2df15a62a5c29690ed085e14440bd832d0656421418191ef04aa142409b80571c3a38dc6f4807f03ba00fc73b84470a46069a01fcd73007e36340778313002e39cc1e6838d21aa1a940894017872a005c3ee4141815e01a4322929c8173182405f40af80d214dc057814101720044034852d24be04dc0ab919f03e2057c0aa81f902f2315c6288b191c1a30820bcc5b5121905560ab801100d214b4057814124be04dc05c919f02a9057e4e889fb144e28445048a3105fa0ea46fa4157815e05042e1801100d214b492f81370172467c2524155a8b605520a0c01100d219142f58d6081730044034852d26be02be0578069002202e40a0852d21da18042fc41418c0e02ba05cc0af0022155c0348645006a062c8a98f9704220c32057c01100d202bc0a085370172108a0aacbf3187a311c60a8e190f090506057801100d214b4876815f2166179c29b93e90282244c2d4891882834fa41c98155119a055492485b71cae19b462a8141184105562db8b0b18862fcc6238c150283) (ReplayFast.packedGroup 6 0xb4c1c382b706b73e4c74c42e58e961832092c125006a2a82092c12515a2372417241258b362e0c28c8b890bda049452a8717163e0cbc16c835b170a17f430293ed24a2278c5c382290aa209c438c922328a609946554519824a295416c835b0e8e2e12092c12505cb2e045c541258e2e04942fe8aa9171104962cd8b83024a0bb41724125997e17d43208387037a14fc8bd85810a3204942c347178b362e0c1ad87170e9229543a582e5070e183455593f485cb0d6c172474ba0fa50fa3a4c35b170a0b6438b8b890e8f278c19dc5a905b608a419d8bdc8e2f257c2cd8b830bda1bbe11a82f10bfa4b4460442358bfa18841c392cf0c0a08d22cdc56b01650d6e05986ef0b360d6c38b459b95421bbc2ab86410c0e512c3a383070db2166c4998d768e8f29543038b870c022e2416c8b1f13c61cbe16d87188ddf512c52a89e30c022e243978b8b006a2a840fe8ad117ba1c1c37792f304da19741a682db0aae181c5c38719163e0dac69083c51e0615fa397c60120c11c6e315910c8e3307f4a3b471782822e2a36fc217041e00b236acef300cd092e132824b1c291b1601a83608d83332c360826504a637ca360ccbb049a32c2160d1830ab61564213424185aa50942ca833d1a4107661608241235906a60ec87ff0482474a096c1a9034a03e409646b594de4a5455846a7801e0d4a34ecc31160608a450b4681a0de078c14285ff26d50ca6194943e8cff0ea468581f5057e389c6f5845f04da020c993874b087908ae11583c4832f081417c8153271a065c95087168caf21a413888b08cab1a7415d4651809a38d48588d608c97116421887ce88d70f442354631806e019c3c880cb1b61128625081e6887f10fc7724617a7fa0b72301c835107620e441f88451afa21322edc5070b3d174e791826b00f1173e05b847a8b8b27ac25e45b7925e2484494891b124635f448f427d8c0621a2101c27d040516ce6848d8f1a12341469a45638ac60e122d8d08f005a085ca1e4313965a0c4c01645ad8bea3d1a2d2cd711b15161e85f918e8b0314ac469449b8616126a2bac86911a204ac64180a321a620ca02dc64108e24ac4a1e91832676418c31b8e8300b648921aac355108d15ce3248647181d088e94c822286030c041c2456d83c24c5a2b2cabf1585158e7d3838283ff26d44d181ff146d15860008feb052e3552273c66d1fed0c0618084e68aa720fc1d48840894b129441a820110a515269548cf88a2f009c1848d6c82cb4bac287816504b611e47344515a5524ce2279d157085513b627e8e81024250ea273d21d25d113960909084898f16842b943f9874a0fe47d14373840a0dca258cadd056d096e12d8c4927362ed2256d0db137112961029322823709c408d8196893b2014925449b89363d3a24ac7f1242e166a249c63525b1122e3ba92d70b1911a68958c99235511462028cf286530ca44d3440b9bd238741208e48880b00ac92143f3843a000a0fcce2703f237aa1efc5f708424a7484d86310126178c13d87f487431c947db437d8d8e06221b9d04122210d5e17c8ac8865b007c19641cf839e4e6219ac3a909610b8e00182d9869a309a157c205010a3432154c5a313ed093e0f78254847714a49aa4219869e4d6a103c02913a5080e2b182e283e71994154416785da2c9208dc2050e31041e025925680af0fbc32b4017835a0df2001c28d0b62080c10c8167002e000c02b853120520abc08381d1253d041e14685b10406059c10c801718d6000a02bc35302ce0a342d882030432005c00182eb059e194c02b847f0c0e10a4197817b0b1a2ecc97f81c10386142409b8e611cf236346d48dbf1cee034c02a80f308b23dc47948cdf1c6e3d7c16c40578a763a42001c607059e16c432982f30bf203a4070902900ae115408384d10005041e989849280af40a429b8d61007f142409b8c72802f0d4c0b38219051a16c410186532266005c5d985eb20520bac167832f02f6163497f81c10386142409b8d8d1b5236fc0798f7119be00ee7c88f5f0341005e1a981670432194c14682cf0b62080c179930303a603a406d80e1184e00ec00b845500ae00fc8148e8d0235015e0d481a11fca198c083915b236e0d2a01fc005248a015c6b484d1080d005e183914d058a057c00b8cfd06961374205803e80770d4c14685b1040608640b382cf05e6038406d80e903a6194c28885370a5a15d48b481a522b6148c1038643236e45cc2518653000a07cc28683cf1b4600ea0f9c40d116e07ca103c0050a12491402b4167851a16c41018353257a0e1c0e88fab043202e405f82d502ce0acc791823a82cf16c42fc9029040e14dc0b38d610c6a402a124c653000a0d82121c361049108ee16e917284330a342d882030c0a086483981d10475086614685b1040608642fe87b5065e05ec3298e8b165214f41bb81c1038640a409b85091b1a4bb46d48e611c6e03cc1638f7e8433194c00285a5051a16c410185fd0c020cd412785b10486086219ac5fd051a16c410180190c0a0a243298005066a093e329800502c6093c60442438032090c00c820113350cd6214866b267a29fc5e28c23187241546e7424f94be074c127424386ce35fc33593211439086632980050b62086454a82430cd60dcc55c4203880a0cd48b941bfa69e35dc183914d223209e481e8c6b0406))) (q (q (ReplayFast.packedGroup 6 0x4140b981b78a2224ea0aec0e101820e2209ac0c1026a03841c4413582f637ec0608daf0f5e1f243f68cae8263060c1d040eb8cba1422060cdfb016e2c6c6f880b515ba345c06f8caf002e18ec3e480ed1c020304633843701d6365c80a8f7703020a3c14b8d511b8a03ec0278cf31fd20e342b5918081d702d405b8add1a2e03b47008437163637c406f8caf01ae03ac3d1868f0e4a115467a812f8a2204ba075c0170c7218ec05b8c67051e0a4c09a40d7802e03b470084c31bf6035c65787910d061a2434687330d5e1c94367875b1d1e37f426884dd1c0635d46768df91b2e1f8c0db81051aa203ac6d784cd0a22148c097c93b1bfd03ae2a191d50c9605ec9038dfe81af37ec26180170f9203b470080c1016a038406b80df01d637c468b8daf1bfa134426e8e031aea150c0d787bd1aa2011c09886930d2a3d0c3a086cf19da13dc37c8d97094605ec81d812e826303b47008c671fda40dc0bd817f051e0a4c6cb8ded28ba04c2075cdfb01ae345c01e80ed1c0210dc2618e8f0e6a1d0c34880ea826b0da46f6403189a204d46fe40179bf6005c701815d195e00c468b80d91b5e03b4700854301b637c43e486310d121a34367875b08da02b472940318f9e02dc0188daf163637c40ae8caf0f9203b47008f77051e0a5c1498dc51bda41b42f087e708b237fa237cc670ccd00c66fd815d195e005c70180310f9208c4346875b0d0a1a440768e010a8602d421b8fed0c9646e43e543a18f8635420aec0171c061f240768e01018202d406b80df1a2e36bc2a18dfb086e05740bd818302fe35446cb87c3099e37fc2888459074224ea0aec0d71a2e03b47008dfb086e005c70180df1b5e150c0708df10f9203047f686970eb61fa423740eb81ae345c06f8daf2372354406080b50112147c0bd817f0a22133c6cb401781da380400b8dfd00b2116c0758d1702ba37ec21b8df901be36bc0708df100f61f240768e0101820b0c0d887e91f310576075801702ba37f22c9c4c31d1d057668b8caf01da38043e480c10fd61d540ae8dfa8a3f030405a91b901121f743e5415d88b610dc70840eb8f92035c06d8caf1be21f6406b80d91b5e036c6f8868b0dfa03ac64d87cd1bf104d626184d30dfe35d2075c0db1be203b43f48e0081cb035c6578dfd01b236bc06d8df101da380422d80590f9238142038c9b209e1fbc3cf8682802f1f240768e0109a237ec70280171a2e035c06d8caf193637c482786150d1605743bd8dff27f2161435385c8802f319c26880eb1be203946d787791bf603b470084370106381405a8c670b26147c22784550cba181c28885210b860d146cb8bc1281e2b9400b81351ae9147e28f845481d737ec0768e010106319c70284d105ae185436c83ff195e03ac64d8ea702ba37fc9fc851f0b251f9e3e480ed1c02030470287e70c2a3e123e7c0ed0f9e38023f5c7c90d0e39323f4c6151c091f9e6898dd48fb33ad4702446d8f9203b4700846d1c091f3e21b8dfa87e30fc470247cb9aa21f0c6ff47c981da380470283e71bf51ef60c18f2527551ed67008dfd07a237ea076c0e901ba038c6f88d17195e03b46898f3c81db038c65787b501d90f8e1f18e048f6b37ec3d8c3ef1c0903b60738daf0f5e1a2436780e71b5e037468b80c101da11ce3d88d5081db03b407187bd08e610243da47c382f605fc6cb80f923891ed607480e30f6911ce07180e90f6a0e5c34586fd01c6037468b80e91be211cc64d93b91d7637b23dec6850d22038c65780dd1a2e03a46f88dff193637ec21a904b22fe022c14782930ad637149ae8dec81db03a40738daf01c61ebc07683fb0f6b326c41e47b18306071a3d7c1b11bf103b66fe86890d9e1a0c35780e3195e014c0738daf01ba345c0748df101821ebc22e8dff0f62130c2698d7519da04e46cb80ed1e66481a3d8ccf51fe2365a3d7c68300f61e7e9998df88f3b365ca308d748f1f134c6ba47778c7e33923bad11d23751dc67e18f5c87730be410283b9224e1dae16b921a8ebb14ec59447518db6141a3a5c3610ac51d266a68c8b048a354a38ed05f22de3dba36bc5330c822a72314c5770eca18a2322c21d18c10dde1bb8b288bb3485c302824f04aa3a2c1a581c303c641cc56e8dea8323006483981912555158629b81728a270c1c2454453904a22d2193c45306f20c9a229c50311ba1404475848509c21974300890f06be372415f864d10fe213444b886505ee2f740fe89e50e0e1c044178787003247d44568909276e152c8c14379837a18741c3432788ee3022164c4890a2507662b08bfc832b006408ec5fd1aee0c1c303815f023a0d643a48186823b04748ee8195001e04749a782d9043a000c0ec8c651f8d07660ca82d9269e0874001811d1f8e06540078d77060e181c0af8281269e45341978c7118d21d2c16483790e3a1b5c8d681d9064e52b46364379801e31c41b1832f06f10656303934f1b9206543228641152e087413e8c64832b35dc2ec811d0ccd05960748452823b36948a6875d03220e1c6bb8281269e0bcc33286630ea2435c8148dc9032a4f6c16c821d00060594303914d03220e1c0708663060e37240af811d17591d769a7866305bd1d2e981922e8e9315641ac93d90ed62b5a12bc00304ad1d1e32089ec8e2f14c495a45878c7e17d486f85198e9617d41729133016e) (ReplayFast.packedGroup 6 0x36ba075c063001a03aca43825081d7345c01880371bf601a41e7800d002e022c0278d9101d615ac07b8f77051e3b346f682931be2187400b8c67087e11fa07bc42f075211fc49280850202267a075ce05079e39343428729018637ec01e801701d610bc23f860f0582431c2e540eb879e46041d8838d071e29646fe8a1907f6380c27184f1141e4484513408b9c0a0f3c68b8e4d0d0a1a4400b8dc50ade03ac21784711eee022c14783311be24c0c58e40eb88fe0b8c30785ca806f00dc0758e0301ee3e0a075c03101d6345c083c04b2162067c23740eb9c0a005c00680370f2e01a46578dfb1bfe0e441e79013018610d40bd91810ade3a7c6e240379aea37fc6fd8069079e38140758e03006e012c023804f1a2e32bc6e282510ade45fa075cdfb006201a41e78dd307f632bc6fe845d01d60e249e78a071a2e1ce464d82511d62041c7a940eb801a03aa01bc03709861384006858a806f35d46ff8dfb006201a41e7803707fa37f49e787350e721a447588ced1b2e04a40bd818d032636bc68b803d018a46d2094c069079e00c41fe8dfd279e1ce47588ced1b2e003445e40379aea37fc6fd8069079e00346578037025204c434186af19da22f46cb4131995e01ac7268c9b04a23d4c68b41299bf600dc03483cf02f6404c68b8199032636bc6cb8f1d0461041e0c983a081cb1ccc35783b7002604e2018c031195e011c0724031806201a4031840c81fb33d40e08dff01e706dc29f40319c02005c07983691b5e00c408381af1bf61e4434486cf0a8e394a075c4c301d503ce7008dfb01e63db465740f3802e3a640bd819901e501a632e806881e7405468b406980d2003428740699c06003474e92ea801b04c465780f31c020034701806901fa37f40948d7507e2128c6fd904d0f221a0c35783d90a8611b46d784c309810f663c8868d0eb61a243b684f70c96130c232413180d2005c9d24129801a03f46fe904d1d6d03f6034800d1c0603cc70084a307b204a426184cf093a150c6d781311a2e03f46fd44cf8252123c006873a898333b42668d96893b003470180f31c020f6403488ba8253003470180f31c020f640348129024911b62a18ea71b5d088e6768d7481fb3a3c01e8437093901a600680f300d203f2094c4c5020f16ac6ba40fd9c0638046fd840d209a100c7628dff0862232c2a18daf037a14fc63c944880d338140068e0301e63804633852f1dfe400c90484c113d637ec2068e9d000a03f43ef80690252371476381e31be237b430a82931a2e041c6d78ffb1fc104a62b783c104f900360798e010946005c25a8dfb044613f4094842f001a0da67bd8cae801b003463380370f221a14394924b07560ec46fe838d1c0a15bc6e2903119e5088e0798e0106d210bc11184e888cb3f3c6ff436981e638046fd800d0946005c9d28caf006e1e4434287290b360ec2006c01707a20fa46fe800d195d088e6fd8017086e088c68b4129825237ec0798e01002e13f446388e5086e119468b88ed044712340259049014104a60798e010986088c28181291bf6005c21b8d17091a012c23e8daf02f6064c6cb83691d4232ba1b4c1ad01a61e4434481c98d9e151c0e442239bf603cc70084a3002e088c6fe800d1f9e32bc6ff83e9006e0a5e3c8843107220a5a111cdfb096e03cc70083d104450a5e3f286848447005c459850d09d210dc68b804b28de0282079c01701e611ec1118dff08da0a5c8268e031bf603cc1b48e9d099e147c68b8435119613ac468451f81e6005c025847d211a339c23f44cfa546238a236c3cf1bf60e4425184c323ee067c68b803d086a0eac39387310e661a349e78e4d1bfa0ff46574369802e17f423f42979bf6088c6ff839101e6128c6e98503195e381402b8dc506d2369414b43699bfe319c2e188d1122e10d420a8d170ca223ea14bce050bfa181c54b422381e6005c23f8f89052e380c6e98caf094637ec079801708f638141fd8dfd071e015c6e2847f0582140c25b84b5005600149548ce704450a5e079801708f613848268ec509c210247b6838481e70a5c0798dfd18ce37ec77f904d0c76123c36c8e95195e123c31d8ea706d236ba079c2971c06128c6fd8eff209a0f4c247853f035607040e183491b2e35d407984c502721ae43b7835309f10e866768d9687133ebc7264297885e128c6e98caf1bf600dc14b83891bfa44a492587310d1a39340338d17019a40b46f8438987f6057214bcdfb1ba632bc6d787b1052d0da61e7842f0946319c01b82310d0a1ca492583ab1bfa0e443bc8dff0c0e493a14bc0cb052e00dc03386830d0a1abc394924b075637f41c68013078a130c26a87b31ae90a5e01b83cf07f6019c6fe86850e52492a0aec5c7246504fe14982971bda1a046e240fd8256049c07e84b8826b011407241318096066401a8ebe825f164448c40fb8192353c04440ed82f6060409f8d9681cb005c75040d7886e1c8a060c079002f1f240608daf0f5e37ec0ae8caf006e3d6c06b84550262345c0608daf025e365c0be8d510096005c07d8dfb02ba03943e480ed195e18c43418725026a3804288893b1bfe0e5c5cd8126825f37ec3e480ed0182057465786310d061c9409a80171c0202d40828173240e04ba098cdfb0f9203b4060815d195e18c43418725026a36bc00b8e01016a05fc0988d971bfe)) (q (ReplayFast.packedGroup 6 0xf468b806d088611fc05080bd088618641568f9324c2109a050c0171db101b600b8ed91c0202847028dfb195e1e4434586fd019e0af45d98df1193601b2050c03d026a345a01ec015001a354401e903501da004a01ec03d0106005465780c309a232bc2618dfb002a00346a88dfd22521b5434187330d5e3ffc05693610f1d00f600a800d1aa249a46cb8181002640d401e83cf1f9e44a201ec00d002a35449348d970302004c81a8caf1bf6010401e87c1085e0a3c0ac407b87aa381200ac01500f6345c034c447088a11ba033c20514d100560068d51002a365c078807b1a2e380c00b8dfb00ce028c050939302f6007c6578fe30bae109435280a70a223fba033c00d1aa237ec02080151b2e03c403e807b1a2e380c00b828f00d2007c022804d084a109c6578dc50a22173402983ed1e1a36bc76c82bd04f637b40ed82750dce1a1c33b879100ce0e3c70080d71bf901a66fd800d1aa200546cb80f100f6345c7018017013e05ec7f186a50d7601a46d7819d01f610a4288814f02b501a60068d511c0600546cb80f11fc61aa40d685dd1c0203e40e1806881f7319c956401580f6345c00b8523038200540bd920702ea006c0148105013a41c4675401581f63804701807b1a2e148c6fd83e5001a354425580410382005c05f80ff1aea03bc7f186a50d5a1b8c399873127a237f47628ec1085e0eac00a81171eea063c6d785432585045e2e682bd06c60a0413b8dec81ff148c07f8d3d201e0c1c1a240fb802e01ec68b8523038202e40b7407b9c0600346a88017010601ec6d78183002603ec6cb8523038202fc6fd84ab022e35d407787d7085e3d0467a41178a4604e421485fd145503ee03d8daf001a35440c180131c0601a40e180f90d5204a207cc6cd01f101ee701800d1aa201ec65780c301f6045c6cb40fb80f632bc70180fb1bfa0f8472686890eda00346a885231d4e37ec26184ab100d03ee03d8017195e380c07d80c3001a354408bc181011501ee03d811701830ff4060411780f600346a880170026060407dcd971f521824760407b9bf637f470180fb022e35d41e9807a822f380c0068d51002e06ec03a801b029637ec840947e81f7380c0068d51079e37ec70284ab00f635d47528e9d21e21a9c470407b9bfa0e3c0068d510956016401c807b002e03bc26281bd01f6459c8f280ad26c2045c33d8fab0d621ae417d8ded0e521dbc0ed83af0d6613e207dc4ab140a1ce206bce03001a354400b844319723b1425d80d707fa37ec7028da5195e12ac0668df10732371463e856f1405035e221847a819317ec9e6407187da12ac45a401380e238040418dfb00260f3c1e883e51bfa380c2688fcf089e0832009ce011bf63fb434986a91ea24054657800d1aa200e40c68e030026128c25480c90226035c6fe83ff09a2141a06bcfed0d261cac7a8868f086e01ec02c80fb071e3a3c09d83ad0ce219340fd859d05f63d52064c00d1aa203bc0788d751b2e45ac9b785931bf9004e7f686930d52032401c80d7002604520c6cfed0d261aa406484ab1fc6004c06b40719c0203240068d51007206347018dfb07ca12ac7f680d70d26004c03840fb88b603ea0c6c18d032637f41ff81998c02429a0c9c60f1c0200346a8803908b637ec07dc43707a203ea0c6ce01195e40546fd4159801a35446cb8181195e030c019805301e201f400b8dfb202a175c7008e03125a11fc6fe9129071e1f0472686830d7619c40eb814f02b60564288836304de10a42ff82851bd9053e0da8df8827f0c040a74139a39a48da083c443020e345c34986951e861b3c09f81391b2d04fe062800d1aa2060c0d681c6827300346a881c10a4614fc26184d3275635d2075c01701d604e465740eb827e00346a8818d0d121b3c075817b0306345c29193c881d7005c23f861d0f5e03aa0c6c0cb001a35440198dfd07c6019a09fc00d1aa204fc65780330196063436686872252019a0c6c13f195e032c0068d511b2e06b47ac413f802e04e6200847a825300346a8817d01e2380c7f18dfa820f00346a8842f088646e468b40f9802e00346a886bf1f9603e46f88b1d0f2903e60d6806281ef0b3c075c0631be101a60068d5100d232bc065808b8bae37ea034c00d1aea35440788dfb1fc61a94357943519da37f426194a480c703440e3403787fe01e2018c3eb1c0900366338031006e10fc006403d9c9a030c808400d806200dc00b847f00c6345c01e8dfb00d20034633808b1b5e06340cd80eb1eda005c23f8e9d1c06319c30f8d97079e32bc2048c9b1c9a27f434184c309ba1abc11140eb8c3e374c1608c9b0251022e018801708fe018c68b803d02f601a41e7808b1c06374c65787c1051e187409f8df0811701a40188037002e018c04584e108123a743cb80eb0dee137a075c00d026d022e68b83cf07f60ff47018caf1c9a1a2436791551b2e15146784063820e00c201ec0370062005c01e844308f900f600b836900d2345c0188dfb01d6018c045806301f2365c00d802700d20f3c72686850d22030c6fd803d006200dc0068017027211fc07b842f088237c47bb808905260a3c0bf8ded043e36bc6d293f5245104e623882c10253154c424406380c600c464d861d01ef03e46cb8069079e39343428691018637ec01e8031002e11fc2178f7701120a3c0bf930303aa) (q (ReplayFast.packedGroup 6 0x546ff800d1aa237ec020839107ca10c425583ab22ba1c9c39685110e4a1db474d85cd1c0a170c27d84f9098611b201bc013002e00da01cc0c1002700246d780151bfe00346a88dfd08ba00e401e804502f6004c0298dfb206a380c87884ab22ce1cd47028e9d1e2a23847f1800f2915014e6fe8caf07c600346a88033002601140bd803d002a37fc6fe839500b200246d7808118ce0e249e780a91a2e1cf478a818f0d1a365c035935101e2033433a81131be207dc7c98dc5009a1c42009c7b5008a00246d7817b0026345c700803900aa033c0294055802a37fc01e8dfd279e1cf43468045001236bc0bd80131a2e00e40068d5126a2014e7808cae808b00246d780390376005c0ea403d898600246d7813f007337f40048daf002e35d40228039098a380c74c817b1e46345c81a8012807337f400a8dff1aea00f402986b10e861f7428886b70e421a4435e80091b5e005c0de8fab1bda00e46fc80551b2e00a60b98f75003600a47044055858e06cc1bd4039801236bc0de80171f5637b40068d5101de05ec01c8d97201237e201cc17b001236bc0068d51031e2ecc68b8df10072031c04440539aea00346a887e31bf101160068d51195e00cc01e8d75002a37fc6fe839508ba00246d78dfb2252014c2618ea70a221f743a28f510d0e1caca09806b075a168c702403d801a35446ba80151bfe37f422e80091b5e005c633842f007a38046fd84351a2e0114657912908fe014c2618ea70cba19446e2930b1c0a09442fe856f0b86289a029c0411ffe1ce439e8eb10d1a469c9b04045801a354407780151bfe11740048daf008a411467b807302f6365c70181b307a613147f180e50d4900f600a8dff086237ea018c44b01764232004cdfb007a00546ff800908b238040188e03001a35440298caf006608c434486cf0d0a1ca434186e3015a005c2558391075610bc21a84130822345c7868d9703823eac05f820b1bda03dc6f8817b215649946e24053807a00546ff800908ba37f422c8e010062380c0068d5107fa37ec2558053038613741e28e9d0052458c7028b7d001e0542029c00d1aa2380c25580151bfe35d4077914f0142345a018ce03006237ea004cdfb007a380c0188df9036200f470180151bfe02040068d51002e002465780330196014c7968fab0382365c0be808a801337e401e8e03002a37fc0068d51002e01ec004806305863cb46f88fab1d8e07046e28d9701e205f47028dfb0ade0e447f183af0e621ab2004c03d1c0600546ff800d1aa201540048d75014e38046fd84ab0862028a053c0591bfa01546ba84dd1c0600346a883fd078a37ec8b184ab0ff901ee01e8e03038a00346a880d3018a03447008d171be20114105861d0e2207047028fcd1b8a160c6fd90d70ade50cc25588d880c737e40d8803d1c0600546ff8081001a354400b87370d421a6439586fd0d92029c68b804500c605ec0be809f013a365c217828f038202fc1678df1039a0b842a1860f1c023a4c6fe82831bf5018e0d880151bfe020434c86c9014e345c39b872b00c637c4702807b1bf5029e0d8800d08e5014e0298f090461028e00a8dff072200346a8804107561c9c39687250d56105c08a851102f605f491b8d96814310d43eb407b802a37fc1c8800d1aa212ac02083af075615bc21783991b8901b60788d96807b01b401e8dfd00f637ea036c06d014203140658d17229e32ba050c0151bfe00f46fe845d072a01b46fd80a10d9600346a880590102005c051869b057a02fc0e08f591b2d028e0d681af0f390286394800d1aa2010400a8dff002e0284700847b085e01f2050c729086201f62cd83ac80db00f46fe80151bfe00346a883cf00da130c26993cf014235d2036c3cf002a37fc01e8dfd08ba0164040800d1aa2005c6fd806d080232bc70280cb1f0e1a0c3d78699057a02fc0e081c31b2e35d40be89e080db00f46fd80151bfe380421880d3079e37f4702806d1b2e070403e846b0ea61d0c079407d802e18547488df080db00546ff8e010862034c0068d5100820e5422e8059010203c40be80131a2e01f406a806d1be2371416786d10ade37e4393915f1e5219c42e68ded03ae0a84143407d82fa06b406981c90ead01b600a8dff0862005c23580d50c1e37c416782ab05e500f600a8dff010200346a8801709a237ec0208391007a38040698459086201b41e783ff195e38143c891810d061a342b786bb0e4a1d6c6e2841901fa3dac06a85cd1b2e16d46f8931101e206b47e58f37215e09cc6f6406d8cba01a6268850c807b0fec0cc8480802b00346a88015007a36bc0348d170306004c03683fb28ad01b60348d17007a36bc0068d510306004c00a810701d501a6034806d1c0200f46d78dfb002a00346a8807d098613442698dfd1aea116c1e88fff01433acc9d5407d80da380401e8daf002a00346a880a100fa37f47628fcf22aa14441ff8d971e1a32ba03ec07d195e41140bd806d1c02116c02c803d1b5e034c0068d5119ea365c0d180f10a5a10a46fc8f290bc237b203ec06d1c02116c6fd838f00b2028401e8daf01a600346a88041081e1e4465e86830e661aec747864d19ea365c03e80f1035a05f43e3815b1f9619c473e848905f2155477140a19bf60f3c1e88fcf1bf901b601e8daf002a03ac65c83fb0192425a01ec01718ce) (ReplayFast.packedGroup 6 0x16d4022405790f219b402b40bb807e220402a805310e102b608e835280a721ec2178053015a220c16c8353000635dc08e81f504da163c43f40ad906e21ec6e4886b018237244358873075202ea029c87b0186014c0fa8017015a21bc1d2803f110237ac3008879010621f4230843d22623e8a056c0ad1df621ca029c0c710f621bc1d285790f021e3406188371b9221ac4fb8052815b02b402940c7818621ec0638873075215e43c4865b0eca21e41dd8874818f3bec061c42f11060b641a98003043a00c495b40c181760e94773850310dd02ee05d805380a621f205dc2a9213a422a056c54d075209743c0878d015a21b405d934f1aee239c43f40ad86c603040188c2711020d7405640c18f1a02ee43582a9106d02b6334888281531a7c2c140a788a61df2051c993130210544b640118022245a050c04f284d026e183818a812f15449bf408b91a2503441940819c8638546c38db91cba1eb466c407d83c63b4a03dca351362265c10289cc80e714ac2f780730bfa01ec20e8ceb00fa199a03dc0730a56020403d86052239005e2528016810305b49398d2880fb18d41b8407380fa148c039807d08423b4c0f7836c80fb17bc29586670c6614ac694807b08ea3eaa03dc52b0bde1132039c5ef0a5601cc6b182ed00f60aec15a80931f5501ee03985ef0a56199c6b1807b04f20a943ba407b8c6a0daa039c5ef0a56148c333863506d901c6744837080df021414e81890d8e1bc2036c305288d01ae32e885080c7320c3d5405984f20dba02bc88100ab015c02a894500aa17bc3008fd30c423b9c23a862110de21f4435883727da40d411485af0db637dc65b887507960ed4125405580aa015e6e492791105015643585ef0c0221f416c82ed05e21b6c41b93ed10ea08a400483611dce0154815887b00b6141a02ac86b10fa193c2b5805505d208f441b84a5043a49fa02acfd310de1294263405390f219b4022c601110100fe33688788073424476385ed23061f441cd9026806f04f42e9403185da17c430285fd20e606f42ec84b0802f218c43d81fd109100562998ecf002a3f9c8148d610a761d7400b81d3017e182c29b8a97007d005e00a8fd9002e00c41c38ef90065005633085f70bde0054672863b092e127c01e8045006e4c0c01c900b20fd00e65d982cd007100de1c38045006e17dc76785ef0bd2005401e821d093e125c31d81d303a2014c805824280a72a7ca4a4045808a182c029838703a60bf2029c053008a182c00a85f70bde19846729303176600e6a168fa515aa00e48e64053808a182c2998015092217dc2f785e90cc2339401e80371d9e0874745863b0c6e45bc7cb809700a6464416e9303041600e456a4053a63e04b433e806f1f51011629980150bee17a43308ce5007a372401b8ecf043a3a2c31d863727da45bc7cb85210cfa17445d982dc806f00542908ed10a76011454f8036808b005476885f70a7617a4a2a866119ca00f4767821d1d1614cc61380bf153e37241a682d50e3a025c33e8051021620dc1b383170e0e1e6c0ab403d9b5a001201cd1510a4a113a00ac0151da2024401c80e90a46113a01cd2bd002b198429d85e90bde02fc3058039007a0b548998c2706be005c00a85331ef63c8c0d38ee70a46321c2274041879a51c43bc403d800a005c29d85ef0bd202fc30580391d9e2a5c29b82d522660b7475084e50a1204dc20540398a7602fc3058039006f00dc2f79172807314ec05f860b0bde3b3c3bb8dc9184e0d7c01c8a250cda286201cc34d106e17dc2f78367200217a42f78205062a1c1c3c3879b0072442c5149205145d00e64ed92cb13b100de2f485ef0bee19847678005152e26bc5188a27137a33941dc89dc80630ae48d585f724420b2c3fa40179d9e087404d85f707be124c29d848b18d6326415b40139656196c14693e9261a004a00ac75905b9004e8f5800d0026525416e4013a3d644ca006c00d0b0619948fb943d1fbe4e4c32d828d0afe157431c8015069a47ac00980311d423dec00d8263006e0e0400b836b007214dc2b84039990600e200bc017051500e60e2863906d607649ea8a3b14e624fc5298987030a29f201bc38700670b3c17940318aba156c14680b701c6038406f8287084e00149c9812d0256320c21981d914cd0056006943d23d615fc2c18fdf0aba005433283851d42011c00d93930c72005c29b853d0ae2512200bcb370032512200ac0e101be0e2a009d30b001b00340248c9d1d41003682e823300923a8405b8da50c1900266fd80131c0600c41e7800d1aa200dc6578033001236bc00a8dff18ce0e4425582971c02381402b8dc5002e1a1472681311a2e01348588f92802f00346a880131c0612ac01b8caf002a37fc1c8803100660f3c70280571b8a00246d780170e523c541d5842f086a345c932817b031e01b47f14013806200dc6578013001236bc00a8dff07f638046fd87910d061c9449d85111d8500c60188dfb006e32bc009800d1aa2134426b8e03097a01c2018c0311bf600dc3d88cae806300e47008013078a007c0068d51006e32bc01980091b5e005c633803d1c9a345c0188f93026100f600a8dff007a37ec1c8800d1aa200dc65780330d0a1ca403e403d8072380400b8d14807300546ff8dfb072200dc65780cf07d210c42cd9180806f00dc70180391c02))))) (q (q (q (ReplayFast.packedGroup 6 0xd4c0a885c3007a4b9416c815702860be489382010de9055e8a68d7703820c7a0a8c10309c241320a7cf61114d052e16e806a8283432c0c39310827f18341c380b715560752038c16900e1034602a850c819704fc0358dad019622ac453866d0c0222ba065c0cb1152168c022820121421e2c38582191b922212065c6e91162034445790e10bfa37244558dad00d622b444280450aa2050432d80cb193a228c44f8e63266222920a0cdc9110a22ac01080fb0b5e514c42b413f8dd222c2098c54d043208042d1911480432eac01085fd118100865d580b3212a008442c80fb806a372407d80f88043425487088bf0aa219741a685ed00d617341478035008a4dfc44e823500424b3a039c66d11ad01ae168928505a201ac0a080731b9a38a4098884280e70b441338073107e04c4421865b107a1c5c420813f027621241d28fa30f121d9429b85be8263130c0a5826705a201cc41f813b109217f4098884d1082154c3c2414b84ce0b440358073107e050409d88490296210c2fe884d026221046e69259174e1d8c42287870a5a342ca3780168263210c09d88491df604c4423414b85a2099c09d88490cb620f42d0813e80d704ec42480730282011403588410aa612cc3b3870b0296214416c92191ec219a40fa8017107607e4427414ba4da01cc09d884900d6154c42084b30ece1c2c0a080451af6053a035c06b1086211c3358e2910a101ae035834d00e60504022814b10a2192435380030cb207d48c2414b80e620fc423813b109219b44278efb026320f4098813f8c02212a035c13f0ca601aa09fc13f10a20b646b28669077a213a09fc2d9027e21440398141029604ac0a88ee70c7e12dc423866d2556213a0a8c141025604ec3dd881d107e01144248835002e51340428d0f00aa20f41d282ae82970504022813b0296005c18e87070f3620d409d8849108e19b4427906f02a220ea0a5c13f10a201cc0a08045027621240a588410aa643fc17b814e829714c4a378266827f04ec03981410cd2213c001821d23e242ec67387ba80e705040a5917510a201cc41a8dc90b0240cc41c8845108237346138141008a0d34942910080e7211c8ba885102ae20ec31f828f029604fc30280730bfa04b477041578282011409d8849040a45d442882f9108e19b4427926f0f42054688585fd1099053e6e48838829714cc423866b0cda2144994884e828336b40a088508277211c33682d1109e17f4426814f108e052c09d88430cb620f442086db05e2424423a883f087214dc422414f85a2211c0a584ff108619b409d414b9dce0b4209fc66d109d04ee42790e1109604ec2c28c9d1cc604ec06585ed0bfa48f42f68dc927da04ec64e80cb09861bb4302862f24a230240de90730c0504ee261850721c2212c6e480350cba17b4814813f0276011209fd43d221e03ec8318eac827717f42f68dc90c7e04ec4e189cf0aa20b24a2189c882770bdc2fe85ed107a18fc42685510992510c4224139a2e6372451940818102109a09ac34f067504c62d083f8825b0c3c7ba41298c76043208bc499044d045619e815e822716f498641078a7205a402c858c820b0d7432f40ff85da03ec07c866f1db60afc84781010bea36941b08fe701fb006c176907302d6408456d40fb857e040417685f50c8211d499d85b106c23f9c6d29183089218dc15b82d302d649c207cc2bf1e9241ca07bc42311ad03ce6488c9504b2093464691f9191d032e32d80cb287903c632082df06c103b695e8387037a2a7a075c3772051039624784ec81af08142a782710f4a3d7206ac34f0e31034e3038307044a4a9429b830c81a319b4453406180c237245ab40cf874a16ec10091a104310336018821c81974ac423880388187330c0594057800a159202ac4fd0a06015c47780c100aa030c48b85890c0240cc48980c78aa20322061c5fd0181015606080570a0601542fe891680ab140c02b80c700aa09f448680c309fa23bc2a780cb0b9a140c02b80c700aa09f44868869018603045b887f90a2a020c20780810cae41d2065c5cd008a20cc04580c9210a042c95480bb04761c240a9837c8193234416488fa80ab140c02b80c3018e03042f69183261643849be93790da618e42ae926b1da6109c1b5821100a9030e0608ce700ae140c06091b1121a031c27e88ef10d214c43218339213222c448b80c911f647f40b180c2819314c43218ffb102e2342063c5030009030e02288b105f212442b588690cae09f40cb92a10a4e1e845db40c180ae140c9d440bb85b20c7202bc66b00ad0206039842c80af19a448185fd09fa2394324866912060b6427085c3120219643df877300ae23f498590e10072327423888cb1cc64424478405785b213f4472864909c2170c32c87bf0f0624041a9911103ea4f64a27804480ab245c04580110cae347a022c057007f00fc022887a807f21e4906803f1102438443e85fd00aa3bec43780810b5e20da040c03f110217f402a8e290bda4de443f90e110fa1544438887910ea0b2443b823b26de14ec77d886f076a11841e58ee70c0a39c430e93cb18c60204872931680ab21cc43f887900aa21c4022887b21c221f42a880bb10ee10e4164886f0cb621d205dcee71cc6327429b850680a70c0428b9316808b15ac41b804510fa168c05d4045906e15ac02b887100a6) (ReplayFast.packedGroup 6 0x190c202807e803700dc04c802d00a2123c32181e70096015c00d8213009e4a6c024929921023baca1d8665013605dc04684790042394426a834a811b0bb44e0907327ea45b202bc035091e190c04c89e7006d012e2478051013200dc0168643228a012c29780a320ba048c30084788097190c01b848f03ce026494c8035044100de01b8e2300a2012c04c802d228a4f6401b9003091e190c36e853101ca436c6bb80570a72261c8a88cc480af01440258099005a451401b93d90dba03940f6834b0c86014401b802d091e012c04c914527b21b7407290db1c4e35dc2988d3d2152137480184fd08fe100a025c03709fa123c7d993d9200601443218cfb1c460394677923709724534332808c806f0264082802d00a2123c321804b012a50ec7f984bf210a199467d84f305c60b6401b85950136329c23c870f04b6015c73a82dd04ad0256819802d00960264028848f0c86030c2f8943b210a02cc8a28ed7012a029c00f85cf26e226e40b9914d24e1030e04c84790166029e0258099005a01442478643228a50ec25f80a70cca408c04a40a7805a4514025809900a2123c321943b097e394433280e7003e0252025c0a7009617c42fb809908f2450409140a7891e012c33284d10971028e8118efd0b2e15a2025c04b013200b4028848f0c86451405180c31dfa15a42cb80a6818700b4025834a814f1f6c26f40a3805a012c32187db022d012e8148051091e190c0259033011b02340e7404ba052051c0a280a32032049c02582bb1f4e0e12051c34101364534a30904c81333f7c01691450ab6123c97c91c10132421436f82c51eea126a04cc099001a00b48a28f391dba12dc65f4099805a45142ae855b0b5a0c4a04ac56900fe023600e84ac805b00b431c93fe805b00b4184830700a2025404684fd022502560168309060e014427f8112811b00b418582ff05b2123c32180992876114400180a3005a0264247943b05fe0c2c32184510a624c7c0bd808d012a0cfc83984790e1e096c7288dbd1bce33741ba8d8a814700b404c848f09a24592016c30b06120c1c17f8051005a029a04cc30905fe0144247809903ea088494c86650146030c184830705fe1b6c12a82ef1381030e00782ff05ea0b6495b89ef224e27c2051c09905fe0c24110804d027a1eec04682d9065e0a3c01080c3067e41cc387847904b6169204cc3070616014417f821102ee0234184848f05c6026425f81272552073c025842b0be21c3c23c825b1b7a39d46d38d2f02fe028a04cc2d9060e0144010808d061219949cc914f01320a8406d80c3067a059c38780568187412423c8cc0813302341c3402d81323fcc0168127072e40fa053c08d06160c2418382ff0c72014404c8ff3005a049c9c388a1083a043204acce705b211e4061408d814e037404680951d31037618380a7091e190c06e804f02424fd45d9833681bb029c31c9227091e12fc5d9866501b9026624785f701323bac02793988227123c25c86650a62420419181ce814f309c17f8105014e0c24185802d20660b6419e83811d46101400180dd0be20b749f440dd86120c1c17f8051091e190c81489c127ea49c2053c5f506160c249bc802c80a30374053830b0bd600f40289029024d037602885eb0c86013c02580dd200614bc32a845681bb0144027804b1bd6014402785eb00960aec24780dd09fa435c5b540dd80a2011c01084790bd6190c33384b70791014602880dd003e388c30383c680a3029c06e8639244e123c77580510092388c0598e510bfa11e2028c5eb014e18e406e801f091e3bac089812904f6014404682a11db20e1a094c4250bc5014606e85eb0576388ca3d8050822717aca22410d86160c1c09940e7a29e09ac03a40dd814e0c2418585eb01ba00b499c848f210a1714a1d830713720c2c184802d0c72134491d938681bb029c31c803d0bd615f41848220814f451401e80a705d60612053c5590ace17ac2ef89c080af000c176947b04b611e46f38cdd1c36091403540138a7a297c30290e100ae004c8484057847243649b64013801a015c6bb800d00261b6c07380dd01d2038c2f6803d0c821b9429b834b09b2134c0a28d3d2306160c2cf855b19e620f40d09081014d015e36d80dd01d243842f6860521d236949148215211e085c12a8307229a1d1c1a59461040d004e870800d078e156c8c1400d80262cac02b85590ab6155c31c8bb10df6134c006840880af460c086801d042e013c7118537007a196c320805709c2132c31e82f5060e01140fa82d9062a1c2c3e28113001e42da089c1f50315015e32d81f50c820b640899317025218f417a83070312015c0c5c3150e023ba448c88690cda0e4c9248c2b14421cbc80d907b081e179c6c1418985ea00f416c800f076642dc3df8703030f0c54022410d807a043401583bf270e14f478185f521be460c01e87d50436190463585f5056e0e1c06c835a821b19049608b2d005a18f40f0810c82270f0c08941858c124bfa0c1c1d1070d060612393f682fb06f4a24416b82d622420bad3fd23e60ad20b7c63f0ef105ae47f8903026a21820b1cf95114d057e100882c82b708041d483190e0e1c243c3862882b30acc2fc41518796277a0a1c10f1051040e2a483c48157050c08184e1116e0f041468669158a460c05590e10ab61cfc01c41438656)) (q (ReplayFast.packedGroup 6 0x1b6c02d8efb0009016e01e805b014b14d488b409b993a1b6c317408b8c8200f45cb8aa305b243845c8883d0bfa03ec5c98a57012e2c84837812d259d021e5c68087011600f41de8601193a02948d8828d0bfa07d4047906f014e1b6c05582d90135029e2f68641007a004c250931720c632b480540a5810e022c2f68c9d023217f404782e300fa00f40fa8601077a1b6c055856d20c632b416c900b06d6026e10480998cd61efc381805e811f17b464e8cbf057e423c07e8eda8117022c1a986050c02023c1768031013617c45fa408f8cd601fa045c2d90ca60d4c0078b2920f203ac29e808b0a123ee40018c73200d022e01e80cc810f19ac614407f984601fc53c4085a3e205ca041c22d05c50206047943e80e3065416f40638cda23c2029c35d00a50026031807901be36dc0708e39016e453c6958c6f00ee04f48a091cf003a007c6ed8d6509860f1c04385850d2606a47a18009275608dc6c0834309b6165a031c07901c63954010405f808a498c0c340558a76297a028c6690b7100b69e1831c802302f40b08387034606949eb90d106dd0016482945b00a2001400880d12099004629b800586fe245c031890d0a9e017c00880c911de0dfc48b8063121a153c02f88d100a2001401686db04fa020421d8071074a01544624081816a21a4031890d06fe245c02f8051000a0114041808b067214c40e980cb032e0692038c00500c60dfc028802d10d2123c48b890d008a302c32b92cf210207a425c406380be0dfc48b80512362018c2c490e1005a244c06388ee80c70dfc48b800500c6195c96780f10382158a031c005008a014402f886900e20dfc031808b00d60b640fe8d1d01ea03c4108801080e317b48f190570c41018e2f682d32451017e482945b0b8e0146002804500be320c038886900a21d9c38580e701750146482866d1232018c002805f0256320c028840f11c2427c47786db08ea14dc47d8eed0a8a15040a68d3a80e32414002805f19062384022808103ea02ec3848765213e23bc0318051081e19b448c86db012611d4227406380e2018c4348081800a2414336891903f20404018836080e30dfc0288011000a011402f8c8311c224140fa80bb0e121d9484f853711dd018e468800500be04ac641883300a20dfc14780850aea018c05b80db23c649ac052801d050e355c2188d4b1abe0a446ac405f80a223841bf8917000a011402f88690032032c17c9347123201c446880110a5a445c486827d0752046c05387f302a6340a038d3471232017c1bf89170032195c00285331d163fec88b827d0c89017e028837f00be1b5c8bd801080bf2414a2d890d00a2103c470837f000a01142f882ed01021e243c5874f0e16017c136912b27e20adc468801103ea020c1d48d6100e210f4065845f0f523ed47ae405f921a02043c487650f021c4c028840f11c224141bf8005008a40fc4688011077614b4477810721d6017c065408180a2103c470837f122e19fc81f88d080a32414040866d1232464c482866d12320394136808111c20dfc48b8005008a20cc6418105121a438416c89130aa217543d0870527d6014404c889a820b2414336891901ca09b404088e106fe245c002804520d21e84382877f0ec202ec33f909f03ea234417388ee81cb020448280e503ea389ca2d40e5810223844828005008a03940828c8301761c243b2909f11de17d448280050cda246417680130db60adc1b08f34820b2414336919312310396040890d120a0dfc48b8005008a19b448c85f11c4e0bb416c89c11732079417c836b019502061bf8917010209b432b8d77068d02064348005008a039c002804510d20dfc48b808101960be4072890d020a41a2072c10d010303941bf8917000a01144828019190604ac6a480bb0e0e1e6c834866d121a020448c40e586fe245c0028045120a07d40728019190602ec383879b20d21754336890d0a96460c48c40e583ea0394086c005008a032c17c837f122e21a4482866d1232438448985510baa04163d087a70e0a1bcc18a876b270503d61bf8917120a0a6c37587990baa19b42a8891921c2244a073c1fd10a10396002821c811f0ca413f808f06de070405c40dd8b464972061c537026d029e4348657264a342a051cd77229a0d649ed8141099a0e1a040c39f01010266320914d023a06442f682ed20e606e47cd8620812b00f4022408d8cd601fe1a9856b051e01fc01e82d9008a003c102871f0f7e015c04685fd015614f4594882a811b19a401e8653043a04bc5628fbd28d6000a03fc66b0ad60a3c01e933d008a19a416c807f011a02b430388a724223102046c66902f60d4c03f81390cd600f4022856b051e4cf416c800f0e3e1efc02b8c450156153c1b984c30836229c07a82de80ff0d4c335803d008a15ac147933d05b2003c38f87bf00ae087417185fd015614f42f786051375015e00782d90cb2189c311911480a301147b080ca8097053c02240499c5200b6016801b0d8a309a01bcf81057500b6711802d18f201243dd80371c4600b41928382809313f477380370036146c4a2402d805a00de8018e2309fa0bb41758f7b199100b68fb86652006388c15d848d070d006e01b8051005a026400d8e2318f2013c8a28049007a1b72024c4fd091e3ecc0a2803d024d006e00d8035006e02640168051091e) (q (ReplayFast.packedGroup 6 0x15c05980910c0e1804305806080af1804069911900ae06fa030c0b310124ebc00782d90ca63dd424a808b0a1e028c3218241047e0182045c00f0115028e265850c8123181c300800f0c16005491b8eb70386453424a853f09a62024045d2ed00c319ac030403f807a0c842164015807a00fc29d8091002a162402a8605147a022c1714015802a0b8c0fa8091077a14dc063803d0bfa1804055866b008a229c2b982d91ded005604880150bfa00f429b80ab0ca602bc0958509016e3172048c353002a031c01e82d90a6e006c3df87030122028c8424091807a031400d4015807a0b64048853b0a6e031c01f801518d60e1c0e980bf153e1814234800308fe3ec420283cd0245005601e82d9007e00541f940a38216028a048c53b0172024401f803d03a60b641c382eb07e50246296853b084217a430480bf257a02440b240e7814e14dc2c4813e818f338c29b8653007a309c1b0800f023a0c1c85a830d01561654321850918e5030e0619404818b1efc0629404813300f40558098818b1d7c061c6531e3649248b892b6814b51943358669256e50141a880f7118501362e1803d0c4a03d201fc641007a0a340628ecf22f635842f38019009a039c01f404d9836029432980c30a6e142401e865305b20132062c0a5007a02dc052865301860a340fa803d0cd6011446b8355063a44ec38587c51836196205bc66b0153011490f88d6814b0a34248929b0a5232fc32080f88133077c01e8099216d028e335804a81370224017409789ea13bc5f4408981fa00f407f407d81e2155c183864101d6028c7b2404d86c23962017c10121c2004c2f6803d0c82160c781802f00fa026c604804d079e0f1c72884750a6e416a026c5ed007a160c2be8c09016e01f401790631d0601343208637009e040405490e126fa036c52f8c9d0c42022c41e8f4905b2119c4b1896512aa250c04b893480fb00bc2f68583007a15f48318e83009a190431b804f26fa14f46048d6103a64312017c5ed0b0600f42be90631d060134781937d005e19cc23a8c0906f219ca017d0e1007a17b42c18f03079a040400980c7005d00e67538ba8805f041c2f68583007a15f48318e83009a190431b804f26fa00bc01c807d26f6431203ec10700260292017c1070c0a00f42f6936926fa160c03e836b011e15f49b990631d06013401786410c6e013c2a58f0303ea040405490e101fa409c23b8b2303ba06ac0de81c30342410c062808912ae25344b489371afa25ea062c467027502262db877d18ee08bc06281c71eb61b3436580f31e861a4407787b901123c649988105131d041e870803d0bda160c781857d079a418c741804d0c8218dc027854b03ea040405480fd0026041c6b080c7021a11dc731410d9d523d24092883d08ce25244b181051285041e02a9090820b0b64114864d05ee49ec38387010f261c349dd41018bda00f432085830afa18dca1840fd8bda02a49b489b301fa17b430280bf05e218840458f49070d03f605485ed26d22972054c5ed21ca438498b4039976618843029200802717b432094430bda00f43208039091e004c2c181e72701013e02780f88027181401e937d26ea00e436d80b50152327417892310072420427f80130db6327417886c5071502a688e8eca807300e430e8022807343840548039261502a68708455079602a407dce51004102a62f680a881f300f495740f5808a3bdc37440f1841e080a072c0e501ce0a32075c0e500361efc38182d901d60a340fa8f5d0dd103aea258307023a038a073c2d900361efc38181f51eba032a072cb950089038e952830c8147085c1464057a29a028c042401b8cd619a400782d900ae42dc56285911f7a006c4618a85001a023461d407f85b20fca02bc66b001e0b642fe860100ae02ac2b9865880af14f4594801301c600c430080e30dd219ac01e804505f214dc03f800f0ca60b641f9920b062a1c243b280e50a5e400c0b88ef700ae191c61b40e5807a011432988d7090e487c7ca9489095d038e183836d2232038c3009079058a158485a40e3860e4b5c08e8669001e194c16c90b70c1a04bc562801b01a5037663182be81b74b3c29b8019266a14f40b9928900510356286801b0a1d03461d4820105b2056c315862d0aee48fc19a40cda3da05d2064c1fd1ddd02f60878f8d0635021e05e805b079e018c01e856b1dce08740ff80cd0192021c0de90a7070e0f3c30e8de11bce51ec1ee8ca8819b18040314087817a021c29f40bd80c602f4176860521e6022a064c5bb0b422852063c3cf0bb502f602d83cf01f2018a045c5ef2269021e02d803d1c5223541d381ff0ad608746ef85bb1089018e03188f880b7018c47c85fd00c6021c02d80b30116001205dd3410775026e05a86da811f018c043805b0166022c61786011226026c3108477181200f455a8a1705b2080406e87810f161e3438582a91eba023c58140a7837a0e1a04dc2d714be244c01e8ab5142e0b6410085a301ba1e2c370870b04d23d7434e808fa2322d32045c03d0cba196c77d834d1b92180447b8045011e026c5f28be715d2022c4ff409b890a23d4479888f192e2112047caf1180a282c603808b85ee08047ce405b8116016c2fe808e80b7327402d8c09030600f416b809b0bfa00146e48ee7019604ec193888f008a035442f405b993a) (ReplayFast.packedGroup 6 0x360058aab037a00f43a5400b800e18fc77381bd001637246138381001a1404281853f1556338c0be93f522b2004c09f803d025601ac3be8ff70cda0a62009c63f037a14fc6718dc9184e2aac9fa915902fa0e0401e809b01ba0052006c00b1dce37246138381037a18fc003803d1e92458400684ff0a7e2aac671852927ea040c8ac801301361804004806a8027003477384ff002604fa006cee724ea036c26882bf0b0e207a005c00b037a18fc003803d001a026c00d865b1b9219741a6860d0a7e01049ca93f522f614b409d840701363db479181a702a600a402280cb122a032443340298cda05ac022401ba2c23b9c0058f49214e03ea006c00b1dce00348538f490166458472840098cba3724004838127da458416e400d9dce002c0de863f007a140402993ed0a7e0104035800d1f62101c9ca8605155900365d981bd0c7e001c16e80df1e4651247d58c0902b23582005c60b0016372411b8aad005618fc8ac915b1dce132c00381bd0c0239fc54f853f01be08ec203927480173b9c005835d069248747c1400b9dce182c0de8007007a180416c9395153e2ecc07680df0dda002c77d800d21be17d4144806b02561b043be8ff71ed2216c41082db1a0209c4065400d807a04ac03582dd0efa07d47fb8f690fc216d4888878b0e160032005c0df0c7e002c009c7690245002e01e800a800f181c003400b89a208aa003c0070bfa4e546d28013001600247d8840c802700f46d2800b080a3ec409184d10799002e304803d002606f456e8da50bfa2a5c1c08003016209f405c8d111bce037c0e9804303d60b74874800a8027369401e81bd002637249f68bb30172020406f8015843a052a009cdc90c1206f46d293ed176602e463180df029618240de8add007a08748f880090bd600dc188865b02de048a007c00300090036336805e80070d4c0068003011200a418392d700fa0b92006c003007a004c767801b0062003c07e800d05b200542e192f7008d003e001802f007a000c0098ecf003600540078038802b0424050828c801f000c0098031001e005476783cf2006016c16c803d0ca619aca02924902c64ada023c653060500e601e85c3014900c6001828d03ea003c00d85c3000600c401780988063003c014c0e50005006e00980030ab2511a009c003005e0054009800f00060a34710803d1e062d9c2e181f5006202641308029079e016c01c801b090e129a01cc60b23f208ca009c015001e000c1468e21007a3c0c5b381f50c82004c018803903be013201cc4e10156123c02784bc80630054001828d001e388401e8f0316ce07d416c804d015600340f8402982f2013200dc28d03ea194c95b907b28ca0a8c028400f984e000c32080710491000e0018352800f2ecc1c140038036001c00781d103a63eac6bb803105b200545d98a9f2256000c23f80091e7e10347618122801f006c007800705b2005401e838700fe163429e81c11142000c8f890bb073200e200dc01b0f7e1c0c00382d9007a00a2007c01b0f7e1c0c16c8007007a003c014c19500d1003e298864305b200540248c110a7e3a9c00181c105620692003c007008e01d430485fd001e14f40308185164e024c85685e1089d003e02383530bfa01d40148061002a14fc0e18ea7085e3dd4007832f0ca600f481983870256142409b808b1b1a35cc6df82a120a634c203ac3530036011c3df85fd0c0e003c17181f50f0627c48508050808f011c03a8077a266396c3064075805200f416c8353003600c43df870300d319ac99e80451eba229a023c601008e0186335866913e202345424047808e14f405586010b8600f416c90b70f7e1d7c03082e32066030a030c0470c02182c0148f2b06a614f40558029002a3dd40038653011603042844047802a001c0238a9f18d60e1c29f807501be0f0c0914047807a0b641f986010b86001c54f8047200619a40308069187613c45fc4061811a219a023c01508a900a60238015015a4b3c030802902e6009c7694061808e02b49684047808e14f46358387002a4cd497f80d9010600f4613865300af02149b24047802a055c1a9402385da008a003c01500ae011c0308007287e4cd4306406993164adc1538bf8800f015c0308077000e0b8c7be8009807a4bc42028068800f01dc0309233008e01dc0598653000e458406a83c8800f011c02b803d000e425c1e38fbb0cc61f4a003c0570ca6018400380b305b21b14004407780ee011c635838680ef01dc02380570166194c05a853d07960244819850513bd0246171869f024501fe167838680ef01847ed807480c3011c15f82ed0c0a0184018835280c32ebc1c380a71c75011e1a98061008e01d61fb8386808f194c01e807f008e007c059803d0a2a01dc08f4047807a02cc02b807f0ca60f1c03a8077008e46bc4ef407580ae01a61e3812280130024661406185b200f41f982cf1d2e015c05980150ca6018400e802700560f1c034860d260614fca568f4b083d01a62fe82f1085a027422740619d2e015c059865300d2018403a82f10db614340a84075803e0f1c74b812301c200ca034c11d060e0552030c2cf1d2e015c059865300c218341ce83c7260652b409140619d2e0bc436d80750a1a0f2202bc3530166005432986010c0e024402b8f7500c239fc1a5824f101201a40454061802a)))) (q (q (ReplayFast.packedGroup 6 0x2a41ae8ee7069a025427089cb2202009e0068030800701ac0078c270cda0d74448800f0032309c336803d00a602a40958ee706ba0d3404a84e105ee44046bd90ff0e121d946d284af09061214020802721be182c98686650bea47e40fa8f03008e000c3be806702a60b5c4bc8a7500de2ef2013c00f11d2009c5e34041801e309c1ae85850b52010440d4053801e19b4613835d012a05ec029828f0086002c02a806b1122517c46582990b5204c4114814911fa36cc65f81cb00b61b2c38a8691120241448f58d1b07320e1a02ac00f0c1e19b40298043012a3b9c27080550077016402b82f7007623f202cc00f184e0d741a680951dce138450c89f513960ea49434057801e309c1ae8095160a034456f4055801e3b9c613834d012a138465f85f500b6437c7978051114d014e007866d184e0d7404a886100d6224409a945e8023016c030801100b242a405f404f801e213c16c8095278a00b41008dc91621011600780951dce138401e801912b6262c4b9897d05f2196c00d8ff721fd00fe57180d1162100ae5978b4501a22752013c65b00bd0076007835d02f60064095803527fa266400e80270056382401f804504be359c6ad80cb06ca502c69c404582f600640958d451a82032c1b2940b1a6500fe0bd80190256322464280cb06ca502c63f40358e92060402a4023801e00641af80a9000a139a010c07501063fdc04d87e0803f003c00c835f069a372400f80450032209c007834d1af61c243b2835f003204ac7738dc909c212bc2418485124e1df401b860b0081007e4a58941128e253c9e3894c8033003c7738503010a00648a08079004602d48e34019801e015c297800b001e3b9c02b852f0a06013c0078ee70a063724010800f1dce12dc29780530cca02142818019006a0f14015801f26f208848e381c1016a001404f84e9007e16cc022815f00d5015e0078dc900323b9c2818035010a015c081802080af003c773850300ae05747a44057801e3b9c28180570b8e3f6c1c34057801e3b9c281804f800a11e201fcde7194a01f46ee4019801e3b9c2818035010a14c46e4931f0032004401f901726524dc201fc04f0043008401f80571cd500fe01f807d00fe3352010c021010e02040478ccc80430224669802119b1015e738808d19b900e601c8998807f333c035825304be09947058ddd1e0a38f200cc06d0032082c1c34019801e015c8148ee70a0614c498f8dc9006a021401f8123009e07cc303801880af003c8148ee70a6217d42f383050afe00645cf8057096a456c0d1406d801e3b9c2818531263e02140e98005154a002c1e5848100da048a044c0890116399a04bc71b0075024e6518770809712bc87e804a8123152c9ff4003884e000a042ce29001d00a60148085109d00861e88020811f0f6c010408d87ae0082045c3dd004102261f48020810f0fd401040858b5e0082041c5bb004102061f3802080ff0f54010407d87de008203ac5c10041000e293800280e314ec001406182d2000a02dc52d0005014e294800280930014306401183a2004201dc2d9227100be2f5827f234a0ccc030832d1371005681a8ee680130e9401040078e164e8a002c007005e0012003c95f0dde17bc33280070091001600786011dce001477d8021001201aa002c03b001e3b9c002847108ea1d42002c00f1dce00ec2fe8015000a014c2f7805b0c02188415f82f10db6141c227809d003e409a034c21d0e92005c02acc8104a634fa029cf23206a113a01dc03b00d2003a01dc00f00763b9c17887508077003c005801500aa0704034861b0c3a00c429a803b001e196c300803d080e014c8134055801e005432d853e802b003c00a805500d3002c1c340158a560052033c5370005018e230802080c331ac0b6836e804742140014009879e13fc01e93ed0796026c004861d190e08742c480228013026c004947b0245002604d8009070d017e1d1802080b714cc00a403f80420f2c7284005800a00fa02bc00501f1014e00287d280a3001428c404f800a08aa026c0050d4501260028aae808f0014a184043800a4b62020c00527a500e60028efc806f00148ac4031800a199a00ac0051ff5004e03386b4801b14ac001c00d000601aa006c00f005e2bf4043866d0029000e0098003001a008401a8045019e23ca001c06300062322017cdc9001d00a62d3802080070014803800280370e9c010401595fe026c5804003801e372400180150af619a4001c01500060d4c61a4003805e006c00a8031000626045818c2f17d20bdc615805b012e0e9c0144031800600bc00d8015160630bc01885f1185e285c01b8c3316ea2f0c067805a806f1734a2c85bb011d00c600a8a7d1606081416c8a1724f61c1c3c3805b0b76033c8898bc30bca30ca017c0150006026c61a402985b2452200dc03d1002005604388f30027026c031400d879e016a002c0030c7e0012003c007001a004c5558007001a004c32181bd001600f47d38563002a180429f80e700e20d8200ac1bd0ac64fd4003800d0026002c7538ce30c8600f43068361060e165418640138092036a006c00b037a001c00680db0a6e309c0098535197e397c01e805703f1004e00680071766036c005803d0a262512006c00b0a1206f4003800d0d860c1c8a6830d01c614fc555851d022a16640be8cbf08c5) (ReplayFast.packedGroup 5 0x2f44ad40158032309c01e8009025601ac011877c801b0034008c005004d00360078017007a0064004812b00d6000c04a800d01360afc00a82ed001600443be87e10222008400d8e0f1c820194669400d801e005c00480031dce309c1a6809509c200f400c8ff7006232fc014943d21ea0032014c00f184e00c477380170bea488c012803d003200240018ff7025601ac1ae834d012a138486f80cd006a07d433c805f15c62f54014881a8063003c0128003184e0d3404a8ee709c200c401d82f72292017c00d8bce8077003c01e80190012000c6138ff700d60d7401f80948063003c04a803d003200240018c271fee005c773835d069a1384469800d22022262012c009000620c200bc0090006005c04d8025004e20c4007806b0006309c1ae834d012a3b9c27091490cf20bdc0fe8a44804f006400188de804b000c00b809b0032237c0078ee709c200f400c80090006309c00b809b1fee02541a68025063a1c243b28eed00be000c04d88cf0be6009a012c017013601ac0018095003207d40fe943d14e2017c5324017807a005c0078025007a087400c8009025601ac77380310042020403e8c81206a352a018c03d043a0064004812b00063534017c0051fed009601e821d002600f400c8009025601ac6a380211bbd004e0078009184e0d741a680951dce138401e807b00264a3c48e4009801e00240218c27265e000c5b980251d9e0d3404a890b0196245406b8866801300140044011801e309c1ae8c748017003c1768c27057e0054035835d0c2e389a004c00f006201ac0018c2706ba0d3404a803d0032237c44c89030016242c10080090cb623b424280bb0776325c48a87671222157c3858bdd1eba219c065802f00ba004420291d08017003c0018c2700d60d3404a803b0e020104433850b03fa032c00580931b4a2452020c00f184e0d7400188990032237c04a8cbf0bea016c86f848712220244941403b801e0254613835d0006226417b801911be00c40358bdd10ce32fc2fa805b21be121c488864f1b4a4ffc48a854b0e99002603584790012020c0318e6a8063000c00288ce8007006400180728027025401e80190025000e00780190cda00f402980a9012a3b9c27080030076010400185f70061010600180190cda00f402980a90256183c04a821d2416353430886131a96350c07480328063003c00c8c270cda00f402980a906ba0d3404a8ee709c20104018800d22023bb458287630f0e025a001c00f0032309c336803d00a602a4307835d1dce0d3404a84e1000617cc0208031001a3cbc8808eed114e1d9c38590df063a01440fe8a408083003c00c8c27007a)) (q (ReplayFast.packedGroup 4 0xcc7ef804e8003003c613800900060d741a68095007a00640088001000a3fdc00e909f0ece1c2c00693eb1131003600280248003003c7738007206a0034791803d0032002409580950152006c000809b1fa60afc905821d1a9610dc4654007802a005c008800f003e309c0048021090600641a68ee709c200f400380a90095007e0078c27004218ec1ae93fd06d5001e00c8009000600f40178007184e0d3404a93c70195001e0078c27001a008431d848306ba4ff432d8003069a025477384e1003e12bc3b3870b1ec20dac5a3809b000d007e007800d0cb600240a18094800f003c006865b0012309c773834d012a138400f801d095e3f4c3b38007005500860078009184e0d7401c93f5006d0076007800d0cb6000c4764017801e309c1ae93fd001200640358003069a00f41c08f05009a47cc31d930d06d600440028ff7003600740278044802b0064613803d001204ac0358015002e009c04d82ed004601a200bc009003200f4095806b000600147fb80350042003c6138da52622006c0048f5303ea00f400c80031fee003432d812b069a0254167801700923c0c98192b10ed2109c3db802d08662efa010c1f5007a087414f80168037000c4814017801e00f400c80090006309c7fb835d1dce02542708c6b038201c41b78f3106ae) (q (ReplayFast.packedGroup 2 0xbdc00080090006309c1a68ee709c2009c8a48830800f003c004806b0006309c1ae8095000e07d410081fd00162c4452291eb052a01da005c1f50002026c0058012800f003c613835d001200f400c882100020d3404a8ee709c248640084001800a00f400c800900063fdc00d8027000e007400080e11d8e) (ReplayFast.packedGroup 0 0x140078095000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32869 : (runProg 6 (evenMask 217) (s32869,get4 s32869 0) p32869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h64 h69 h76 h84 h94 h95 h96 h98 h112 h116 h123 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u119 := (R (R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127) u128 128)
  have u111 := (R (R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127) u128 128)
  have u103 := (R u119 (R u111 (R u71 Z2023 71) 111) 119)
  have u47 := (R u111 Z2401 111)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s32869 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4526 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z879,(R (R Z5150 u84 84) u112 112),Z879,Z879⟩,⟨Z1862,Z5784,Z1862,Z1862⟩,⟨(R u127 (R u119 Z2856 119) 127),Z7592,(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4796 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1064,(R Z5293 u112 112),Z1064,Z1064⟩,⟨(R (R Z2081 u103 103) u112 112),Z6734,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,Z3341⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4885 u12 12) u76 76) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),Z5485,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2276,Z6919,Z2276,Z2276⟩,Z3563⟩,⟨⟨Z657,Z5034,Z657,Z657⟩,⟨(R u96 Z1649 96),(R Z5673 u112 112),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2611 u98 98),(R Z7255 u116 116),(R Z2611 u98 98),(R Z2611 u98 98)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4736 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z914 u84 84),(R (R Z5176 u84 84) u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1905,Z5814,Z1905,Z1905⟩,⟨(R (R Z2930 u116 116) u128 128),Z7639,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4816 u12 12) u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1105,Z5354,Z1105,Z1105⟩,⟨Z2131,Z6796,Z2131,Z2131⟩,Z3388⟩,⟨⟨Z484,(R Z4907 u84 84),Z484,Z484⟩,⟨Z1317,Z5524,Z1317,Z1317⟩,⟨(R u111 Z2334 111),Z6978,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3611⟩,⟨⟨(R Z699 u94 94),(R Z5064 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1706 u98 98),(R Z5691 u112 112),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2669,Z7337,Z2669,Z2669⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z971,(R Z5215 u112 112),Z971,Z971⟩,⟨Z1953,(R Z5844 u112 112),Z1953,Z1953⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7710 u98 98) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z334,(R (R Z4845 u12 12) u76 76),Z334,Z334⟩,⟨(R u7 Z1135 7),Z5409,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2188 u98 98),(R Z6840 u98 98),(R Z2188 u98 98),(R Z2188 u98 98)⟩,Z3446⟩,⟨⟨Z531,Z4937,Z531,Z531⟩,⟨Z1375,Z5551,Z1375,Z1375⟩,⟨(R u64 Z2471 64),Z7083,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3661⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z5090 u84 84),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1794,Z5723,Z1794,Z1794⟩,⟨Z2685,Z7489,Z2685,Z2685⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4777 u12 12) u76 76) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z987,Z5260,Z987,Z987⟩,⟨Z2041,Z6354,Z2041,Z2041⟩,⟨(R u126 Z3204 126),(R (R Z7792 u95 95) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4866 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1206 u32 32),Z5458,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2242,Z6884,Z2242,Z2242⟩,Z3515⟩,⟨⟨Z628,(R Z4995 u112 112),Z628,Z628⟩,⟨(R (R Z1444 u76 76) u84 84),Z5579,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u121 Z2547 121),(R Z7126 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3710⟩,⟨⟨(R u65 Z840 65),(R Z5128 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1827,Z5758,Z1827,Z1827⟩,⟨(R u119 Z2761 119),(R Z7550 u116 116),(R u119 Z2761 119),(R u119 Z2761 119)⟩,(R (R Z4010 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4622 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z887,(R Z5155 u84 84),Z887,Z887⟩,⟨(R (R Z1868 u98 98) u116 116),Z5793,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u127 (R u119 Z2866 119) 127),(R (R Z7603 u95 95) u116 116),(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨Z269,(R (R Z4802 u12 12) u76 76),Z269,Z269⟩,⟨(R Z1073 u69 69),Z5301,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u57 Z2095 57),(R Z6739 u95 95),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3355⟩,⟨⟨Z436,(R (R Z4890 u12 12) u76 76),Z436,Z436⟩,⟨(R u121 Z1276 121),(R Z5491 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6941,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3569⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5040 u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5677,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2623,Z7283,Z2623,Z2623⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4742 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,(R Z5183 u84 84),Z926,Z926⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z5820 u112 112),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u57 Z2945 57),(R Z7654 u95 95),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4820 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1112,Z5358,Z1112,Z1112⟩,⟨Z2145,(R Z6804 u116 116),Z2145,Z2145⟩,Z3415⟩,⟨⟨(R Z488 u76 76),(R Z4913 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1337 u94 94),Z5528,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u126 Z2380 126),Z6997,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3633⟩,⟨⟨(R Z704 u94 94),(R Z5068 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1729,Z5696,Z1729,Z1729⟩,⟨Z2673,(R Z7393 u116 116),Z2673,Z2673⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z975,Z5225,Z975,Z975⟩,⟨Z1965,(R Z5850 u112 112),Z1965,Z1965⟩,⟨(R u57 Z3021 57),(R Z7728 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4851 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),Z5428,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2210 u47 47),(R Z6852 u95 95),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3469⟩,⟨⟨(R Z540 u76 76),Z4954,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1392 u95 95) u123 123),Z5557,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R Z2476 u46 46) u47 47),Z7089,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,Z3670⟩,⟨⟨(R Z780 u12 12),(R Z5094 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1815,(R Z5735 u112 112),Z1815,Z1815⟩,⟨Z2691,Z7496,Z2691,Z2691⟩,Z3868⟩⟩,⟨⟨⟨Z164,(R (R Z4782 u12 12) u76 76),Z164,Z164⟩,⟨Z992,Z5268,Z992,Z992⟩,⟨Z2052,(R Z6442 u116 116),Z2052,Z2052⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7808 u98 98),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4871 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u96 Z1217 96),Z5465,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2247,Z6888,Z2247,Z2247⟩,Z3524⟩,⟨⟨Z635,Z5003,Z635,Z635⟩,⟨Z1490,(R Z5656 u112 112),Z1490,Z1490⟩,⟨Z2556,(R Z7146 u98 98),Z2556,Z2556⟩,Z3722⟩,⟨⟨(R u65 Z849 65),(R Z5132 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1831,Z5766,Z1831,Z1831⟩,⟨(R u126 Z2806 126),(R Z7562 u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R (R Z4038 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4654 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z899,(R Z5163 u84 84),Z899,Z899⟩,⟨Z1873,(R Z5798 u112 112),Z1873,Z1873⟩,⟨(R u64 Z2895 64),Z7613,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z288,(R (R (R Z4806 u12 12) u76 76) u112 112),Z288,Z288⟩,⟨Z1077,Z5310,Z1077,Z1077⟩,⟨(R u121 Z2115 121),Z6753,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3373⟩,⟨⟨Z460,(R (R Z4895 u12 12) u76 76),Z460,Z460⟩,⟨Z1282,Z5496,Z1282,Z1282⟩,⟨Z2295,(R Z6957 u116 116),Z2295,Z2295⟩,Z3585⟩,⟨⟨Z682,Z5049,Z682,Z682⟩,⟨(R u1 Z1666 1),Z5682,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2639 u55 55),Z7303,(R Z2639 u55 55),(R Z2639 u55 55)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4748 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z942,(R Z5188 u84 84),Z942,Z942⟩,⟨Z1925,Z5830,Z1925,Z1925⟩,⟨(R u121 Z2951 121),Z7674,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4824 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1121,Z5376,Z1121,Z1121⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6809 u95 95),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3424⟩,⟨⟨(R Z492 u76 76),(R Z4919 u84 84),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1346,(R Z5535 u112 112),Z1346,Z1346⟩,⟨(R u126 Z2393 126),(R Z7032 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3641⟩,⟨⟨(R u7 Z713 7),(R Z5073 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1738,Z5702,Z1738,Z1738⟩,⟨Z2677,Z7418,Z2677,Z2677⟩,Z3835⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R (R Z4766 u12 12) u76 76) u84 84),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z979,Z5231,Z979,Z979⟩,⟨(R Z1973 u98 98),Z5860,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u57 Z3034 57),(R (R Z7746 u98 98) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4857 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),Z5445,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u111 Z2220 111),(R Z6859 u98 98),(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3489⟩,⟨⟨Z545,Z4960,Z545,Z545⟩,⟨Z1398,(R Z5567 u112 112),Z1398,Z1398⟩,⟨(R u57 Z2518 57),Z7097,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3689⟩,⟨⟨(R u96 Z787 96),(R Z5100 u84 84),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1819,Z5741,Z1819,Z1819⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z7508,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4788 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1032,Z5274,Z1032,Z1032⟩,⟨Z2068,(R (R Z6594 u95 95) u116 116),Z2068,Z2068⟩,⟨Z3317,(R Z7825 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4876 u12 12) u76 76) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1228 96),Z5473,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2254,(R Z6892 u95 95),Z2254,Z2254⟩,Z3533⟩,⟨⟨(R Z646 u69 69),Z5015,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5661,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7165 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3733⟩,⟨⟨(R u65 Z856 65),(R Z5136 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1835,(R Z5771 u112 112),Z1835,Z1835⟩,⟨(R u126 Z2813 126),Z7578,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4663 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z910,(R (R Z5172 u84 84) u112 112),Z910,Z910⟩,⟨Z1894,Z5805,Z1894,Z1894⟩,⟨(R u119 Z2907 119),Z7623,(R u119 Z2907 119),(R u119 Z2907 119)⟩⟩,⟨⟨Z292,(R (R Z4810 u12 12) u76 76),Z292,Z292⟩,⟨(R (R Z1098 u30 30) u54 54),Z5328,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2123 121),Z6782,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3382⟩,⟨⟨Z472,(R (R Z4901 u12 12) u76 76),Z472,Z472⟩,⟨(R Z1312 u58 58),Z5506,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u111 Z2322 111),Z6965,(R u111 Z2322 111),(R u111 Z2322 111)⟩,Z3594⟩,⟨⟨Z689,(R Z5059 u84 84),Z689,Z689⟩,⟨(R u65 Z1700 65),(R Z5687 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u119 Z2658 119),Z7326,(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R Z5201 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5839 u112 112),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),(R Z7695 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4841 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1127 u94 94),(R Z5398 u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2183 u98 98),Z6829,(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3430⟩,⟨⟨(R Z515 u12 12),(R Z4930 u112 112),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1363,(R Z5544 u112 112),Z1363,Z1363⟩,⟨(R u111 Z2440 111),(R Z7066 u116 116),(R u111 Z2440 111),(R u111 Z2440 111)⟩,Z3647⟩,⟨⟨(R u71 Z733 71),(R Z5083 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1788,Z5711,Z1788,Z1788⟩,⟨Z2681,(R Z7472 u116 116),Z2681,Z2681⟩,Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4772 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z983,(R Z5251 u112 112),Z983,Z983⟩,⟨(R u7 Z1981 7),(R Z6022 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3095 u58 58),(R Z7764 u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4862 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1194,Z5450,Z1194,Z1194⟩,⟨(R u111 Z2228 111),(R Z6867 u116 116),(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3503⟩,⟨⟨Z620,(R Z4972 u112 112),Z620,Z620⟩,⟨(R u96 Z1421 96),Z5572,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u121 Z2538 121),Z7113,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3694⟩,⟨⟨(R u1 Z814 1),(R Z5110 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1823,Z5748,Z1823,Z1823⟩,⟨(R u119 Z2749 119),(R Z7520 u116 116),(R u119 Z2749 119),(R u119 Z2749 119)⟩,(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4792 u12 12) u76 76) u112 112),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1051,(R Z5285 u112 112),Z1051,Z1051⟩,⟨(R (R Z2077 u103 103) u112 112),Z6720,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨Z3322,(R Z7844 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4880 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),Z5478,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2266 u12 12),Z6896,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3547⟩,⟨⟨(R Z651 u69 69),(R Z5022 u112 112),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1575 u32 32) u63 63),Z5668,(R (R Z1575 u32 32) u63 63),(R (R Z1575 u32 32) u63 63)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7225 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3739⟩,⟨⟨Z868,(R Z5145 u84 84),Z868,Z868⟩,⟨Z1839,Z5776,Z1839,Z1839⟩,⟨Z2821,(R Z7588 u95 95),Z2821,Z2821⟩,(R Z4342 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4562 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z880,(R Z5151 u84 84),Z880,Z880⟩,⟨(R (R Z1865 u98 98) u116 116),Z5786,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u119 Z2858 119),Z7593,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨Z247,(R (R Z4797 u12 12) u76 76),Z247,Z247⟩,⟨Z1067,(R Z5294 u112 112),Z1067,Z1067⟩,⟨Z2083,Z6735,Z2083,Z2083⟩,Z3351⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4886 u12 12) u76 76) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),Z5486,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2282,(R Z6923 u95 95),Z2282,Z2282⟩,Z3564⟩,⟨⟨Z663,(R Z5036 u112 112),Z663,Z663⟩,⟨(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),Z5674,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128)⟩,⟨(R (R Z2612 u98 98) u116 116),(R Z7261 u95 95),(R (R Z2612 u98 98) u116 116),(R (R Z2612 u98 98) u116 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4737 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z915,(R Z5178 u84 84),Z915,Z915⟩,⟨Z1914,(R Z5817 u112 112),Z1914,Z1914⟩,⟨(R u57 Z2939 57),(R Z7641 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4817 u12 12) u76 76),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1106,Z5355,Z1106,Z1106⟩,⟨Z2136,(R Z6798 u98 98),Z2136,Z2136⟩,Z3390⟩,⟨⟨Z485,(R Z4910 u84 84),Z485,Z485⟩,⟨Z1322,(R Z5525 u112 112),Z1322,Z1322⟩,⟨(R u111 Z2336 111),(R Z6980 u116 116),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3613⟩,⟨⟨(R Z701 u94 94),(R Z5065 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1723,Z5693,Z1723,Z1723⟩,⟨Z2670,(R Z7351 u116 116),Z2670,Z2670⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z972,Z5216,Z972,Z972⟩,⟨Z1954,(R Z5845 u112 112),Z1954,Z1954⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7716 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4846 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),Z5415,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2189,Z6841,Z2189,Z2189⟩,Z3447⟩,⟨⟨Z532,Z4940,Z532,Z532⟩,⟨Z1381,(R Z5552 u112 112),Z1381,Z1381⟩,⟨Z2472,Z7084,Z2472,Z2472⟩,Z3663⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5091 u84 84),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1799,Z5730,Z1799,Z1799⟩,⟨Z2686,Z7490,Z2686,Z2686⟩,Z3862⟩⟩,⟨⟨⟨Z141,(R (R Z4778 u12 12) u76 76),Z141,Z141⟩,⟨Z988,(R Z5261 u112 112),Z988,Z988⟩,⟨Z2042,Z6386,Z2042,Z2042⟩,⟨(R u126 Z3205 126),(R Z7798 u98 98),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4868 u12 12) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1207 u32 32),Z5461,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2243,Z6885,Z2243,Z2243⟩,Z3517⟩,⟨⟨Z629,Z4997,Z629,Z629⟩,⟨Z1447,Z5582,Z1447,Z1447⟩,⟨(R u121 Z2548 121),Z7133,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3712⟩,⟨⟨(R u65 Z843 65),(R Z5129 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1828,Z5759,Z1828,Z1828⟩,⟨(R Z2770 u125 125),(R Z7555 u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R (R (R Z4022 u12 12) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4627,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z888,(R Z5157 u84 84),Z888,Z888⟩,⟨(R Z1869 u116 116),Z5794,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u127 (R u119 Z2869 119) 127),(R Z7607 u98 98),(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨Z270,(R (R Z4803 u12 12) u76 76),Z270,Z270⟩,⟨(R Z1074 u69 69),Z5303,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u57 Z2100 57),(R Z6746 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3357⟩,⟨⟨Z440,(R (R Z4891 u12 12) u76 76),Z440,Z440⟩,⟨(R u121 Z1277 121),(R Z5492 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2292 u76 76),Z6942,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3570⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5044,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5678,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R Z2634 u55 55),(R Z7285 u116 116),(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4744 u12 12) u76 76) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z938,(R Z5184 u84 84),Z938,Z938⟩,⟨(R Z1922 u69 69),(R Z5821 u112 112),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z2946 57),(R Z7663 u98 98),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4821 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1114,Z5360,Z1114,Z1114⟩,⟨Z2151,Z6806,Z2151,Z2151⟩,Z3417⟩,⟨⟨(R Z489 u76 76),(R (R Z4914 u84 84) u112 112),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1339 u94 94),Z5529,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2382 126),(R Z6999 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3635⟩,⟨⟨Z705,(R Z5069 u84 84),Z705,Z705⟩,⟨Z1734,Z5698,Z1734,Z1734⟩,⟨Z2674,Z7407,Z2674,Z2674⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z976,Z5227,Z976,Z976⟩,⟨Z1966,Z5854,Z1966,Z1966⟩,⟨(R u57 Z3022 57),(R Z7737 u95 95),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4852 u12 12) u76 76) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),Z5429,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u111 Z2216 111),(R (R Z6854 u95 95) u116 116),(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3470⟩,⟨⟨(R Z541 u76 76),Z4956,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z5559 u112 112),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2507,Z7090,Z2507,Z2507⟩,Z3671⟩,⟨⟨(R (R Z781 u12 12) u32 32),(R (R Z5095 u84 84) u112 112),(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨(R Z1816 u103 103),(R Z5736 u112 112),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2692,Z7497,Z2692,Z2692⟩,Z3875⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4784 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z994,Z5269,Z994,Z994⟩,⟨Z2053,Z6478,Z2053,Z2053⟩,⟨(R u64 (R u62 Z3276 62) 64),(R (R Z7810 u98 98) u116 116),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z386,(R (R Z4872 u12 12) u76 76),Z386,Z386⟩,⟨(R u96 Z1222 96),(R Z5466 u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2248,Z6889,Z2248,Z2248⟩,Z3527⟩,⟨⟨Z637,(R Z5005 u112 112),Z637,Z637⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z5657,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨Z2560,(R Z7147 u98 98),Z2560,Z2560⟩,Z3727⟩,⟨⟨(R u65 Z851 65),(R Z5133 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1832,(R Z5768 u112 112),Z1832,Z1832⟩,⟨(R u126 Z2807 126),Z7567,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z4042 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4658 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z907,(R (R Z5165 u84 84) u112 112),Z907,Z907⟩,⟨Z1874,(R Z5799 u112 112),Z1874,Z1874⟩,⟨(R u64 Z2896 64),Z7614,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z289,(R (R Z4807 u12 12) u76 76),Z289,Z289⟩,⟨Z1079,Z5315,Z1079,Z1079⟩,⟨(R u121 Z2117 121),Z6760,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3375⟩,⟨⟨(R Z461 u12 12),(R (R Z4896 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1288,Z5497,Z1288,Z1288⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6959,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3589⟩,⟨⟨Z683,Z5052,Z683,Z683⟩,⟨(R u1 Z1669 1),Z5683,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u119 Z2651 119),(R Z7318 u116 116),(R u119 Z2651 119),(R u119 Z2651 119)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4749 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z943,(R Z5190 u84 84),Z943,Z943⟩,⟨Z1928,Z5833,Z1928,Z1928⟩,⟨(R u121 Z2952 121),(R Z7676 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4838 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1123 u94 94),(R Z5390 u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6813,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3425⟩,⟨⟨Z493,Z4921,Z493,Z493⟩,⟨Z1347,Z5538,Z1347,Z1347⟩,⟨(R u126 Z2394 126),Z7054,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3642⟩,⟨⟨(R u7 Z716 7),(R Z5076 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,Z5703,Z1765,Z1765⟩,⟨Z2678,(R Z7421 u116 116),Z2678,Z2678⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4768 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,Z5233,Z980,Z980⟩,⟨Z1974,Z5864,Z1974,Z1974⟩,⟨Z3071,Z7749,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4859 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5446,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u111 Z2222 111),(R (R Z6861 u98 98) u116 116),(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3498⟩,⟨⟨Z599,Z4964,Z599,Z599⟩,⟨Z1403,(R Z5568 u112 112),Z1403,Z1403⟩,⟨(R u57 Z2521 57),(R Z7105 u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3690⟩,⟨⟨(R u96 Z798 96),(R Z5103 u84 84),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1820,Z5743,Z1820,Z1820⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z7510 u116 116),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4789 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1034,Z5275,Z1034,Z1034⟩,⟨Z2069,(R Z6694 u116 116),Z2069,Z2069⟩,⟨Z3318,(R Z7828 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4877 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1231 u84 84),(R Z5474 u112 112),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2256,(R Z6893 u98 98),Z2256,Z2256⟩,Z3534⟩,⟨⟨(R Z647 u69 69),Z5018,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5665 u112 112),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7168 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3735⟩,⟨⟨Z859,(R Z5138 u84 84),Z859,Z859⟩,⟨Z1836,(R Z5772 u112 112),Z1836,Z1836⟩,⟨(R u126 Z2815 126),(R Z7579 u95 95),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4686,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z911 u84 84),(R (R Z5173 u84 84) u112 112),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1897,Z5808,Z1897,Z1897⟩,⟨(R u119 Z2908 119),(R Z7625 u116 116),(R u119 Z2908 119),(R u119 Z2908 119)⟩⟩,⟨⟨Z293,(R (R Z4811 u12 12) u76 76),Z293,Z293⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5333 u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2125 121),(R Z6791 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3384⟩,⟨⟨Z473,(R Z4904 u84 84),Z473,Z473⟩,⟨(R (R Z1313 u30 30) u58 58),Z5521,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u111 Z2323 111),(R Z6969 u116 116),(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3595⟩,⟨⟨Z691,(R Z5061 u84 84),Z691,Z691⟩,⟨(R u65 Z1701 65),(R Z5688 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2663 u116 116) u123 123),Z7327,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),Z5206,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5840 u112 112),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2963 121),(R (R Z7703 u95 95) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4842 u12 12) u76 76) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1128 u94 94),(R Z5399 u112 112),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2185,(R Z6830 u95 95),Z2185,Z2185⟩,Z3441⟩,⟨⟨(R Z517 u12 12),Z4931,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1365,Z5545,Z1365,Z1365⟩,⟨(R u127 (R u111 Z2443 111) 127),Z7077,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,Z3649⟩,⟨⟨(R u71 Z736 71),(R Z5085 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1789,Z5715,Z1789,Z1789⟩,⟨Z2682,Z7479,Z2682,Z2682⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4774 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z984,Z5252,Z984,Z984⟩,⟨(R u7 Z1984 7),Z6030,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R Z7772 u95 95) u98 98),(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4863 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1195,Z5451,Z1195,Z1195⟩,⟨Z2230,Z6874,Z2230,Z2230⟩,Z3505⟩,⟨⟨Z621,Z4976,Z621,Z621⟩,⟨Z1424,Z5573,Z1424,Z1424⟩,⟨(R u121 Z2541 121),(R Z7116 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3696⟩,⟨⟨(R u1 Z817 1),(R Z5112 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1824,Z5750,Z1824,Z1824⟩,⟨Z2755,(R Z7529 u116 116),Z2755,Z2755⟩,(R (R Z3994 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4793 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1053,Z5287,Z1053,Z1053⟩,⟨(R (R Z2078 u103 103) u112 112),Z6727,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,Z3323⟩,⟨⟨(R u65 Z421 65),(R (R Z4881 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1244 57),Z5479,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2268 u12 12),Z6897,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3548⟩,⟨⟨Z652,Z5025,Z652,Z652⟩,⟨(R (R Z1577 u32 32) u63 63),Z5669,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2593,Z7227,Z2593,Z2593⟩,Z3756⟩,⟨⟨Z873,(R Z5146 u84 84),Z873,Z873⟩,⟨Z1849,Z5777,Z1849,Z1849⟩,⟨(R u119 Z2852 119),(R Z7589 u98 98),(R u119 Z2852 119),(R u119 Z2852 119)⟩,Z4362⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4566,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,(R Z5152 u84 84),Z882,Z882⟩,⟨(R Z1866 u98 98),Z5790,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u127 (R u119 Z2860 119) 127),(R Z7595 u116 116),(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩⟩,⟨⟨Z267,(R (R Z4799 u12 12) u76 76),Z267,Z267⟩,⟨(R Z1070 u69 69),(R Z5295 u112 112),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u57 Z2086 57),Z6736,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3352⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4887 u12 12) u76 76) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),(R Z5488 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2289 u112 112),Z6927,(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3566⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5037 u112 112),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),Z5675,(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128)⟩,⟨Z2613,(R Z7268 u98 98),Z2613,Z2613⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4739 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z916 u84 84),(R Z5180 u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5818 u112 112),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u57 Z2940 57),(R Z7644 u98 98),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4818 u12 12) u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1108,(R Z5356 u112 112),Z1108,Z1108⟩,⟨Z2138,Z6801,Z2138,Z2138⟩,Z3412⟩,⟨⟨Z486,(R Z4911 u84 84),Z486,Z486⟩,⟨Z1328,Z5526,Z1328,Z1328⟩,⟨Z2339,Z6988,Z2339,Z2339⟩,Z3620⟩,⟨⟨(R Z702 u94 94),(R (R Z5066 u84 84) u112 112),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1724,Z5694,Z1724,Z1724⟩,⟨Z2671,(R Z7360 u116 116),Z2671,Z2671⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z973,Z5219,Z973,Z973⟩,⟨Z1959,(R Z5847 u112 112),Z1959,Z1959⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7723,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4847 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),Z5419,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,Z6843,Z2198,Z2198⟩,Z3454⟩,⟨⟨Z535,Z4946,Z535,Z535⟩,⟨(R (R Z1389 u95 95) u123 123),Z5553,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u64 Z2473 64),(R Z7086 u95 95),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3665⟩,⟨⟨Z758,(R Z5092 u84 84),Z758,Z758⟩,⟨(R Z1813 u103 103),(R Z5732 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2689,Z7491,Z2689,Z2689⟩,Z3864⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4780 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z989,Z5265,Z989,Z989⟩,⟨Z2044,(R Z6394 u116 116),Z2044,Z2044⟩,⟨(R u126 Z3207 126),(R Z7799 u98 98),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4869 u12 12) u76 76) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u96 Z1210 96),Z5462,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2244,Z6886,Z2244,Z2244⟩,Z3519⟩,⟨⟨Z631,Z4998,Z631,Z631⟩,⟨Z1461,Z5584,Z1461,Z1461⟩,⟨(R u121 Z2550 121),(R Z7135 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3713⟩,⟨⟨(R u65 Z845 65),(R Z5130 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1829,Z5762,Z1829,Z1829⟩,⟨(R u126 Z2800 126),Z7557,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R (R Z4026 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4642,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z895,(R (R Z5158 u84 84) u112 112),Z895,Z895⟩,⟨(R (R Z1870 u98 98) u116 116),(R Z5796 u112 112),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u119 (R Z2874 u103 103) 119),(R Z7608 u98 98),(R u119 (R Z2874 u103 103) 119),(R u119 (R Z2874 u103 103) 119)⟩⟩,⟨⟨Z285,(R (R Z4804 u12 12) u76 76),Z285,Z285⟩,⟨(R Z1075 u69 69),Z5305,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u57 Z2102 57),Z6750,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3359⟩,⟨⟨Z447,(R (R Z4892 u12 12) u76 76),Z447,Z447⟩,⟨(R u121 Z1279 121),Z5494,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6951 u98 98),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3572⟩,⟨⟨Z679,Z5045,Z679,Z679⟩,⟨Z1659,(R Z5680 u112 112),Z1659,Z1659⟩,⟨(R Z2635 u55 55),(R Z7288 u116 116),(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3784⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4745 u12 12) u76 76),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z940,(R Z5185 u84 84),Z940,Z940⟩,⟨(R (R Z1923 u69 69) u103 103),Z5823,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u57 Z2947 57),Z7669,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4822 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1115,Z5361,Z1115,Z1115⟩,⟨(R (R Z2157 u46 46) u58 58),Z6807,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3420⟩,⟨⟨(R Z490 u76 76),(R Z4915 u84 84),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1340 u94 94),Z5530,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 Z2384 126),(R Z7025 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3637⟩,⟨⟨(R u7 Z707 7),(R Z5070 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1735,Z5699,Z1735,Z1735⟩,⟨Z2675,Z7412,Z2675,Z2675⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z977,(R Z5228 u112 112),Z977,Z977⟩,⟨(R Z1971 u98 98),Z5855,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u57 Z3032 57),(R (R Z7739 u95 95) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4855 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),Z5443,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2217,(R Z6856 u98 98),Z2217,Z2217⟩,Z3471⟩,⟨⟨(R Z543 u76 76),Z4957,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1394,Z5564,Z1394,Z1394⟩,⟨(R u57 Z2509 57),(R Z7093 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3675⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5096 u84 84),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R Z1817 u103 103),Z5738,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2719,(R Z7499 u116 116),Z2719,Z2719⟩,Z3881⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4785 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1023,(R Z5270 u112 112),Z1023,Z1023⟩,⟨Z2055,(R Z6526 u116 116),Z2055,Z2055⟩,⟨(R u64 (R u62 Z3278 62) 64),(R (R Z7813 u98 98) u116 116),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z387,(R (R Z4873 u12 12) u76 76),Z387,Z387⟩,⟨(R u96 Z1223 96),Z5468,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2250,Z6890,Z2250,Z2250⟩,Z3530⟩,⟨⟨Z641,Z5010,Z641,Z641⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z5658,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨Z2570,Z7158,Z2570,Z2570⟩,Z3729⟩,⟨⟨(R u65 Z853 65),(R Z5134 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,(R Z5769 u112 112),Z1833,Z1833⟩,⟨(R u126 Z2809 126),Z7568,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4661 u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z908,(R Z5167 u84 84),Z908,Z908⟩,⟨Z1879,(R Z5800 u112 112),Z1879,Z1879⟩,⟨Z2897,(R Z7616 u116 116),Z2897,Z2897⟩⟩,⟨⟨Z290,(R (R Z4808 u12 12) u76 76),Z290,Z290⟩,⟨Z1082,(R Z5320 u112 112),Z1082,Z1082⟩,⟨(R u121 Z2119 121),(R Z6762 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3376⟩,⟨⟨(R Z462 u12 12),(R (R Z4898 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5501,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6960,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3591⟩,⟨⟨Z685,Z5054,Z685,Z685⟩,⟨(R u1 Z1672 1),Z5684,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u119 Z2652 119),Z7320,(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z958,Z5193,Z958,Z958⟩,⟨Z1931,Z5835,Z1931,Z1931⟩,⟨(R u121 Z2953 121),Z7678,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4839 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1124 u94 94),Z5395,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2166,Z6814,Z2166,Z2166⟩,Z3427⟩,⟨⟨Z509,Z4925,Z509,Z509⟩,⟨Z1349,Z5540,Z1349,Z1349⟩,⟨(R Z2396 u112 112),Z7063,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3644⟩,⟨⟨(R u7 Z719 7),(R Z5080 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1773,Z5705,Z1773,Z1773⟩,⟨Z2679,(R Z7442 u116 116),Z2679,Z2679⟩,Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4769 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z981,Z5249,Z981,Z981⟩,⟨(R Z1975 u98 98),Z5866,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u64 Z3089 64),(R Z7752 u116 116),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4860 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5447 u112 112),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2224,Z6864,Z2224,Z2224⟩,Z3500⟩,⟨⟨Z609,Z4967,Z609,Z609⟩,⟨Z1409,(R Z5569 u112 112),Z1409,Z1409⟩,⟨(R u57 Z2522 57),Z7107,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3691⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5106 u84 84),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1821,Z5744,Z1821,Z1821⟩,⟨(R (R Z2744 u54 54) u61 61),Z7512,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z3982 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4790 u12 12) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1046,(R Z5278 u112 112),Z1046,Z1046⟩,⟨Z2072,Z6713,Z2072,Z2072⟩,⟨Z3319,(R Z7835 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4878 u12 12) u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1235,Z5475,Z1235,Z1235⟩,⟨Z2259,Z6894,Z2259,Z2259⟩,Z3545⟩,⟨⟨(R Z649 u69 69),Z5019,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1564,Z5666,Z1564,Z1564⟩,⟨(R Z2584 u58 58),Z7217,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3737⟩,⟨⟨Z864,(R (R Z5141 u84 84) u112 112),Z864,Z864⟩,⟨Z1837,Z5774,Z1837,Z1837⟩,⟨(R u126 Z2816 126),Z7584,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4286 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z912 u84 84),(R (R Z5174 u84 84) u112 112),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1902,Z5809,Z1902,Z1902⟩,⟨(R u119 Z2914 119),(R Z7628 u116 116),(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4814 u12 12) u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5352,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),Z6793,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3385⟩,⟨⟨Z476,(R Z4905 u84 84),Z476,Z476⟩,⟨(R (R Z1314 u30 30) u58 58),Z5522,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u111 Z2325 111),Z6972,(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3609⟩,⟨⟨Z693,(R Z5062 u84 84),Z693,Z693⟩,⟨(R u65 Z1703 65),(R Z5689 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2667,Z7328,Z2667,Z2667⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z968 u84 84),Z5210,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5841 u112 112),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7707 u98 98),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4843 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1129,(R Z5400 u112 112),Z1129,Z1129⟩,⟨(R Z2186 u98 98),Z6835,(R Z2186 u98 98),(R Z2186 u98 98)⟩,Z3443⟩,⟨⟨(R Z518 u12 12),Z4934,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1369,Z5547,Z1369,Z1369⟩,⟨(R u127 (R u111 Z2446 111) 127),Z7078,(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩,Z3651⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z5086 u84 84),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1790,(R Z5718 u112 112),Z1790,Z1790⟩,⟨Z2683,(R Z7481 u116 116),Z2683,Z2683⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4775 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z985,Z5255,Z985,Z985⟩,⟨(R u7 Z1990 7),Z6154,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R Z7780 u95 95) u116 116),(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4864 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1203 u32 32),Z5452,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u111 Z2233 111),(R Z6876 u116 116),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3506⟩,⟨⟨Z625,Z4977,Z625,Z625⟩,⟨(R u96 Z1427 96),Z5575,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u121 Z2542 121),(R Z7120 u98 98),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3707⟩,⟨⟨(R u1 Z823 1),(R Z5113 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,(R Z5754 u112 112),Z1825,Z1825⟩,⟨(R u119 Z2757 119),(R Z7541 u98 98),(R u119 Z2757 119),(R u119 Z2757 119)⟩,(R (R Z4002 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4794 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,Z5290,Z1054,Z1054⟩,⟨(R Z2079 u103 103),(R Z6729 u116 116),(R Z2079 u103 103),(R Z2079 u103 103)⟩,Z3326⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4883 u12 12) u76 76) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R Z5481 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2270,(R Z6899 u116 116),Z2270,Z2270⟩,Z3550⟩,⟨⟨Z653,Z5026,Z653,Z653⟩,⟨(R (R Z1578 u32 32) u63 63),Z5670,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R (R Z2607 u98 98) u116 116),Z7232,(R (R Z2607 u98 98) u116 116),(R (R Z2607 u98 98) u116 116)⟩,Z3759⟩,⟨⟨Z875,(R Z5148 u84 84),Z875,Z875⟩,⟨Z1851,Z5780,Z1851,Z1851⟩,⟨(R u127 (R u119 Z2853 119) 127),Z7590,(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩,Z4473⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4582,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z885,(R Z5154 u84 84),Z885,Z885⟩,⟨(R (R Z1867 u98 98) u116 116),Z5791,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u127 (R u119 Z2862 119) 127),(R Z7601 u95 95),(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨Z268,(R (R Z4801 u12 12) u76 76),Z268,Z268⟩,⟨(R Z1072 u69 69),(R Z5296 u112 112),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u57 Z2089 57),Z6737,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3353⟩,⟨⟨(R u65 Z431 65),(R (R Z4889 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1274 121),(R Z5490 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6928,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3568⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5039 u112 112),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),Z5676,(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128)⟩,⟨Z2617,(R Z7276 u116 116),Z2617,Z2617⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4741 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z922,(R Z5181 u84 84),Z922,Z922⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z5819 u112 112),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u57 Z2941 57),(R Z7650 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4819 u12 12) u76 76) u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1109,Z5357,Z1109,Z1109⟩,⟨Z2140,Z6802,Z2140,Z2140⟩,Z3413⟩,⟨⟨(R Z487 u76 76),(R Z4912 u84 84),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1336 u94 94),Z5527,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2346 u125 125),(R Z6990 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3632⟩,⟨⟨(R Z703 u94 94),(R Z5067 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1726,Z5695,Z1726,Z1726⟩,⟨Z2672,(R Z7390 u116 116),Z2672,Z2672⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z4761 u12 12) u76 76) u84 84) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z974,Z5220,Z974,Z974⟩,⟨Z1960,(R Z5848 u112 112),Z1960,Z1960⟩,⟨(R u57 Z3020 57),(R Z7725 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4850 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R Z5424 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2204,(R Z6846 u116 116),Z2204,Z2204⟩,Z3456⟩,⟨⟨Z538,Z4952,Z538,Z538⟩,⟨(R (R Z1390 u95 95) u123 123),Z5556,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u64 Z2474 64),(R Z7087 u98 98),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3666⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5093 u84 84),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R Z1814 u103 103),(R Z5733 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2690,Z7495,Z2690,Z2690⟩,Z3866⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4781 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z990,Z5266,Z990,Z990⟩,⟨Z2047,Z6410,Z2047,Z2047⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R Z7801 u98 98) u116 116),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4870 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1212,Z5464,Z1212,Z1212⟩,⟨Z2245,Z6887,Z2245,Z2245⟩,Z3521⟩,⟨⟨Z632,Z5000,Z632,Z632⟩,⟨(R (R Z1472 u30 30) u61 61),Z5654,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2551 121),(R (R Z7143 u95 95) u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3715⟩,⟨⟨(R u65 Z847 65),(R (R Z5131 u84 84) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1830,Z5763,Z1830,Z1830⟩,⟨(R u126 Z2803 126),(R Z7559 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R Z4030 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4650 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z897,(R Z5159 u84 84),Z897,Z897⟩,⟨Z1871,(R Z5797 u112 112),Z1871,Z1871⟩,⟨Z2878,(R (R Z7610 u98 98) u116 116),Z2878,Z2878⟩⟩,⟨⟨Z287,(R (R Z4805 u12 12) u76 76),Z287,Z287⟩,⟨Z1076,Z5308,Z1076,Z1076⟩,⟨(R u121 Z2112 121),Z6751,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3372⟩,⟨⟨Z459,(R (R Z4894 u12 12) u76 76),Z459,Z459⟩,⟨(R u121 Z1280 121),Z5495,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6955,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3575⟩,⟨⟨Z680,Z5047,Z680,Z680⟩,⟨(R u1 Z1663 1),Z5681,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2637,Z7302,Z2637,Z2637⟩,Z3786⟩⟩,⟨⟨⟨Z35,(R (R Z4747 u12 12) u76 76),Z35,Z35⟩,⟨Z941,(R Z5187 u84 84),Z941,Z941⟩,⟨Z1924,Z5826,Z1924,Z1924⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7673,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4823 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1118,(R Z5366 u112 112),Z1118,Z1118⟩,⟨(R (R Z2159 u46 46) u58 58),Z6808,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3422⟩,⟨⟨Z491,(R Z4917 u84 84),Z491,Z491⟩,⟨Z1341,Z5533,Z1341,Z1341⟩,⟨(R u126 Z2391 126),(R Z7029 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3639⟩,⟨⟨(R u7 Z710 7),(R Z5071 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1736,Z5700,Z1736,Z1736⟩,⟨Z2676,Z7413,Z2676,Z2676⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4765 u12 12) u76 76) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z978,Z5229,Z978,Z978⟩,⟨(R Z1972 u98 98),Z5858,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u57 Z3033 57),(R Z7743 u98 98),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4856 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5444,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z2219,(R Z6858 u98 98),Z2219,Z2219⟩,Z3472⟩,⟨⟨(R Z544 u76 76),(R Z4959 u112 112),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1396,(R Z5566 u112 112),Z1396,Z1396⟩,⟨(R u57 Z2512 57),Z7096,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3677⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R Z5098 u84 84),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1818,Z5740,Z1818,Z1818⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z7506,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,Z3887⟩⟩,⟨⟨⟨Z180,(R (R Z4787 u12 12) u76 76),Z180,Z180⟩,⟨Z1028,Z5271,Z1028,Z1028⟩,⟨Z2056,(R Z6562 u116 116),Z2056,Z2056⟩,⟨(R u64 (R (R Z3289 u32 32) u63 63) 64),Z7823,(R u64 (R (R Z3289 u32 32) u63 63) 64),(R u64 (R (R Z3289 u32 32) u63 63) 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4874 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1224,Z5471,Z1224,Z1224⟩,⟨Z2253,Z6891,Z2253,Z2253⟩,Z3531⟩,⟨⟨Z644,(R Z5014 u112 112),Z644,Z644⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z5660,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2576,Z7163,Z2576,Z2576⟩,Z3732⟩,⟨⟨(R u65 Z854 65),(R Z5135 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1834,(R Z5770 u112 112),Z1834,Z1834⟩,⟨(R u126 Z2812 126),Z7572,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4143 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4662 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z909,(R Z5170 u84 84),Z909,Z909⟩,⟨Z1893,Z5802,Z1893,Z1893⟩,⟨(R (R Z2901 u54 54) u55 55),(R Z7621 u116 116),(R (R Z2901 u54 54) u55 55),(R (R Z2901 u54 54) u55 55)⟩⟩,⟨⟨Z291,(R (R Z4809 u12 12) u76 76),Z291,Z291⟩,⟨Z1088,Z5321,Z1088,Z1088⟩,⟨(R u121 Z2121 121),Z6780,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3380⟩,⟨⟨(R Z464 u12 12),(R (R Z4899 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5504,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6961,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3593⟩,⟨⟨Z687,(R Z5058 u84 84),Z687,Z687⟩,⟨(R u65 Z1698 65),Z5685,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2655,Z7322,Z2655,Z2655⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4752 u12 12) u76 76) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z964 u84 84),Z5200,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1937,(R Z5838 u112 112),Z1937,Z1937⟩,⟨(R u121 Z2961 121),(R Z7683 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4840 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1126 u94 94),(R Z5397 u112 112),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2175,(R Z6816 u116 116),Z2175,Z2175⟩,Z3428⟩,⟨⟨(R Z514 u12 12),Z4928,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1358,Z5542,Z1358,Z1358⟩,⟨(R u127 (R u111 Z2439 111) 127),Z7064,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,Z3645⟩,⟨⟨(R u7 Z722 7),(R (R Z5081 u84 84) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1787,(R Z5710 u112 112),Z1787,Z1787⟩,⟨Z2680,(R Z7451 u116 116),Z2680,Z2680⟩,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4770 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,Z5250,Z982,Z982⟩,⟨(R Z1976 u98 98),Z5869,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z3091,(R Z7761 u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4861 u12 12) u76 76) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,Z5448,Z1182,Z1182⟩,⟨(R u111 Z2226 111),Z6865,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3501⟩,⟨⟨Z618,Z4970,Z618,Z618⟩,⟨(R (R Z1415 u12 12) u32 32),(R Z5570 u112 112),(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨(R u121 Z2535 121),(R Z7110 u98 98),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3692⟩,⟨⟨Z811,(R (R Z5108 u84 84) u112 112),Z811,Z811⟩,⟨Z1822,Z5745,Z1822,Z1822⟩,⟨(R u119 Z2748 119),Z7518,(R u119 Z2748 119),(R u119 Z2748 119)⟩,(R (R Z3986 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4791 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1049,Z5283,Z1049,Z1049⟩,⟨Z2075,Z6718,Z2075,Z2075⟩,⟨Z3321,(R Z7838 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4879 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),Z5476,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2264 u12 12),Z6895,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3546⟩,⟨⟨(R Z650 u69 69),Z5021,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1574 u32 32),Z5667,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7223,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3738⟩,⟨⟨Z866,(R Z5142 u84 84),Z866,Z866⟩,⟨Z1838,Z5775,Z1838,Z1838⟩,⟨(R u126 Z2818 126),(R Z7586 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4734 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z913 u84 84),(R (R Z5175 u84 84) u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1903,Z5812,Z1903,Z1903⟩,⟨Z2920,Z7637,Z2920,Z2920⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4815 u12 12) u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1103,Z5353,Z1103,Z1103⟩,⟨(R u121 Z2128 121),Z6795,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3386⟩,⟨⟨Z483,(R Z4906 u84 84),Z483,Z483⟩,⟨Z1316,Z5523,Z1316,Z1316⟩,⟨(R u111 Z2332 111),Z6976,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3610⟩,⟨⟨Z696,(R Z5063 u84 84),Z696,Z696⟩,⟨(R u65 Z1704 65),(R Z5690 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2668,(R Z7330 u116 116),Z2668,Z2668⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,Z5214,Z969,Z969⟩,⟨Z1952,(R Z5843 u112 112),Z1952,Z1952⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7708 u98 98),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R Z4844 u12 12) u76 76),(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨(R u7 Z1132 7),(R Z5401 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2187 u98 98),(R Z6837 u116 116),(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3445⟩,⟨⟨Z519,Z4935,Z519,Z519⟩,⟨Z1370,Z5549,Z1370,Z1370⟩,⟨(R (R u111 (R Z2449 u103 103) 111) u112 112),Z7082,(R (R u111 (R Z2449 u103 103) 111) u112 112),(R (R u111 (R Z2449 u103 103) 111) u112 112)⟩,Z3658⟩,⟨⟨(R u71 Z742 71),(R Z5088 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1793,Z5722,Z1793,Z1793⟩,⟨Z2684,(R Z7484 u116 116),Z2684,Z2684⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4776 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z986,Z5256,Z986,Z986⟩,⟨Z2030,(R Z6162 u116 116),Z2030,Z2030⟩,⟨(R (R Z3120 u123 123) u128 128),(R (R Z7789 u95 95) u116 116),(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4865 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1205,(R Z5457 u112 112),Z1205,Z1205⟩,⟨(R Z2239 u123 123),(R Z6879 u116 116),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3512⟩,⟨⟨Z626,Z4994,Z626,Z626⟩,⟨(R u96 Z1433 96),Z5577,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u121 Z2544 121),Z7123,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3708⟩,⟨⟨(R u1 Z830 1),(R Z5127 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1826,Z5755,Z1826,Z1826⟩,⟨(R u119 Z2758 119),(R (R Z7544 u98 98) u116 116),(R u119 Z2758 119),(R u119 Z2758 119)⟩,(R (R Z4006 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4795 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1058,(R Z5292 u112 112),Z1058,Z1058⟩,⟨(R (R Z2080 u103 103) u112 112),Z6732,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,Z3327⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4884 u12 12) u76 76) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),Z5482,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2271,Z6901,Z2271,Z2271⟩,Z3551⟩,⟨⟨Z654,Z5027,Z654,Z654⟩,⟨(R Z1579 u63 63),Z5672,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2610 u98 98) u116 116),Z7253,(R (R Z2610 u98 98) u116 116),(R (R Z2610 u98 98) u116 116)⟩,Z3763⟩,⟨⟨Z877,(R Z5149 u84 84),Z877,Z877⟩,⟨Z1853,Z5781,Z1853,Z1853⟩,⟨(R u119 Z2855 119),Z7591,(R u119 Z2855 119),(R u119 Z2855 119)⟩,Z4494⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32869 ok32869)
