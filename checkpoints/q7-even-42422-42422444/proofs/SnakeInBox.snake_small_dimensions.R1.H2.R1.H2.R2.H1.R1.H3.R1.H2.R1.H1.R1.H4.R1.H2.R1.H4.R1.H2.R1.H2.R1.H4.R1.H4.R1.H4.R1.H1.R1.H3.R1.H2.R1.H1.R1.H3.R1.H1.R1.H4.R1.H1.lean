import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s34159 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457383) (lf 57349) (lf 57349)) (node (lf 26940786663461) (lf 7527082315773431414812) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503909063) (lf 9150593983432754987092) (lf 15503909063) (lf 15503909063)) (node (lf 131407143297191) (lf 118753161887764) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1269899) (lf 100059182333963) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 918839882200645672) (lf 7449600047) (lf 7449600047)) (node (lf 8707854109071898083468) (lf 7453115184498247565320) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1728691) (lf 7453277323980437848090) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 126454307012636) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 1008900882047959084) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098999269854716100) (lf 7674674271766769500168) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3162383) (lf 7674674288259443916838) (lf 3162383) (lf 3162383))) (node (node (lf 1318945) (lf 112163071557696) (lf 1318945) (lf 1318945)) (node (lf 35738356228145) (lf 1116992771199991862) (lf 35738356228145) (lf 35738356228145)) (node (lf 1843415) (lf 7674638245168773726220) (lf 1843415) (lf 1843415)) (lf 3522871))) (node (node (node (lf 1597573) (lf 3539315) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 8412634117704157593628) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1613961) (lf 9150593984532266614870) (lf 1613961) (lf 1613961)) (node (lf 131407411962027) (lf 7453223278585886048278) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7526974222789667537028) (lf 1116991671687872523) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62125695639569) (lf 117655261069352) (lf 62125695639569) (lf 62125695639569)) (node (lf 16040714439) (lf 6124994647185017716744) (lf 16040714439) (lf 16040714439)) (node (lf 16712130743) (lf 7453232291282698944544) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256777044239291965446) (lf 15704342568) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1107986675685277862) (lf 8633941016587685855284) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16577650839) (lf 828739301008375820) (lf 16577650839) (lf 16577650839)) (node (lf 3162395) (lf 7674755355251759988778) (lf 3162395) (lf 3162395))) (node (node (lf 2617548835) (lf 119860995244116) (lf 2617548835) (lf 2617548835)) (node (lf 5033730115) (lf 8412697184591615311930) (lf 5033730115) (lf 5033730115)) (node (lf 123709890896033) (lf 738675003700232212) (lf 123709890896033) (lf 123709890896033)) (lf 3195205))) (node (node (node (lf 1409392645) (lf 12080701492) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131685) (lf 1053928082228723740) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314784459) (lf 1026943867859796064) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856929895) (lf 7305739397988488773654) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433739) (lf 117657073221718) (lf 1433739) (lf 1433739)) (node (lf 3959873587) (lf 7896017206044386557996) (lf 3959873587) (lf 3959873587)) (node (lf 15101206673) (lf 7453178234893030866952) (lf 15101206673) (lf 15101206673)) (node (lf 16376496348) (lf 7453250307880231714852) (lf 16376496348) (lf 16376496348))) (node (node (lf 102814874558611) (lf 102266661453876) (lf 102814874558611) (lf 102814874558611)) (node (lf 11511308769138242404392) (lf 1116991671688364084) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 16711885015) (lf 6789095450437302304780) (lf 16711885015) (lf 16711885015)) (node (lf 3162407) (lf 7969903268128231079992) (lf 3162407) (lf 3162407))) (node (node (lf 29140078370853) (lf 14630649946) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042021381) (lf 8043735284817523802176) (lf 55531042021381) (lf 55531042021381)) (node (lf 15772442787) (lf 891800691847462932) (lf 15772442787) (lf 15772442787)) (lf 3211601))) (node (node (node (lf 1122439) (lf 15301927012) (lf 1122439) (lf 1122439)) (node (lf 130303739076749) (lf 98963563118632) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849541) (lf 134701180551188) (lf 121509793849541) (lf 121509793849541)) (node (lf 974947) (lf 7969714100451206758426) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 126453166243942) (lf 5436219409) (lf 5436219409)) (node (lf 11363446580124630417428) (lf 7896071249239915102252) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14698569923) (lf 6494001586253917896712) (lf 14698569923) (lf 14698569923)) (node (lf 3318163) (lf 7674737337554715590692) (lf 3318163) (lf 3318163))) (node (node (lf 1279039888305586188) (lf 117659958689846) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12550815914) (lf 9150539923744552026166) (lf 12550815914) (lf 12550815914)) (node (lf 14698569883) (lf 7969714092754625363980) (lf 14698569883) (lf 14698569883)) (lf 3440941)) (node (node (lf 1026915284114751620) (lf 774704900767809564) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840311429) (lf 8486484170782192386124) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400242012121219110) (lf 91263626166292) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359067)))) (node (node (node (node (lf 548869) (lf 3457387) (lf 548869) (lf 548869)) (node (lf 26940786663433) (lf 6863008536317934354460) (lf 26940786663433) (lf 26940786663433)) (node (lf 13356277897) (lf 9150621005030519259220) (lf 13356277897) (lf 13356277897)) (node (lf 1892581) (lf 972888576092618772) (lf 1892581) (lf 1892581))) (node (node (lf 42334217805837) (lf 119856096297000) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 1053947873035026472) (lf 11745452199) (lf 11745452199)) (node (lf 7449747535) (lf 693629111150739464) (lf 7449747535) (lf 7449747535)) (node (lf 2007253) (lf 909811792090742810) (lf 2007253) (lf 2007253))) (node (node (lf 14161240211) (lf 11543085096) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 1116987273641852972) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104419557713788998) (lf 7674728314962298044424) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3293455) (lf 7674728331454972461094) (lf 3293455) (lf 3293455))) (node (node (lf 87046201075363972919820304) (lf 123158187999296) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4362592305) (lf 8633995063081749282874) (lf 4362592305) (lf 4362592305)) (node (lf 1761487) (lf 7969822179145682452492) (lf 1761487) (lf 1761487)) (lf 3440955))) (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 129204361732267) (lf 8486457122796149047324) (lf 129204361732267) (lf 129204361732267)) (node (lf 1777801) (lf 9150621006130030886998) (lf 1777801) (lf 1777801)) (node (lf 1071986469458690218) (lf 6494001593950499291158) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 253969) (lf 1053944576715079738) (lf 253969) (lf 253969)) (node (lf 91882494649641645491159056) (lf 123152819290152) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 62127843434573) (lf 675614715057192968) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577781975) (lf 7453313356075991760928) (lf 16577781975) (lf 16577781975))) (node (node (lf 117657878806662) (lf 100067101294636) (lf 117657878806662) (lf 117657878806662)) (node (lf 1515577) (lf 9150503893848021368884) (lf 1515577) (lf 1515577)) (node (lf 66526426882133) (lf 909804095509004300) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293467) (lf 7674674293757002055728) (lf 3293467) (lf 3293467))) (node (node (lf 11476967587) (lf 128657088397396) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 1008908578629353530) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 84666556301332) (lf 7181475939) (lf 7181475939)) (lf 3162439))) (node (node (node (lf 4630683653) (lf 12483387450) (lf 4630683653) (lf 4630683653)) (node (lf 1351106279510458404) (lf 864785690750451752) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8634058124478226456714) (lf 1053965465624068192) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 110620845065368920025317422) (lf 7453367393773962166294) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695919) (lf 1035951066443415563) (lf 1695919) (lf 1695919)) (node (lf 12148170915) (lf 9150395803058917769260) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 6493974564656153624584) (lf 6107603027) (lf 6107603027)) (node (lf 991329) (lf 792723698531827748) (lf 991329) (lf 991329))) (node (node (lf 837755303000948874) (lf 117659824472116) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 136902151184565) (lf 8264979114614571089974) (lf 136902151184565) (lf 136902151184565)) (node (lf 16711950553) (lf 7453178237092054122508) (lf 16711950553) (lf 16711950553)) (node (lf 3309863) (lf 909835981346619454) (lf 3309863) (lf 3309863))) (node (node (lf 55528894341157) (lf 128657893703776) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295802051) (lf 9150548936441364922432) (lf 14295802051) (lf 14295802051)) (node (lf 195719848542276) (lf 747687700647411732) (lf 195719848542276) (lf 195719848542276)) (lf 3375445))) (node (node (node (lf 1122313) (lf 15704612970) (lf 1122313) (lf 1122313)) (node (lf 1062944631225090188) (lf 1026920777309929512) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886871693) (lf 1103483074781839396) (lf 130305886871693) (lf 130305886871693)) (node (lf 811059) (lf 7453223280784909303834) (lf 811059) (lf 811059))) (node (node (lf 14026940557) (lf 1117021359777448042) (lf 14026940557) (lf 14026940557)) (node (lf 1098979476296319140) (lf 9150503889449974857772) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48933972369477) (lf 7453232278088559411208) (lf 48933972369477) (lf 48933972369477)) (node (lf 3178761) (lf 7453250308979743342630) (lf 3178761) (lf 3178761))) (node (node (lf 121506840682637) (lf 128655075131446) (lf 121506840682637) (lf 121506840682637)) (node (lf 102816283967642) (lf 963870383332311094) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832853205) (lf 7674584201973245181964) (lf 14832853205) (lf 14832853205)) (lf 3211569)) (node (node (lf 56628540153895) (lf 1008892084880736284) (lf 56628540153895) (lf 56628540153895)) (node (lf 47834057990211) (lf 9150593979034708475980) (lf 47834057990211) (lf 47834057990211)) (node (lf 15504007335) (lf 936839987327189012) (lf 15504007335) (lf 15504007335)) (lf 3490139)))) (node (node (node (node (lf 548875) (lf 3285391) (lf 548875) (lf 548875)) (node (lf 31338833158153) (lf 8412535038512355262492) (lf 31338833158153) (lf 31338833158153)) (node (lf 1777863) (lf 8265123247394833252438) (lf 1777863) (lf 1777863)) (node (lf 1925227) (lf 6272586621870053474326) (lf 1925227) (lf 1925227))) (node (node (lf 112709673787525) (lf 128652189450280) (lf 112709673787525) (lf 112709673787525)) (node (lf 1450033) (lf 1117004865827602472) (lf 1450033) (lf 1450033)) (node (lf 14027448523) (lf 765686706262409224) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 7969930273233320935450) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981046450943836164) (lf 12885426216) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 819754095744565300) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384967) (lf 7969930263337716285448) (lf 14564384967) (lf 14564384967)) (node (lf 3227925) (lf 6789194546121779052586) (lf 3227925) (lf 3227925))) (node (node (lf 123708011454621) (lf 12885819456) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115288670369) (lf 8043735281518988918842) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510288929) (lf 7674755338759085572108) (lf 6510288929) (lf 6510288929)) (lf 3162431))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 129205167055019) (lf 963856089681149980) (lf 129205167055019) (lf 129205167055019)) (node (lf 58829979623499) (lf 9150593986731289870426) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726117) (lf 7305658333195195957270) (lf 15906726117) (lf 15906726117))) (node (node (lf 385055) (lf 981896878281670732) (lf 385055) (lf 385055)) (node (lf 105564995961004) (lf 1117019159478976552) (lf 105564995961004) (lf 105564995961004)) (node (lf 12396716465226540220432) (lf 7674521149379438624776) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8120901689) (lf 6494001601647080685604) (lf 8120901689) (lf 8120901689))) (node (node (lf 32437673631771) (lf 117659287601196) (lf 32437673631771) (lf 32437673631771)) (node (lf 35737953558569) (lf 9150548929844295155764) (lf 35737953558569) (lf 35737953558569)) (node (lf 1549291054346977364) (lf 5682272791614206427148) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 3490077) (lf 7969903263730184568880) (lf 3490077) (lf 3490077))) (node (node (lf 12013854883) (lf 123159664394326) (lf 12013854883) (lf 12013854883)) (node (lf 15235342531) (lf 1026922977138868282) (lf 15235342531) (lf 15235342531)) (node (lf 15504023779) (lf 936833390257324052) (lf 15504023779) (lf 15504023779)) (lf 3293511))) (node (node (node (lf 11074117765) (lf 13691347020) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 94565516541992) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 9150639028225121796196) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943847) (lf 6125039693076896153626) (lf 16040943847) (lf 16040943847))) (node (node (lf 2214731789) (lf 123154631360608) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 819749697698054188) (lf 12282388627) (lf 12282388627)) (node (lf 6107586579) (lf 6272631650169745866760) (lf 6107586579) (lf 6107586579)) (node (lf 794689) (lf 7674638258362913259556) (lf 794689) (lf 794689))) (node (node (lf 981886983751221386) (lf 126455917625396) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 136352328261814) (lf 9150422830154240180278) (lf 136352328261814) (lf 136352328261814)) (node (lf 190221619183690) (lf 6125039685380314759180) (lf 190221619183690) (lf 190221619183690)) (lf 3522857)) (node (node (lf 125905692565667) (lf 128658162139236) (lf 125905692565667) (lf 125905692565667)) (node (lf 14295867589) (lf 9150611986836148224064) (lf 14295867589) (lf 14295867589)) (node (lf 15369789637) (lf 882795691481792532) (lf 15369789637) (lf 15369789637)) (lf 3490133))) (node (node (node (lf 1188972292462395396) (lf 16644137080) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3288719399) (lf 954865381221548072) (lf 3288719399) (lf 3288719399)) (node (lf 130306155323533) (lf 134703730999358) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007267) (lf 7231871359099246788634) (lf 2007267) (lf 2007267))) (node (node (lf 11879587985) (lf 94568469331996) (lf 11879587985) (lf 11879587985)) (node (lf 1499191) (lf 9150539918246993887276) (lf 1499191) (lf 1499191)) (node (lf 1531272257522516036) (lf 7453250292487068925960) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293449) (lf 7305703377987562766374) (lf 3293449) (lf 3293449))) (node (node (lf 120956816408716) (lf 116560715481146) (lf 120956816408716) (lf 120956816408716)) (node (lf 34638576148527) (lf 9150566945342316298294) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305037) (lf 7231871351402665394188) (lf 15101305037) (lf 15101305037)) (lf 3375413)) (node (node (lf 88859811120685952352403462) (lf 1116978477548240924) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736550504384708614) (lf 1053954470507790412) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781959) (lf 972870983906312212) (lf 16577781959) (lf 16577781959)) (lf 3375461)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359091) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920724719606218129416) (lf 837755300114546716) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1712325) (lf 9150566962934502342742) (lf 1712325) (lf 1712325)) (node (lf 1630363545428901930) (lf 7453205264187376533526) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 95118293049477) (lf 94567329038380) (lf 95118293049477) (lf 95118293049477)) (node (lf 62125695672361) (lf 1053958868151468072) (lf 62125695672361) (lf 62125695672361)) (node (lf 13893198023) (lf 972852292208459784) (lf 13893198023) (lf 13893198023)) (node (lf 7986667575) (lf 7674584212968361459744) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832446984211) (lf 14630469672) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802102669463) (lf 8633913994989921583156) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430134471) (lf 738667307118788620) (lf 14430134471) (lf 14430134471)) (node (lf 3227927) (lf 7969822195638356869162) (lf 3227927) (lf 3227927))) (node (node (lf 123158188531868) (lf 125358016593996) (lf 123158188531868) (lf 123158188531868)) (node (lf 106115221553312) (lf 9150539925943575281722) (lf 106115221553312) (lf 106115221553312)) (node (lf 15101304993) (lf 693636807732150292) (lf 15101304993) (lf 15101304993)) (lf 3309887))) (node (node (node (lf 872488965) (lf 9060024331) (lf 872488965) (lf 872488965)) (node (lf 8633913991695816810634) (lf 9150593952646429409308) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 120410416455883) (lf 9150612001129799385178) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676909) (lf 7453250300183650320406) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187979) (lf 1035944469373550603) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 6715425585324827770924) (lf 1466419) (lf 1466419)) (node (lf 15101206735) (lf 6125012661583527231496) (lf 15101206735) (lf 15101206735)) (node (lf 1121531563521802424) (lf 7453232293481722200100) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 50031738707987) (lf 128654404042796) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524816023605) (lf 1008905280094470196) (lf 66524816023605) (lf 66524816023605)) (node (lf 123709622509781) (lf 7674521151578461880332) (lf 123709622509781) (lf 123709622509781)) (node (lf 3277089) (lf 972878680487870520) (lf 3277089) (lf 3277089))) (node (node (lf 1351717) (lf 14362214486) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 9150639005135377612858) (lf 1613893) (lf 1613893)) (node (lf 15772475619) (lf 792721498568917012) (lf 15772475619) (lf 15772475619)) (lf 3342667))) (node (node (node (lf 73735) (lf 14362435670) (lf 73735) (lf 73735)) (node (lf 130303739125925) (lf 918833285130780712) (lf 130303739125925) (lf 130303739125925)) (node (lf 1495237412451287052) (lf 1117019159479058534) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040911023) (lf 7231844337501482516506) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473609) (lf 125353654616164) (lf 3288473609) (lf 3288473609)) (node (lf 1482805) (lf 8043618180232095678508) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 7305649318299359805448) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 909817289648881700) (lf 3227907) (lf 3227907))) (node (node (lf 15944730714125) (lf 102266795671606) (lf 15944730714125) (lf 15944730714125)) (node (lf 32439015923739) (lf 918834387058524214) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853203) (lf 7231844329804901122060) (lf 14832853203) (lf 14832853203)) (lf 3260715)) (node (node (lf 125905692565637) (lf 136354877866086) (lf 125905692565637) (lf 125905692565637)) (node (lf 14295801989) (lf 954875278705459276) (lf 14295801989) (lf 14295801989)) (node (lf 15369543845) (lf 972867685371379732) (lf 15369543845) (lf 15369543845)) (lf 3178841))) (node (node (node (lf 221195) (lf 85771236016156) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 1035930175722176552) (lf 4228243499) (lf 4228243499)) (node (lf 8117504253868195217548) (lf 6051162634893771505672) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023635) (lf 7969741122048971030554) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 116558702215196) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 8412697176895033917484) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406084) (lf 7453277314084833198088) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3244301) (lf 828753595062485030) (lf 3244301) (lf 3244301))) (node (node (lf 4228128799) (lf 126456320278586) (lf 4228128799) (lf 4228128799)) (node (lf 11732417495893935505438) (lf 9150611981338590085174) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832738461) (lf 6789167508031340363788) (lf 14832738461) (lf 14832738461)) (lf 3506485)) (node (node (lf 1035923583015338118) (lf 8412490002516081475612) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430036163) (lf 9150548947436481200212) (lf 14430036163) (lf 14430036163)) (node (lf 131407143526567) (lf 909828284765110292) (lf 131407143526567) (lf 131407143526567)) (lf 3506533))))) (node (node (node (node (node (lf 90117) (lf 3359083) (lf 90117) (lf 90117)) (node (lf 31338833174565) (lf 8412526031313100505116) (lf 31338833174565) (lf 31338833174565)) (node (lf 8486466157489704943750) (lf 1026937270790029396) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805189808295) (lf 909834881834975252) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1400971) (lf 102263909990440) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 963875879145439272) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 7674476113383164837896) (lf 1695823) (lf 1695823)) (node (lf 1108019663920054450) (lf 7674638252865355120666) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12013723795) (lf 128653330300956) (lf 12013723795) (lf 12013723795)) (node (lf 65425170161703) (lf 9150593961442522431532) (lf 65425170161703) (lf 65425170161703)) (node (lf 1761367) (lf 7969822176946659196936) (lf 1761367) (lf 1761367)) (node (lf 3211535) (lf 7969822193439333613606) (lf 3211535) (lf 3211535))) (node (node (lf 53330676293661) (lf 116561118134336) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356228129) (lf 9150449853951027707962) (lf 35738356228129) (lf 35738356228129)) (node (lf 1843407) (lf 7969786150348663422988) (lf 1843407) (lf 1843407)) (lf 3277113))) (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 90068884532267570048622602) (lf 8486421093999130017820) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1777873) (lf 1026938370301657174) (lf 1777873) (lf 1777873)) (node (lf 131407411765419) (lf 7674584207470803320854) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7527046280383705464964) (lf 1116991672963498036) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91880723694654925561987088) (lf 119854284357672) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1958095) (lf 6272568599774962565128) (lf 1958095) (lf 1958095)) (node (lf 2023655) (lf 7674593220167616217120) (lf 2023655) (lf 2023655))) (node (node (lf 84023517546408279781031942) (lf 917544) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1107986675685277846) (lf 9150449850652492824628) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9076770979996205891734) (lf 76969974857740) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195163) (lf 7969903260431649685546) (lf 3195163) (lf 3195163))) (node (node (lf 2885984291) (lf 123159530176596) (lf 2885984291) (lf 2885984291)) (node (lf 5033746499) (lf 981886980865081402) (lf 5033746499) (lf 5033746499)) (node (lf 1013430876934635680) (lf 747682203089190932) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3227973))) (node (node (node (lf 2483134469) (lf 12080734260) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 9150638988642703196188) (lf 26941055131661) (lf 26941055131661)) (node (lf 129206509461699) (lf 9150612004428334268512) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129856929871) (lf 7453313350578433622038) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1695883) (lf 1035947767908483083) (lf 1695883) (lf 1695883)) (node (lf 3691405347) (lf 8043591158634331406380) (lf 3691405347) (lf 3691405347)) (node (lf 1008921229322190992) (lf 7674539163777948139528) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023663) (lf 7674611236765148987428) (lf 2023663) (lf 2023663))) (node (node (lf 120407060603027) (lf 105565196386356) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115288719541) (lf 7527109351664846848054) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101272277) (lf 693631312589963276) (lf 15101272277) (lf 15101272277)) (node (lf 3211559) (lf 7969930289725995352120) (lf 3211559) (lf 3211559))) (node (node (lf 55528357437477) (lf 136354072559706) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953868503918561476612) (lf 9150539929242110165056) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 8634112179769926238370) (lf 909815090625380372) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244369))) (node (node (node (lf 1237127) (lf 15301959780) (lf 1237127) (lf 1237127)) (node (lf 792728653582860428) (lf 954863182198259752) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130305886871749) (lf 134703730999316) (lf 130305886871749) (lf 130305886871749)) (node (lf 974931) (lf 6125057707475405668378) (lf 974931) (lf 974931))) (node (node (lf 9731940489) (lf 1117019159478976523) (lf 9731940489) (lf 9731940489)) (node (lf 1387137825643986964) (lf 8412580083304722071596) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698569875) (lf 6789149491433807593480) (lf 14698569875) (lf 14698569875)) (node (lf 3350935) (lf 7969885242734605287460) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397517) (lf 123157516910646) (lf 88521223397517) (lf 88521223397517)) (node (lf 12550815898) (lf 8043744286519220420662) (lf 12550815898) (lf 12550815898)) (node (lf 14698504347) (lf 6125057699778824273932) (lf 14698504347) (lf 14698504347)) (lf 3457325)) (node (node (lf 1026919682161262724) (lf 810733698323644444) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125908377182341) (lf 981896876469731404) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208400238163494748198) (lf 882796790993436692) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3391835)))) (node (node (node (node (lf 155655) (lf 3506539) (lf 155655) (lf 155655)) (node (lf 31338833174537) (lf 7822239228152575868956) (lf 31338833174537) (lf 31338833174537)) (node (lf 14564335815) (lf 1053958868554301524) (lf 14564335815) (lf 14564335815)) (node (lf 2040039) (lf 972891874627551252) (lf 2040039) (lf 2040039))) (node (node (lf 80999653353768227677749252) (lf 125353386082344) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452267) (lf 105560632983592) (lf 16040452267) (lf 16040452267)) (node (lf 5302214727) (lf 720650709317615624) (lf 5302214727) (lf 5302214727)) (node (lf 2007221) (lf 7453376403172240179226) (lf 2007221) (lf 2007221))) (node (node (lf 945853788618670227) (lf 12080021544) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 93696104730989123407855638) (lf 6863008549512073887796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419557713788950) (lf 7674737322161552801800) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3326223) (lf 7674737338654227218470) (lf 3326223) (lf 3326223))) (node (node (lf 10625756967207516225552) (lf 125357211287616) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4362592289) (lf 918836586081779770) (lf 4362592289) (lf 4362592289)) (node (lf 123159933796558) (lf 909804095509348364) (lf 123159933796558) (lf 123159933796558)) (lf 3473723))) (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 102815948431523) (lf 954848890426392604) (lf 102815948431523) (lf 102815948431523)) (node (lf 972891882010476680) (lf 1053959968065929302) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1071986469458493610) (lf 6789149499130388987926) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 385041) (lf 102263910432826) (lf 385041) (lf 385041)) (node (lf 106114751783085) (lf 1117015860944044072) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192783) (lf 7231799291609604079624) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577781943) (lf 7674674284960909033504) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870385950048390) (lf 105564659515436) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953558581) (lf 954862084565925940) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526963769431) (lf 936825693675880460) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326235) (lf 7969822198936891752496) (lf 3326235) (lf 3326235))) (node (node (lf 12013838499) (lf 14227996756) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 9150593969139103825978) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 882790193923571732) (lf 7181492323) (lf 7181492323)) (lf 3211591))) (node (node (node (lf 9463472261) (lf 12885426183) (lf 9463472261) (lf 9463472261)) (node (lf 1351106279510458380) (lf 954857684640038952) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8634058123378647646346) (lf 9150639026026098540640) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13503521126143666798638) (lf 7674728322658879438870) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 927837190414745734) (lf 123152819290119) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12148170899) (lf 7822239236948668891180) (lf 12148170899) (lf 12148170899)) (node (lf 5704933443) (lf 7453205256490795139080) (lf 5704933443) (lf 5704933443)) (node (lf 991297) (lf 7231916400593078714404) (lf 991297) (lf 991297))) (node (node (lf 981870491076804746) (lf 119858847760436) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 105565532897460) (lf 8412553067204515938358) (lf 105565532897460) (lf 105565532897460)) (node (lf 1117015867454570708) (lf 7674539165976971395084) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3326247) (lf 936859778536783934) (lf 3326247) (lf 3326247))) (node (node (lf 88253503491431971867082756) (lf 15033303136) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369543875) (lf 9150566950839874437184) (lf 15369543875) (lf 15369543875)) (node (lf 195719848542244) (lf 765702099425329172) (lf 195719848542244) (lf 195719848542244)) (lf 3391829))) (node (node (node (lf 9740061023700435124228) (lf 1106032) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062946280693858444) (lf 100063074762792) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306155323589) (lf 1103483074916057126) (lf 130306155323589) (lf 130306155323589)) (node (lf 679987) (lf 7969732114849716273178) (lf 679987) (lf 679987))) (node (node (lf 10805715081) (lf 136348502524016) (lf 10805715081) (lf 10805715081)) (node (lf 134152768102578) (lf 8265096202707324796972) (lf 134152768102578) (lf 134152768102578)) (node (lf 48933972369429) (lf 7674593206973476683784) (lf 48933972369429) (lf 48933972369429)) (node (lf 3211529) (lf 7674611237864660615206) (lf 3211529) (lf 3211529))) (node (node (lf 87971467575436) (lf 12214730806) (lf 87971467575436) (lf 87971467575436)) (node (lf 35738356244535) (lf 9150548930943806783542) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853197) (lf 7969732107153134878732) (lf 14832853197) (lf 14832853197)) (lf 3244337)) (node (node (lf 88858040197222780681601030) (lf 1026906483658653724) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630151012419) (lf 1026932872743518284) (lf 56630151012419) (lf 56630151012419)) (node (lf 16577847527) (lf 972868784883023892) (lf 16577847527) (lf 16577847527)) (lf 3539291)))) (node (node (node (node (lf 286739) (lf 3309935) (lf 286739) (lf 286739)) (node (lf 31339370061833) (lf 8486322014807327686684) (lf 31339370061833) (lf 31339370061833)) (node (lf 14564253833) (lf 8486484176279750525014) (lf 14564253833) (lf 14564253833)) (node (lf 61030076604459) (lf 6493947550754970746902) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293082253) (lf 9329049640) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446959) (lf 963886874261880872) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027448519) (lf 792708304429285384) (lf 14027448519) (lf 14027448519)) (node (lf 8121147447) (lf 6125057710773940551712) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981059645083369476) (lf 13690830888) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101717107957911) (lf 9150404814656219037748) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384919) (lf 675616911396077580) (lf 14564384919) (lf 14564384919)) (node (lf 3277077) (lf 7453277332776530870314) (lf 3277077) (lf 3277077))) (node (node (lf 123708011454609) (lf 136352327729216) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953518256) (lf 8486457139288823463994) (lf 12953518256) (lf 12953518256)) (node (lf 6510223393) (lf 8781559983183671934988) (lf 6510223393) (lf 6510223393)) (lf 3211583))) (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 129205167022243) (lf 9150548916650155622428) (lf 129205167022243) (lf 129205167022243)) (node (lf 99739700883462732043010058) (lf 8486529214475047567450) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726093) (lf 7453232285785140805654) (lf 15906726093) (lf 15906726093))) (node (node (lf 647199) (lf 1035940071326973963) (lf 647199) (lf 647199)) (node (lf 97318457409680) (lf 128650377510952) (lf 97318457409680) (lf 97318457409680)) (node (lf 12396716473473078771728) (lf 8781325793804024987656) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1693419988264353848) (lf 6789149506826970382372) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 50031738724379) (lf 119858310889516) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524816023607) (lf 981883682330198068) (lf 66524816023607) (lf 66524816023607)) (node (lf 1549304248486510676) (lf 6493929530858903093260) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 3178785) (lf 7969930285327948841008) (lf 3178785) (lf 3178785))) (node (node (lf 15235080355) (lf 125358687682646) (lf 15235080355) (lf 15235080355)) (node (lf 14161633475) (lf 9150611983537613340730) (lf 14161633475) (lf 14161633475)) (node (lf 15772459235) (lf 972862187813158932) (lf 15772459235) (lf 15772459235)) (lf 3342663))) (node (node (node (lf 13221601413) (lf 14228185172) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 1116987273641295912) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 1117018059967430756) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943823) (lf 6493974574551758274586) (lf 16040943823) (lf 16040943823))) (node (node (lf 3288473613) (lf 1117015862219309152) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 9150404810258172526636) (lf 12550824099) (lf 12550824099)) (node (lf 14430150867) (lf 6493992579054663139336) (lf 14430150867) (lf 14430150867)) (node (lf 3162371) (lf 7969786163542802956324) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 128654940913716) (lf 1286173) (lf 1286173)) (node (lf 136352328261812) (lf 8265006136212335362102) (lf 136352328261812) (lf 136352328261812)) (node (lf 190221619183642) (lf 6493974566855176880140) (lf 190221619183642) (lf 190221619183642)) (lf 3162411)) (node (node (lf 125906229436579) (lf 15301738596) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369609413) (lf 9150620994035402981440) (lf 15369609413) (lf 15369609413)) (node (lf 15369789605) (lf 891802890870751252) (lf 15369789605) (lf 15369789605)) (lf 3539285))) (node (node (node (lf 1188972292932182022) (lf 85771235426332) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 4228259887) (lf 963872580610506792) (lf 4228259887) (lf 4228259887)) (node (lf 121509793800333) (lf 630578715964833800) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007251) (lf 7305658335394219212826) (lf 2007251) (lf 2007251))) (node (node (lf 14027071633) (lf 100066027552796) (lf 14027071633) (lf 14027071633)) (node (lf 31339772796951) (lf 8265105209906579554348) (lf 31339772796951) (lf 31339772796951)) (node (lf 1531272257522515988) (lf 6789194527430081380360) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3326217) (lf 7453277330577507614758) (lf 3326217) (lf 3326217))) (node (node (lf 120957017759884) (lf 117660227125306) (lf 120957017759884) (lf 120957017759884)) (node (lf 34638576148511) (lf 1008906379606097974) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101304989) (lf 7453232280287582666764) (lf 15101304989) (lf 15101304989)) (lf 3391797)) (node (node (lf 100617059360931) (lf 6641602571436743295004) (lf 100617059360931) (lf 100617059360931)) (node (lf 12027736550504854511622) (lf 9150639015030982262860) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16577781927) (lf 909823886718533652) (lf 16577781927) (lf 16577781927)) (lf 3391845)))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 9150422815860589019164) (lf 1400875) (lf 1400875)) (node (lf 14027366537) (lf 8412724221582542372950) (lf 14027366537) (lf 14027366537)) (node (lf 1630361895557480490) (lf 6125057705276382412822) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112710479093893) (lf 1116987274916986924) (lf 112710479093893) (lf 112710479093893)) (node (lf 62126769446957) (lf 116555749425192) (lf 62126769446957) (lf 62126769446957)) (node (lf 1695947) (lf 5682272789415183171592) (lf 1695947) (lf 1695947)) (node (lf 2040055) (lf 7969732118148251156512) (lf 2040055) (lf 2040055))) (node (node (lf 47832447049751) (lf 15033172008) (lf 47832447049751) (lf 47832447049751)) (node (lf 100617327796375) (lf 837768494254080052) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430134423) (lf 747674506507747340) (lf 14430134423) (lf 14430134423)) (node (lf 3277079) (lf 909820588183765034) (lf 3277079) (lf 3277079))) (node (node (lf 1008911880453062800) (lf 126457528238156) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115221553312) (lf 8043744288718243676218) (lf 106115221553312) (lf 106115221553312)) (node (lf 15101272273) (lf 738672804676943892) (lf 15101272273) (lf 15101272273)) (lf 3350935))) (node (node (node (lf 1409359877) (lf 10470121500) (lf 1409359877) (lf 1409359877)) (node (lf 8633913990596238000266) (lf 8486529180390187106332) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129206509478091) (lf 1035947768579670106) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906480301) (lf 7305703369191469744150) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187975) (lf 116557561593940) (lf 1187975) (lf 1187975)) (node (lf 3691421747) (lf 6862999537914772619308) (lf 3691421747) (lf 3691421747)) (node (lf 15101206733) (lf 6493947543058389352456) (lf 15101206733) (lf 15101206733)) (node (lf 2007277) (lf 7969741127546529169444) (lf 2007277) (lf 2007277))) (node (node (lf 85231410240267290920763402) (lf 11543642156) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 66524279119913) (lf 9150593965840568942644) (lf 66524279119913) (lf 66524279119913)) (node (lf 14564384981) (lf 6051225687487578062860) (lf 14564384981) (lf 14564384981)) (node (lf 3326241) (lf 7453367412465659838520) (lf 3326241) (lf 3326241))) (node (node (lf 29139809902627) (lf 136353804124246) (lf 29139809902627) (lf 29139809902627)) (node (lf 46734412128323) (lf 1116994970223247418) (lf 46734412128323) (lf 46734412128323)) (node (lf 15504007363) (lf 828750296124751892) (lf 15504007363) (lf 15504007363)) (lf 3457357))) (node (node (node (lf 188423) (lf 14630871130) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 963869282075574312) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 1117021358502314090) (lf 114912724082885) (lf 114912724082885)) (node (lf 1076488969238724782) (lf 7305631313796454940698) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5435957257) (lf 1117018061242564708) (lf 5435957257) (lf 5435957257)) (node (lf 31339638464533) (lf 8412553061706957799468) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698602707) (lf 7453223270889304653832) (lf 14698602707) (lf 14698602707)) (node (lf 3252619) (lf 972867685371592740) (lf 3252619) (lf 3252619))) (node (node (lf 18143888187405) (lf 105565330604086) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414164371814629402) (lf 9150503894947532996662) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853195) (lf 7305631306099873546252) (lf 14832853195) (lf 14832853195)) (lf 3309867)) (node (node (lf 125906229436549) (lf 15704391786) (lf 125906229436549) (lf 125906229436549)) (node (lf 15369543813) (lf 9150539935839179931724) (lf 15369543813) (lf 15369543813)) (node (lf 9003074083391570215076) (lf 765703198936973332) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211609))) (node (node (node (lf 352267) (lf 1116978478823964700) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 1053944574500093992) (lf 7449468971) (lf 7449468971)) (node (lf 8707800064226900869260) (lf 6272523563778688778248) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023603) (lf 6494019610548032061466) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 117658213859356) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508503) (lf 981879284283686956) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269854716114) (lf 7674638242969750470664) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3260685) (lf 7231952430489609371686) (lf 3260685) (lf 3260685))) (node (node (lf 2080595991) (lf 128655343566906) (lf 2080595991) (lf 2080595991)) (node (lf 11732417495893667069982) (lf 1035927977370370102) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 8265136760400524181660) (lf 7453250294686092181516) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3522869)) (node (node (lf 1035927981061849222) (lf 774704905331245084) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503777987) (lf 981901274516242516) (lf 15503777987) (lf 15503777987)) (node (lf 127008828350631) (lf 936849882931986452) (lf 127008828350631) (lf 127008828350631)) (lf 3539301))))) (node (node (node (node (node (lf 155653) (lf 3391851) (lf 155653) (lf 155653)) (node (lf 22542605918217) (lf 8486313007608072929308) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027382981) (lf 9150611997831264501844) (lf 14027382981) (lf 14027382981)) (node (lf 9076870067985174806694) (lf 936856480001851412) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1663115) (lf 112159514787880) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 1026926274868150312) (lf 11879702695) (lf 11879702695)) (node (lf 5436465227) (lf 7969624018563054534664) (lf 5436465227) (lf 5436465227)) (node (lf 2040053) (lf 7453313352777456877594) (lf 2040053) (lf 2040053))) (node (node (lf 14161207443) (lf 10469900316) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 1026915280557473836) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 909801896486092808) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244303) (lf 8781478932684030279718) (lf 3244303) (lf 3244303))) (node (node (lf 10625612834976808796176) (lf 117660629778496) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4362592313) (lf 8043699252721969889338) (lf 4362592313) (lf 4362592313)) (node (lf 1794263) (lf 7231952416195958210572) (lf 1794263) (lf 1794263)) (lf 3359035))) (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (node (lf 90068884532267569981440010) (lf 7896161312436369653788) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14564335753) (lf 9150611998930776129622) (lf 14564335753) (lf 14564335753)) (node (lf 129207851638955) (lf 7969732112650693017622) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7527046286980976582794) (lf 100064887177270) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 91882494582086001678942224) (lf 1117012562409111592) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1712209) (lf 6493929528659879837704) (lf 1712209) (lf 1712209)) (node (lf 2023639) (lf 7453250305681208459296) (lf 2023639) (lf 2023639))) (node (node (lf 118209782145171) (lf 16643981352) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107986675685179542) (lf 8486421107193269551156) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1777753) (lf 882782497342128140) (lf 1777753) (lf 1777753)) (node (lf 3244315) (lf 8781559999676346351658) (lf 3244315) (lf 3244315))) (node (node (lf 2886000675) (lf 125358553464916) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 9150566947541339553850) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 792718200033984532) (lf 1859683) (lf 1859683)) (lf 3260741))) (node (node (node (lf 4630618117) (lf 12214919222) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 1116978477548830748) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043708269824413548682) (lf 1035951067114553440) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856897103) (lf 7674674279463350894614) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1433735) (lf 119856096477274) (lf 1433735) (lf 1433735)) (node (lf 12282405043) (lf 8264952087519248678956) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 6051252706886319079432) (lf 1728595) (lf 1728595)) (node (lf 2015470) (lf 7969759141945038684196) (lf 2015470) (lf 2015470))) (node (node (lf 120409073885339) (lf 112162266251316) (lf 120409073885339) (lf 120409073885339)) (node (lf 136901614297269) (lf 7822257256844736544822) (lf 136901614297269) (lf 136901614297269)) (node (lf 136904298930389) (lf 7231817308207136849932) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227943) (lf 8781623057767711047736) (lf 3227943) (lf 3227943))) (node (node (lf 55528894308389) (lf 125359358771296) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953940561512599404548) (lf 8043744292016778559552) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876069) (lf 936836688792256532) (lf 1876069) (lf 1876069)) (lf 3293521))) (node (node (node (lf 1368199) (lf 15436144742) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907620) (lf 981884780365135912) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 112713566560397) (lf 134704670638100) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 6493992588950267789338) (lf 974899) (lf 974899))) (node (node (lf 10805715085) (lf 1117019160754192486) (lf 10805715085) (lf 10805715085)) (node (lf 1387139475112755220) (lf 9150449846254446313516) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 8043744303020015894674) (lf 7231871349203642138632) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3547567) (lf 7969930278730879074340) (lf 3547567) (lf 3547567))) (node (node (lf 121506840682651) (lf 125356540198966) (lf 121506840682651) (lf 121506840682651)) (node (lf 12550750362) (lf 8265105215404137693238) (lf 12550750362) (lf 12550750362)) (node (lf 990912328639266970) (lf 7231862344203410636812) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522861)) (node (node (lf 8412526040113556504708) (lf 864776894657396764) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 9150566957436944203852) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911075) (lf 891803990382395412) (lf 16040911075) (lf 16040911075)) (lf 3440987)))) (node (node (node (node (lf 155659) (lf 3162479) (lf 155659) (lf 155659)) (node (lf 31339370061861) (lf 7896026204447548293148) (lf 31339370061861) (lf 31339370061861)) (node (lf 1712327) (lf 9150639019429028773972) (lf 1712327) (lf 1712327)) (node (lf 2040037) (lf 6051225692985136201750) (lf 2040037) (lf 2040037))) (node (node (lf 81000833945388945089052676) (lf 126450682626059) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 1116998268757737512) (lf 16040452263) (lf 16040452263)) (node (lf 7449731147) (lf 738665108095533064) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 7674755346455666966554) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 12214255656) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104703966975552176150) (lf 8264961099116549947444) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564384979) (lf 7674755336560062316552) (lf 14564384979) (lf 14564384979)) (node (lf 3178773) (lf 7969903258232626429990) (lf 3178773) (lf 3178773))) (node (node (lf 106113677893777) (lf 126456722931776) (lf 106113677893777) (lf 106113677893777)) (node (lf 35737953509409) (lf 9150503897146556252218) (lf 35737953509409) (lf 35737953509409)) (node (lf 1843297) (lf 7674737324360576057356) (lf 1843297) (lf 1843297)) (lf 3506491))) (node (node (node (lf 1597579) (lf 3473785) (lf 1597579) (lf 1597579)) (node (lf 129204227498147) (lf 9150539909450900865052) (lf 129204227498147) (lf 129204227498147)) (node (lf 1663051) (lf 1117010363386036310) (lf 1663051) (lf 1663051)) (node (lf 1062978719843958954) (lf 747680005676646422) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 647185) (lf 1116994971498381370) (lf 647185) (lf 647185)) (node (lf 106114751766673) (lf 125351842578472) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192781) (lf 7305586267904576503816) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577650871) (lf 909815090625626144) (lf 16577650871) (lf 16577650871))) (node (node (lf 117659959222406) (lf 112161729380396) (lf 117659959222406) (lf 117659959222406)) (node (lf 31339772813353) (lf 8265105214304626065460) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526963769429) (lf 972854491231715340) (lf 66526963769429) (lf 66526963769429)) (node (lf 3375389) (lf 909823886718648368) (lf 3375389) (lf 3375389))) (node (node (lf 15235063971) (lf 136353669906516) (lf 15235063971) (lf 15235063971)) (node (lf 13624729795) (lf 8486529196882861523002) (lf 13624729795) (lf 13624729795)) (node (lf 6913024067) (lf 891797393312530452) (lf 6913024067) (lf 6913024067)) (lf 3227975))) (node (node (node (lf 11074084997) (lf 12886007872) (lf 11074084997) (lf 11074084997)) (node (lf 1351104630041640972) (lf 963864884028997672) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8634058124478159274122) (lf 1117015860944175200) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13503521126143398363182) (lf 7674755344256643710998) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1187857) (lf 123154362925152) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 8043600165833586163756) (lf 12550856883) (lf 12550856883)) (node (lf 6107619411) (lf 7674566185375712411656) (lf 6107619411) (lf 6107619411)) (node (lf 925793) (lf 7305703376888051138596) (lf 925793) (lf 925793))) (node (node (lf 981886983818403978) (lf 123157382692916) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1116998273120780468) (lf 8486340043499488362550) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1794139) (lf 7969687071156861091852) (lf 1794139) (lf 1794139)) (node (lf 3408169) (lf 1071967769371164734) (lf 3408169) (lf 3408169))) (node (node (lf 88255274378863047984037892) (lf 136354475212896) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747289283) (lf 1008911877164236864) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603336999258325028) (lf 792723697592205332) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424597))) (node (node (node (lf 1188959098322862084) (lf 1138800) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1433647) (lf 1116992771199516712) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 1103492970520854566) (lf 114912724033677) (lf 114912724033677)) (node (lf 1666396739890462770) (lf 6272640667264605274138) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879456905) (lf 136348770959472) (lf 11879456905) (lf 11879456905)) (node (lf 134152566751396) (lf 8412670155297269645356) (lf 134152566751396) (lf 134152566751396)) (node (lf 46734814781461) (lf 7969741112153366380552) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227913) (lf 6789194543922755797030) (lf 3227913) (lf 3227913))) (node (node (lf 120957017759898) (lf 136351656640566) (lf 120957017759898) (lf 120957017759898)) (node (lf 35738356244511) (lf 8412697182392592056374) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832853149) (lf 6272640659568023879692) (lf 14832853149) (lf 14832853149)) (lf 3309873)) (node (node (lf 88859811084653856798556166) (lf 1053928081825529884) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027664488512300269574) (lf 9150611993433217990732) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911047) (lf 792726996127137812) (lf 16040911047) (lf 16040911047)) (lf 3318163)))) (node (node (node (node (lf 548883) (lf 3342703) (lf 548883) (lf 548883)) (node (lf 10920724719606218145828) (lf 819740901605031964) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1630345) (lf 8634058128869695373398) (lf 1630345) (lf 1630345)) (node (lf 1630363545429098570) (lf 7453178242589612261398) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112710479126669) (lf 136348770959400) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737416605737) (lf 981901273039798312) (lf 35737416605737) (lf 35737416605737)) (node (lf 1712335) (lf 74770951602184) (lf 1712335) (lf 1712335)) (node (lf 7986798679) (lf 6493992592248802672672) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182981059645553156100) (lf 14227767336) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 101717107859607) (lf 7527109350565335220276) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 693631310173995020) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326229) (lf 7969786166841337839658) (lf 3326229) (lf 3326229))) (node (node (lf 105563922071696) (lf 116561923440716) (lf 105563922071696) (lf 105563922071696)) (node (lf 12953518240) (lf 8634031091878768312378) (lf 12953518240) (lf 12953518240)) (node (lf 15101305049) (lf 7969930265536739541004) (lf 15101305049) (lf 15101305049)) (lf 3244351))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 8486511165991677591580) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99740291179273090748661770) (lf 8634103167064992415834) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726061) (lf 7674593214670058078230) (lf 15906726061) (lf 15906726061))) (node (node (lf 647215) (lf 112159515082828) (lf 647215) (lf 647215)) (node (lf 105564995960976) (lf 1117021358502264872) (lf 105564995960976) (lf 105564995960976)) (node (lf 14027448525) (lf 5903651732698609958920) (lf 14027448525) (lf 14027448525)) (node (lf 16712130745) (lf 7231871364596804927524) (lf 16712130745) (lf 16712130745))) (node (node (lf 32437673615379) (lf 123156845821996) (lf 32437673615379) (lf 32437673615379)) (node (lf 66524279136297) (lf 9150566944242804670516) (lf 66524279136297) (lf 66524279136297)) (node (lf 1549304248956297302) (lf 7231799293808627335180) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3211553) (lf 909828284765159480) (lf 3211553) (lf 3211553))) (node (node (lf 12013887651) (lf 126458199326806) (lf 12013887651) (lf 12013887651)) (node (lf 15235375299) (lf 8634112156672061128762) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 738678302235164692) (lf 15369789635) (lf 15369789635)) (lf 3162443))) (node (node (node (lf 13221798021) (lf 14228217940) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577771) (lf 837768490630152232) (lf 130304007577771) (lf 130304007577771)) (node (lf 42336231399437) (lf 1053968764158951526) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943791) (lf 6789122479731647971354) (lf 16040943791) (lf 16040943791))) (node (node (lf 5435957261) (lf 1035953265466703883) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 7084387488397454164012) (lf 12550824083) (lf 12550824083)) (node (lf 14698586323) (lf 6789140484234552836104) (lf 14698586323) (lf 14698586323)) (node (lf 3187075) (lf 7453313358275015016484) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236565) (lf 12080513076) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 864791191529979958) (lf 1531963) (lf 1531963)) (node (lf 190221619118106) (lf 6789122472035066576908) (lf 190221619118106) (lf 190221619118106)) (lf 3195179)) (node (node (lf 99517413499013) (lf 136354743648356) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758931077) (lf 9150639008433912496192) (lf 13758931077) (lf 13758931077)) (node (lf 15906676933) (lf 909817289648668692) (lf 15906676933) (lf 15906676933)) (lf 3359063))) (node (node (node (lf 79174032212100) (lf 918820095219302428) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449485359) (lf 981886979388424232) (lf 7449485359) (lf 7449485359)) (node (lf 130305886822541) (lf 5682227753418909384712) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007219) (lf 7453232287984164061210) (lf 2007219) (lf 2007219))) (node (node (lf 14027202705) (lf 105563585773596) (lf 14027202705) (lf 14027202705)) (node (lf 34638441930791) (lf 963864885774172204) (lf 34638441930791) (lf 34638441930791)) (node (lf 1531270608053633044) (lf 7231916385199915925512) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178765) (lf 7674638259462424887334) (lf 3178765) (lf 3178765))) (node (node (lf 2214846491) (lf 123157785346106) (lf 2214846491) (lf 2214846491)) (node (lf 96111964126363120197550110) (lf 9150593966940080570422) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832804045) (lf 7674593209172499939340) (lf 14832804045) (lf 14832804045)) (lf 3424565)) (node (node (lf 127005875298467) (lf 7527046286976412385308) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821735768159698950) (lf 1117004865827897420) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 936845484885409812) (lf 15503777959) (lf 15503777959)) (lf 3424613)))) (node (node (node (node (lf 1204357) (lf 3424627) (lf 1204357) (lf 1204357)) (node (lf 58827831877675) (lf 7527136358968959959068) (lf 58827831877675) (lf 58827831877675)) (node (lf 1777861) (lf 8634085150467459645526) (lf 1777861) (lf 1777861)) (node (lf 131407546245323) (lf 6493992586751244533782) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 112711552966797) (lf 98965375549492) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416572945) (lf 1117009263874179112) (lf 35737416572945) (lf 35737416572945)) (node (lf 16040714443) (lf 5903633718300100444168) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 6494001599448057430048) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256632915856606773254) (lf 15301640232) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135801968320663) (lf 8265006135112823734324) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577650887) (lf 765688905285664780) (lf 16577650887) (lf 16577650887)) (node (lf 3293463) (lf 7453367404769078444074) (lf 3293463) (lf 3293463))) (node (node (lf 123158188531856) (lf 13691125836) (lf 123158188531856) (lf 123158188531856)) (node (lf 1597507) (lf 8634040099078023069754) (lf 1597507) (lf 1597507)) (node (lf 15101272225) (lf 747680004065902612) (lf 15101272225) (lf 15101272225)) (lf 3547567))) (node (node (node (lf 2483101701) (lf 1105960) (lf 2483101701) (lf 2483101701)) (node (lf 8633913991695749628042) (lf 1026906484464451612) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410282221763) (lf 9150639022727563657306) (lf 120410282221763) (lf 120410282221763)) (node (lf 1067481769849749676) (lf 7453277321781414592534) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1433745) (lf 1117009265149542484) (lf 1433745) (lf 1433745)) (node (lf 3959857203) (lf 7084360466799689891884) (lf 3959857203) (lf 3959857203)) (node (lf 14027432081) (lf 693629113566707720) (lf 14027432081) (lf 14027432081)) (node (lf 2007261) (lf 6494019616045590200356) (lf 2007261) (lf 2007261))) (node (node (lf 85232590831888008332066826) (lf 136350985551916) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 66524816023593) (lf 1026919678603984948) (lf 66524816023593) (lf 66524816023593)) (node (lf 136903762043093) (lf 6125012663782550487052) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227941) (lf 7969885253729721565240) (lf 3227941) (lf 3227941))) (node (node (lf 55528088969251) (lf 123159932829786) (lf 55528088969251) (lf 55528088969251)) (node (lf 55531042021443) (lf 9150503900445091135552) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007331) (lf 87965091233812) (lf 15504007331) (lf 15504007331)) (lf 3490125))) (node (node (node (lf 319495) (lf 15033491552) (lf 319495) (lf 319495)) (node (lf 130304007577765) (lf 981883680853491752) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301387) (lf 1103492968507588616) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584211025) (lf 7453205266386399789082) (lf 7584211025) (lf 7584211025))) (node (node (lf 3288604689) (lf 1053968763756265483) (lf 3288604689) (lf 3288604689)) (node (lf 1387139475112869924) (lf 8633913990591875072044) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14430134467) (lf 7674584199774221926408) (lf 14430134467) (lf 14430134467)) (node (lf 3260675) (lf 7305793448880598712356) (lf 3260675) (lf 3260675))) (node (node (lf 1279039888305635348) (lf 112162400469046) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1414162721943142426) (lf 8265096208204882935862) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853147) (lf 7453205258689818394636) (lf 14832853147) (lf 14832853147)) (lf 3326251)) (node (node (lf 810742502000967812) (lf 136355146301546) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125908377247941) (lf 963882477960216652) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 792724797103849492) (lf 1892455) (lf 1892455)) (lf 3277145))) (node (node (node (lf 614411) (lf 98965106622504) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 102262098051112) (lf 4228243495) (lf 4228243495)) (node (lf 8707854109071898132620) (lf 6493884492663606050824) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859795) (lf 6789167515727921758234) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 123155772080156) (lf 1812111379) (lf 1812111379)) (node (lf 34638307680295) (lf 9150566939844758159404) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098997070630109380) (lf 7969786148149640167432) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3293453) (lf 7305739406784581795878) (lf 3293453) (lf 3293453))) (node (node (lf 4228112411) (lf 12483166266) (lf 4228112411) (lf 4228112411)) (node (lf 11732412989545260630046) (lf 9150620988537844842550) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101288663) (lf 7969759128750899150860) (lf 15101288663) (lf 15101288663)) (lf 3359031)) (node (node (lf 1035927981531652230) (lf 9150359765465805717532) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14430101703) (lf 9150566961834990714964) (lf 14430101703) (lf 14430101703)) (node (lf 135805726941383) (lf 972878680487821332) (lf 135805726941383) (lf 135805726941383)) (lf 3359079))))) (node (node (node (node (node (lf 286725) (lf 3441003) (lf 286725) (lf 286725)) (node (lf 31339370061863) (lf 810733702350274588) (lf 31339370061863) (lf 31339370061863)) (node (lf 1630405) (lf 1035944470044786772) (lf 1630405) (lf 1630405)) (node (lf 16711999717) (lf 936859778536783892) (lf 16711999717) (lf 16711999717))) (node (node (lf 1155085) (lf 117656804573224) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 1035933474257109032) (lf 16040468655) (lf 16040468655)) (node (lf 5436465223) (lf 675614712372822024) (lf 5436465223) (lf 5436465223)) (node (lf 2007269) (lf 7969822186842263846938) (lf 2007269) (lf 2007269))) (node (node (lf 12013756563) (lf 136349911810076) (lf 12013756563) (lf 12013756563)) (node (lf 93694038668630720082395158) (lf 9150638997438796218412) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 47834326425623) (lf 7453367386077380771848) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260687) (lf 909818389160509478) (lf 3260687) (lf 3260687))) (node (node (lf 10625756950164884652048) (lf 119859653066816) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 35738356162593) (lf 8486421110491804434490) (lf 35738356162593) (lf 35738356162593)) (node (lf 1794255) (lf 7453313345080875483148) (lf 1794255) (lf 1794255)) (lf 3391803))) (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (node (lf 102816082665643) (lf 8043735265026314502172) (lf 102816082665643) (lf 102816082665643)) (node (lf 1712265) (lf 1035945569556414550) (lf 1712265) (lf 1712265)) (node (lf 1071986469458690250) (lf 6272640665065582018582) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 7527046286980775231620) (lf 1116992772475125814) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91882494649641645491191824) (lf 1026943867054456872) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53331750412365) (lf 6789077433839769534472) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023607) (lf 7453277327278972731424) (lf 2023607) (lf 2023607))) (node (node (lf 100065692762246) (lf 98967589650476) (lf 100065692762246) (lf 100065692762246)) (node (lf 1107986125593821334) (lf 918833287546896436) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287348821) (lf 891789696731086860) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277083) (lf 7453313364872084783152) (lf 3277083) (lf 3277083))) (node (node (lf 11208532131) (lf 126458065109076) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 8634085135074296856634) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 828746997589819412) (lf 6913040483) (lf 6913040483)) (lf 3342661))) (node (node (node (lf 2483200005) (lf 12214951990) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 837764092583575592) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634004080183119200394) (lf 9150621011627589025888) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856897071) (lf 909809593067487254) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1695879) (lf 1117012563684425818) (lf 1695879) (lf 1695879)) (node (lf 12550840499) (lf 810742498443296812) (lf 12550840499) (lf 12550840499)) (node (lf 5839167571) (lf 6125039683181291503624) (lf 5839167571) (lf 5839167571)) (node (lf 991345) (lf 6789194542823244169252) (lf 991345) (lf 991345))) (node (node (lf 120409073868947) (lf 116560312827956) (lf 120409073868947) (lf 120409073868947)) (node (lf 136902151184567) (lf 7896044233139708969014) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711885013) (lf 7305604284502109274124) (lf 16711885013) (lf 16711885013)) (node (lf 3260711) (lf 909834881834975294) (lf 3260711) (lf 3260711))) (node (node (lf 55528088969221) (lf 126458870415456) (lf 55528088969221) (lf 55528088969221)) (node (lf 13758931139) (lf 963875880890449984) (lf 13758931139) (lf 13758931139)) (node (lf 55531981545509) (lf 972865486348091412) (lf 55531981545509) (lf 55531981545509)) (lf 3342673))) (node (node (node (lf 1630343) (lf 15436177510) (lf 1630343) (lf 1630343)) (node (lf 1062946280693907596) (lf 1008906378532012072) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121509793849485) (lf 1103492969715548186) (lf 121509793849485) (lf 121509793849485)) (node (lf 811091) (lf 7231862351899992031258) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 128652189499498) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740197) (lf 918828889500385324) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 7305658325498614562824) (lf 1744981) (lf 1744981)) (node (lf 3383707) (lf 6789167522324991524902) (lf 3383707) (lf 3383707))) (node (node (lf 121506572230797) (lf 126456051843126) (lf 121506572230797) (lf 121506572230797)) (node (lf 102816283967642) (lf 8486466144289054965814) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101305051) (lf 7453223273088327909388) (lf 15101305051) (lf 15101305051)) (lf 3178801)) (node (node (lf 1026919682631049348) (lf 918820090991149084) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1630279) (lf 1008918474234003532) (lf 1630279) (lf 1630279)) (node (lf 15504007367) (lf 909818389160312852) (lf 15504007367) (lf 15504007367)) (lf 3473755)))) (node (node (node (node (lf 286731) (lf 3244399) (lf 286731) (lf 286731)) (node (lf 26940786647049) (lf 8264961085922410414108) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027382921) (lf 1117009263874408532) (lf 14027382921) (lf 14027382921)) (node (lf 16644882660) (lf 6125012669280108625942) (lf 16644882660) (lf 16644882660))) (node (node (lf 81000834017446539126980612) (lf 126453166161960) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071953480082866342) (lf 112157702848552) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 7449731143) (lf 747672307484491784) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 7969903251635556663322) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182836931262867980292) (lf 12482723880) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93696104730989123407757334) (lf 8412535051706494795828) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 7969903241739952013320) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195157) (lf 7969930279830390702118) (lf 3195157) (lf 3195157))) (node (node (lf 123705863938193) (lf 128655746220096) (lf 123705863938193) (lf 123705863938193)) (node (lf 4362477601) (lf 7896161328929044070458) (lf 4362477601) (lf 4362477601)) (node (lf 53332287299617) (lf 7969885229540465754124) (lf 53332287299617) (lf 53332287299617)) (lf 3522875))) (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 129205167038635) (lf 8043744272225569259548) (lf 129205167038635) (lf 129205167038635)) (node (lf 58829174317131) (lf 1008926170815397978) (lf 58829174317131) (lf 58829174317131)) (node (lf 1071985919098699946) (lf 7231871356900223533078) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 253963) (lf 918839882200645639) (lf 253963) (lf 253963)) (node (lf 864788446912544912) (lf 126451354222632) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12396644407632502292496) (lf 7453160220494521352200) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2039929) (lf 7674755349754201849888) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 116559775957036) (lf 1269787) (lf 1269787)) (node (lf 66524279136309) (lf 963869283820683316) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900407449987498068) (lf 1071933684510261260) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3440925) (lf 7453376415266868084784) (lf 3440925) (lf 3440925))) (node (node (lf 11476983971) (lf 119861129461846) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 8634103149472806371386) (lf 14161600707) (lf 14161600707)) (node (lf 6913024035) (lf 909811792090447892) (lf 6913024035) (lf 6913024035)) (lf 3260743))) (node (node (node (lf 13221568645) (lf 12886040640) (lf 13221568645) (lf 13221568645)) (node (lf 1351106279510409228) (lf 1008900880973791272) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1679437) (lf 1053967664647323748) (lf 1679437) (lf 1679437)) (node (lf 13503516619794991923246) (lf 6051252716781923729434) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1140957193) (lf 123152819290123) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 8412535047308448284716) (lf 12282388643) (lf 12282388643)) (node (lf 6107586627) (lf 6125057697579801018376) (lf 6107586627) (lf 6107586627)) (node (lf 925761) (lf 7453277329477995986980) (lf 925761) (lf 925761))) (node (node (lf 8043618171440365453450) (lf 125356405981236) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 136351858475188) (lf 837769593765707830) (lf 136351858475188) (lf 136351858475188)) (node (lf 50033349713947) (lf 6051252709085342334988) (lf 50033349713947) (lf 50033349713947)) (node (lf 3457321) (lf 8781560015069509140550) (lf 3457321) (lf 3457321))) (node (node (lf 99517413499043) (lf 126459138850916) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377182403) (lf 9150593972437638709312) (lf 125908377182403) (lf 125908377182403)) (node (lf 195719848296484) (lf 90164114522132) (lf 195719848296484) (lf 195719848296484)) (lf 3473749))) (node (node (node (lf 9740061023700435124228) (lf 16644104312) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288719403) (lf 918836583665713192) (lf 3288719403) (lf 3288719403)) (node (lf 121510062301325) (lf 1103492970789290026) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023669) (lf 6789149501329412243482) (lf 2023669) (lf 2023669))) (node (node (lf 14026940553) (lf 10469310492) (lf 14026940553) (lf 14026940553)) (node (lf 134152768102564) (lf 954857686519414828) (lf 134152768102564) (lf 134152768102564)) (node (lf 48933972254741) (lf 6494019600652427411464) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260681) (lf 7231916401692590342182) (lf 3260681) (lf 3260681))) (node (node (lf 990879889489084556) (lf 105565599039546) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738356211759) (lf 981884781841825846) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305045) (lf 6789149493632830849036) (lf 15101305045) (lf 15101305045)) (lf 3326257)) (node (node (lf 88859811120685952419553286) (lf 85769423487004) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12027736546106338197510) (lf 1035940071998275660) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911015) (lf 909820588183601172) (lf 16040911015) (lf 16040911015)) (lf 3514795)))) (node (node (node (node (lf 548899) (lf 3482023) (lf 548899) (lf 548899)) (node (lf 10920724715757726105608) (lf 9150404801462079504412) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14564335813) (lf 981902374027870294) (lf 14564335813) (lf 14564335813)) (node (lf 1630363545429098538) (lf 6125039690877872898070) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 112711552868493) (lf 1035922479140667403) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055115281) (lf 1008922871206674472) (lf 26941055115281) (lf 26941055115281)) (node (lf 16040730831) (lf 909801896485748744) (lf 16040730831) (lf 16040730831)) (node (lf 7986798647) (lf 7453223284083444187168) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 14362001448) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 8043618184630142189620) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415255) (lf 720652908340871180) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162391) (lf 7453313361573549899818) (lf 3162391) (lf 3162391))) (node (node (lf 123156108116112) (lf 117661435084876) (lf 123156108116112) (lf 123156108116112)) (node (lf 12953452704) (lf 954865383100809274) (lf 12953452704) (lf 12953452704)) (node (lf 15101305041) (lf 8781623033578455236620) (lf 15101305041) (lf 15101305041)) (lf 3277119))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 8633859947400709554314) (lf 1008892085954936860) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99740291233317385788735498) (lf 1026940569324912730) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676941) (lf 8781397859094644441110) (lf 15906676941) (lf 15906676941))) (node (node (lf 81605370723245044590002182) (lf 1117004867103031372) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105564995944592) (lf 136347495825448) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085573325) (lf 6051225685288554807304) (lf 123709085573325) (lf 123709085573325)) (node (lf 16711884985) (lf 7305658340891777351716) (lf 16711884985) (lf 16711884985))) (node (node (lf 50031738740763) (lf 125355869110316) (lf 50031738740763) (lf 50031738740763)) (node (lf 35737953542185) (lf 8412724202890844700724) (lf 35737953542185) (lf 35737953542185)) (node (lf 1549304248956297300) (lf 7453160222693544607756) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3244321) (lf 936849882932035640) (lf 3244321) (lf 3244321))) (node (node (lf 15235113123) (lf 128657222615126) (lf 15235113123) (lf 15235113123)) (node (lf 8338874188302428700867) (lf 1053944574903140410) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789603) (lf 747685501624123412) (lf 15369789603) (lf 15369789603)) (lf 3195211))) (node (node (node (lf 882795696314450053) (lf 14362402902) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 95119232770189) (lf 864790088797028392) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 9150639029324633423974) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 720660606935629850) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731785) (lf 1053967666459263076) (lf 2214731785) (lf 2214731785)) (node (lf 6863008549520194945170) (lf 7822257251347178405932) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916739) (lf 7231862342004387381256) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 7969822192339821985828) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236557) (lf 136351522422836) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576050203) (lf 9150449851752004452406) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558295504352788506) (lf 720652910354235404) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244331)) (node (node (lf 125906229502117) (lf 15435956326) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369674949) (lf 1116998268758130752) (lf 15369674949) (lf 15369674949)) (node (lf 15906676901) (lf 936838887815544852) (lf 15906676901) (lf 15906676901)) (lf 3424599))) (node (node (node (lf 106507) (lf 981870490002604060) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 1026922976333217832) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898132676) (lf 5903588682303826657288) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023651) (lf 7674593216869081333786) (lf 2023651) (lf 2023651))) (node (node (lf 7674638256168252833928) (lf 112160655638556) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638441930775) (lf 8265123224305089069100) (lf 34638441930775) (lf 34638441930775)) (node (lf 1531272257522401300) (lf 7305703361494888349704) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195149) (lf 7969786164642314584102) (lf 3195149) (lf 3195149))) (node (node (lf 2214846487) (lf 125356808634426) (lf 2214846487) (lf 2214846487)) (node (lf 11732417495893935570974) (lf 1026920778115612726) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 14832803997) (lf 7969741114352389636108) (lf 14832803997) (lf 14832803997)) (lf 3473717)) (node (node (lf 819750800901554310) (lf 7822194192156302082076) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893165251) (lf 963886876006727764) (lf 13893165251) (lf 13893165251)) (node (lf 131407143526599) (lf 972874282441244692) (lf 131407143526599) (lf 131407143526599)) (lf 3457381)))) (node (node (node (node (lf 1335429) (lf 3506547) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 9150449837458353291292) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14564237449) (lf 1008923971792142422) (lf 14564237449) (lf 14564237449)) (node (lf 131407411962059) (lf 7231862349700968775702) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 6346382602072256233604) (lf 1116991671687872519) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62126769446953) (lf 981902372551442472) (lf 62126769446953) (lf 62126769446953)) (node (lf 1695943) (lf 6051207670890045292552) (lf 1695943) (lf 1695943)) (node (lf 16712130775) (lf 6789149504627947126816) (lf 16712130775) (lf 16712130775))) (node (node (lf 10256777031044682629126) (lf 15435874344) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 828762948696850582) (lf 8412580087702768582708) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14430036119) (lf 792710503452540940) (lf 14430036119) (lf 14430036119)) (node (lf 3326231) (lf 7453376411968333201450) (lf 3326231) (lf 3326231))) (node (node (lf 1335331) (lf 136353133035596) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 963872582355566650) (lf 4765294659) (lf 4765294659)) (node (lf 15101206689) (lf 909809593067159572) (lf 15101206689) (lf 15101206689)) (lf 3178821))) (node (node (node (lf 4630585349) (lf 1138728) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 9150611967044938924060) (lf 1417261) (lf 1417261)) (node (lf 129206375243971) (lf 1117012562409291866) (lf 129206375243971) (lf 129206375243971)) (node (lf 1957999) (lf 7231952421693516349462) (lf 1957999) (lf 1957999))) (node (node (lf 1695889) (lf 117656804786262) (lf 1695889) (lf 1695889)) (node (lf 3557187619) (lf 7527082324569524437036) (lf 3557187619) (lf 3557187619)) (node (lf 123709085556881) (lf 7231817306008113594376) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941725) (lf 7231889378995314442276) (lf 1941725) (lf 1941725))) (node (node (lf 85232590957989897410068490) (lf 100067638165556) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11511056563710617616424) (lf 9150639001836842729524) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 15101272279) (lf 6272586616372495335436) (lf 15101272279) (lf 15101272279)) (node (lf 3309861) (lf 7674755362948341383224) (lf 3309861) (lf 3309861))) (node (node (lf 55528894275619) (lf 125358956118106) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042086981) (lf 7896161332227578953792) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442819) (lf 882793492458504212) (lf 15772442819) (lf 15772442819)) (lf 3178833))) (node (node (node (lf 581639) (lf 15033524320) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 1008905279020367912) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 134699569807372) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856716849) (lf 7674566195271317061658) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436088337) (lf 126451354222603) (lf 5436088337) (lf 5436088337)) (node (lf 1387139475112869908) (lf 837764096207568940) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14430134419) (lf 7969732104954111623176) (lf 14430134419) (lf 14430134419)) (node (lf 3293443) (lf 7969876235535350530084) (lf 3293443) (lf 3293443))) (node (node (lf 1279038238836817932) (lf 116560447045686) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 102816351084699) (lf 954863184077553718) (lf 102816351084699) (lf 102816351084699)) (node (lf 14698569931) (lf 7674566187574735667212) (lf 14698569931) (lf 14698569931)) (lf 3375405)) (node (node (lf 1026919682631049378) (lf 16643981424) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111747289221) (lf 9150548943038434689100) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808136231) (lf 828753594659684372) (lf 61029808136231) (lf 61029808136231)) (lf 3342681))) (node (node (node (lf 1155211) (lf 100064618266664) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 1116994970222805032) (lf 7449468967) (lf 7449468967)) (node (lf 8707854107422429315212) (lf 7231754255613330292744) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859763) (lf 7453250302382673575962) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 125354795368476) (lf 1812127763) (lf 1812127763)) (node (lf 30239992635415) (lf 8412724198492798189612) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653364932) (lf 7453313342881852227592) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3326221) (lf 7453313359374526644262) (lf 3326221) (lf 3326221))) (node (node (lf 4228112407) (lf 136351925076026) (lf 4228112407) (lf 4228112407)) (node (lf 1581121) (lf 9150639002936354357302) (lf 1581121) (lf 1581121)) (node (lf 1843419) (lf 7453277316283856453644) (lf 1843419) (lf 1843419)) (lf 3408183)) (node (node (lf 8486322024707295297670) (lf 6715425576528734748700) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503843527) (lf 1008922872280514644) (lf 15503843527) (lf 15503843527)) (node (lf 135805726941351) (lf 111055640969236) (lf 135805726941351) (lf 135805726941351)) (lf 3408231))))))
set_option maxRecDepth 524288 in
private def p34159 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20cc3db50e181060a0c0654449810a112241ac059016e1c0441886e900de001c41a50df8722065280fc05921bd1eb605b901f023d1c1605b87010e0a20c441186e90f5a437e036800907d91136042844ca1bb019414280caa0a301cc828818aa1ab05f403c90d4a1b702fc86cc0c90565435e1808ff6a1ab03fc1809048a1a70894009813aa18f431c22650d18072023a867c0bf05694336242805907460fba865c05907dd43263df84b0a18f009c06550c5a09e01ba385c70b016d430e02c811ea183184c21b50bf86d6061285ed04f0f8542ee38080b6906b079c0f6481b906a206c33650b9835209aa85bc8230e32423285ac059040a00f403550b386ae0dd2858d04f0ed542be7f18072a15b035c10482711fed42ae3688186a1530e1c1544ff780b240a43f6874903d6004c0038ff6a0530164378871d2051407680e81ee8f2f20443cb4ffb816e3fec0c550a7872241d2852c0ff02f601ec1ab8301027642348108724a003006405b90010dad428e3f6875aa00b020c80250a180c6144c094509f82fa01e484f47a390461e8a3d9c79b0f65427e1ba813b0f321fb43944fd39fa6418280cd019016d42760288257213706a40ee50998e0602da801c357016e400c09d4f75816e12bc7ba8700a12f00ec02c80d702aa01b482f810ea12b41440c2509380c6049a848c059019e022c036908fa09e1be2846c0ff0239087e1ab821e9fc301947f0508b80f6087a844c0f1072241ea3c3c8350f0d421e8108736a10b20443ac508381e20ad2840c7c70f361bfa83fc221011641f63ad87ed0df941ee14282b4a0f3039c12d82aea0ef01fc073825b207d41d612d82b6a0e7254c838c9a9021a240a837c28503ed41b610a906b8eee1d3e40b874e9fc30a147f047e3906a1f8a834d0210ead20a64158828a0cf1c2405b47cb906a1f2a832c2bd05bd3e7e3a98f9f054540f60d2903d1fcd418e0c88396a0c30af416e505f8e1e20cc375505d892e032a371c0e30dc53f2615e8fc8a0b7088482cc0b720021d5282bc8310ea541560d285df03e1414e4118744a0a31cdc827c8230dd9413602e904b8412402a824c05b016e407c0914fc985ba3f241ad4785906e1e12823c8330ded41163808753016e04dc11250438b963fb63368fed0fe14106074903f80a2027a815c07b00ba0694815903d84421d0c81dc8330ea9407680e8744873706441cd503980ba40aa81bc17502ae02dc04690198e0220c437a46e380fe012c04f46e18f6602dc371870a8dab1d043a486d50dc21ba43d89018a06b1c1405b5019a03201ba819c0b707de1c14818c8230f5940be3a0902aa05b1d243f687b0a05706940f6501b80b6406a36dc05b01b2084c05b87010e0a1b5436d86e90e3240a603580050239409e04582a30dee20cc3b4502580b60472811c0850922032a80dd01b016d40864118718a03f1c6480ec8230e09406e3838f9502391db6370876ca03300241f7501790621c5a80ac06b1fc702dc7f186e8a0272044393501186fe0612807c7a90e653fce7f98740a01b05ec08e500b807601aa804c8310e81401e4198722a00b06a411e47a990621ea2801c723200320cc3814fff8e66061a7fec185016e3fee7f18732829b02040a64ff981c601d238dc71b10221d1a7fbc11d00d63fd638b8ff390621ba27f8c7351fdf20cc3874fed906e20627c6c0851f193fae3708748900b20d44024fe981ce0aca0f3c749016e1b8438441df83be007c0f34151810205427f3c1a503d5054608081509fcb0a8c05b87671fc720c43804fe1834e07da7efc021006607727eec0eb00e93f6e04081508f031a241e8857509f11b9637287809f933f243c24fd98d1214f435c4fd7836206cc3414faf8af23eba7eac09509010576099815c9fa7209c3b9c8350ee53f4634582c505d53f3e3508685068e1ae27e6cf8f00693f2e34284d30a7a13ea3bec8370ef93f2641b87709f8f1324279481d903a19b23e6c82b0f993f1634d86c48dcf1b9c3f085509f871adc2d1478d8fd21fbc3c647c98f923f0641b87e09f7f06442d14fbd8aa61f5633687e510562072284c5090f9220dc3ea4fbb86c60d9416982369f731cbc3bac82b0ee93ede26685529f6b00bc01885c29f6715e404a818f02dd3ec60db828b046d3ebe0c6809502dd3eb614482369f5715d431b83dd08ed134626484d1078600643cf88310da53ea6319856b088211da7d3c4c709e13e9628f851902153e8e03080ed00e93dce1d68f729f43021424c83ad08993e7e41887669f3b127c28f858a8f2320c43c84f9b817e065a7ccc58b1f26148a000c009000a0004243850507da047c7cbc7af1f2b204438d45f18bce17c43414f938d4a162a7c8c0c3018e00d27c7c1ab035a1a0a7c6c49b08993e2e07581949f1315c423e4f87892a162a7c2c0eb032d3e0e0758f8180c201d27bfc57109013df631d86c09ef71a1434d86b89ef303c41c882b49eef12bc3d48f7590621efa7b9c085093211127b8c5a10d813dbe2cb86c09edb065c2cc86c09ed702141d3845b092211127b4c1db03a600d27b3c5790d8108e614582389ecb06bc11a47f3906a1fca7b1c63b1ec315c43604f5f8862155a7aec4b90982032a7adc10902953d667ac8bff0a52307a7acc52b0a5a2fda7abc4d709b200d27aac1af051207fa7a9c4cd0aa13d46199833d14d5) (ReplayFast.packedGroup 6 0x1d247408ef31e2601e40be835704fa0694112875b0fda1ca438b8d7f0ed3049c03c80f9027605646f94749823a09cc3a487691cfe01e436f8ea501ba0e1c38b8d7b02ae4234813c037009a3b041008247204d423603180759af63a9406e8e7f00f201746f7804100ea03bc20a84211e423c7c78e848708ae40da7eec63b04c91da602e827300c601ec0d286df0e2e42346a48e5d01a6090c0bc82210eaa20cc3818769016e3f741008e69009a01d407784151d1a121c74550b381a6090c0ab8ff8a11b09cc0d2909301f23e1c843d11d02ae05546944ff980f60d5c112875b0fda1bf47c3800501153f761398fdc9d533aa40aa8df89fbb03741c382a29f0f01ec0be8357225e04ea3a4c2731dd239d403d817d06ae1b7c75080dd0e2e35cc121815704461d6c3f686fd0e52439a391c07b0e721cd440888330eb21c8c86947178096018c7fc46df80c643da08ec717023a3c1c7968e891e36391c02e827100f205ec0d286df1d5a03748828d8b0486055c11087550eb620cc3f687030dfa02dc04580450e333d1c20d84091e96121c7a446dfa20e362c36f8709a2063b6236fc27100f2069412182210eb61fb437e80d30086022c0ac8dfe8953012c7ee411d823a3a047798f131c7a01e41ab827d034a08943ab88230e323cba08ec273220a423408e8e7f1c7235ec03c817d01fe0c0406984a91d82440c752838702ae05f47979087030912a6069805d03420804123804303d61d243a087ed10621c2436f86fd0e3a1d9c05b8019011e048c15283e909521d1678f840f1e410476139807b034a047470a8d3702fa0d5c0698243044a1d5c3aa875b104620cc3f6873d0e8a1da437e87291f0e42cc70c815721cf022c002813aa167090c06981a52206388410080430546072c1bf82d9069504760d2807b00ba09cc0bf830121ce42cc6a4824304421d5c4118719023a36ba859c30102fe069403d827306ae03fc11287550eb620cc3f687930e5242cc09d8387223b35740ac8dc2a1cf0c040d2807b00ba09cc8738d49048608843ab88230e8a3f9c1008f83009a39a2873c0eb060205fc0d2807b04e60d5c07f82250eaa1d6c41987ed0f261ca4859813b216f0dfc873508d84e63ba473a8e331ae601ec0be835701fe090c111875b0fda1ca409d904582b2379a817c63b08ed3e1e02e8273223a390c1038fe69e5f05f402e830121191cb62cf8f868e2f3cbc3968f071e5a3a2478d8d051c8e40bc6ff80ff02f603640d28079041209c402e803b209a1ba441886d30e2e1d048228019023e07b4241839d07d6140c7a48067080540be06c8209216e3ab489681551bfd100e02e807308061ba42ee8831205d44b607f817b00f2017409e872510461bb403950b781fe05ec06c81a500f209c485b82210eae208c376904d1bfd42de07280d900f201fc11f82411db237fc028904d013e1ba40a988310e4204f2396cf2f216e3bcc7748ce91cea38cc03d835702fa03fc896813f02761cb43f0d1311d411cb60a980d900b209cc043818101ca40fc3ab88230dda1c6408f84cd0aa21f8441b872d00da00ec0b0503f80f601fc1128223034608fc81f8eb8a25b03fc0be80d906ae01ec13987250e461c9c411883310221c4439a8759044a088c0cf8007034608fc75c912d1d420e1c0c2913182aa379a896c05100fe039404f8de702a6043c88cc2d903b942de13e90b70602385471e8caf1c7201e41ab81a5044a1d5c41186ed01b241346cf50b784fa42dc6608e811c2a03641049118a16f09f403c817d227205f413e91331e2540f62ce81969e5f44c4797903d1de63ba46748e751ae609cc03d835700b2036401c824304461d5c41186ed00d940f6180912d1c293cbe898903d226201e40be8f2f1de63ba46748e331ae609cc1ab80590486088c85b8756a26b16740cc4f2f82fa01e402e827d226a33e47898e3d1afe0d5c0d280ff019e00e411287570eaa208c41986d90e321d143818019024607c405b839d07d6140c2ee84831e5e44ee0338402a26b09f40be8079226a44e61ab81a5044a44de3aa88330f260df289ac27d02fa44ce71c8cf12253082489451319e0e3cb47448f1b1a0a362c02e827100f2069410480d90072090c8958220a07b39d46608e811a9239fc02e827d041201dc121903ca25f0894842d0850e4d44b603c805d04fa0c0471e8caf1c7234dc10480d906ae069401c8225225743143ab47998fda1e62894c0d91fed448e13e805d02fa42cc8918fe6a243081c890512782f60be47fb512584fa05f41ab8fe706fa448e3a288230f2944861058cf8a23f3c9c1048cfea23b446c71982f71dfd446e18082f51c8544660bf8ff68f731e6c3dc511790621c8208ec0fb0239445601883e4a227020487f5111834e443e14690ed80ca43b2886c03307c9442e2008522a0b341641124239810608e2884c58d03151c1e38380b6a20f012c7c15105809601847fc5103809a3e0a7d1c04d1f4544060258fa2a14b0174852449381ea124c06550ff81ea43f624a80caa1f7009400f8074a033406404750f7a1ee049a87cc063025243de00e8fdca1eb0a1c15a471390221c4a879c65f096143c61c38184a1df03a40b950ed8bde07e2875c07b209143a63d486e88dc3016403e86e12199439e0a98194a1cb206c3ff50c18746430280ed01d016d438e13b8fe68f6f)) (q (ReplayFast.packedGroup 6 0x9f486a481d80be415240cc0fd212d205e03b9090833703c40cd449380ce124a40ac1772185204e0bb90ac9023121c865480d80ee4342404c277205501ae02c806a80e30164038406d80b201b2039c05900e504ee03c813a83d701740f5408f80ee023a110c07b044104f603c813c827f01e409f43f180be0fc21f7c05f07dd022e03b808a886b01f421a43ed80be0fb21fac05f07e90fce02f83f283e301740f841ed80ba07b20f7c05d03dd048e02d8122823f016c08f412180b60482219c07d0865023603b808c844b01ec112443780fa10da111c07b0445200e415881c8faf20ac3eb47f590561fd236cc8230db11cf6411873c8e23208c38847ef906242ea369c8310da51ed6418880c8f3b20c43da478f8f3a1e3a3bdc79d0ef51d963ce87648ea31e743a847e98fde1fa23e8c7ef0fa11ef63f787bc8e631fbc3984801902e20223fec81710011eee40b87ba8fef205c3fb46dd906e1b723f6c83710051f7e41b87fc8f371e6c40a47dd8f361f7a3e3c79b0f8d1e9e3cd87a68f431fb4409473f8fda1cfa3c1c8110fb91dae40887828e73204439c46d790661b5a3b4c8330f4119b6410866c8eb7207c33646dd903219b200cc6dd00311b6636c80188daf1b5c00c46d38da6006237bc0d700b21bda3aac35702fa09e41ba475380b205d406c82090076055437b474980ba438a3a0c0ff00b64032390c17522551c66032906e8e2f1a7c7ec470f81063ec2381c0831f5911160428444814f01fc05340a380fe028a176c68b05d907de03281f6888f0214223444b810a112a0ffc06503fd07ee03281fa83f301940fc41fd80ca07f211ec083047908d60418234846f020c11b46b981063d9211dc083047513ee34484fa825b018c09640a180fe028204fc07f013d029603f80a48257018c095412980c604a22edc6870bb51406344850089fb1a2427e44f98d1213e227fc68909fd0bae34582ea85df1a2c17742e98d160ba20a7c6850d71052e0408f5a829302040a541278102052208ec081029d02de0328f5480df04740378f071e5a3a2478d805d04e201e40d281271d5a05d406e870f1b16090c0ab82210eaa1d6c41987ed0e061bf405b808b0072011438c8d048e1f3cb40938ead1d121c5c682838f871e37fa254cf9f04410e3e0ba838f21ed049e78d81a51d1201e479682711bfe049c6c580d3048601040ac907e824f37fc744828f1a0a3cb40728f1b18e2018c093802f003a3d8c0a981690076036403f80fd034a01e41388c71209a1ba4375883110661d4c3878221021e08fc12082d901463b6486281e4851f018c254406f823a018c3a4828f00de3a047798f131afe01e40be827d06ae0694112875b0fda1ca43b446f7a12a01aa376c273199642cc640406f80de39fc6bd8ee919e237bc0318127025a00bc00e86ed03423b040ac8ee919e2036403c803b01fa413437588330dee1c3c045810f0e0308fc88c46ed82b2082406c805d02fa01e401d80fd04e6413437486ed0dde20c441188110e021b4c39087410ed61f7405b813b03d60dac82582a880df09cc03d806f1b5e39d46608d49034a090c110875710461bb4636406f84e6018c0be8357225a049c139807b06ae0694112875710461bb402e80f91f0e44bc06c8209201634a401c806ea25f325c0ac8c80a25b01ec6b98de7048603f40ac8223210a04ea147c11d051e3a047798f1300f205f41ab827d034a08943ad87ed0e521c9c7538df3225701e407e815502751c9e0318127003a03e4081836916310a3e3a4811d0e4e39fc7748cf102fa0a3c752838721ee37ba828c58f20a144762df8034a1ef03640aa909520990d0631986c0851f03946378ee900fe018c093801d01f23d8c6f781530682036402e817d00f209cc82686e910621c0439080b70276120c1b580cb12d21954147434180c6049c6f7816902a6041407c812d0412036463780870a263c8c27d904d21ee1bbc17a881112b6257c3c18191068214b44b150f78076082406c805d02fa01e4139904d0dd21bac37686ef106220cc41188110e021b4c39087410e1e1dac3ee80b70276043c15182a92096068483090e7849a434e3bb8763902e1d8a825c50300ba00640f683eb1e3e145436686c70a6a3c8a393c7490e4e434c8259041998239746d7838702f2082406c81a500ba01ec139807f209a1ba4376883110461c043a987370ed602dc110818b030a42a411f82410956054c73490411d19412e873827300f606941ab82250eae208c376805d01fa3e1c0aa8ccb01b2412a873c27300f606941ab82250eaa20cc3c9817d1b860e1c1bc50d384e633a473a8ea101b205f41ab83871bce42360aa8c638e460612393c749023a318c3934fe780ba0bd48908fe698db03648264c63834a09cc0318127005e007407c810306d22c646d78c671ec605a4660803b041203640d280e500f609cc03f8c63044208fc12080a321a639a2631c05d22552c66072807f06ae3e1c0a980a1013e065c31d85710d821a2c344867118c618b48388b188e4f1d2408e8ce91cea018c0938de701f20074017835702fa31b4072807b04e601fc846820f1d723d8c0a9816902761c9c4088759044608fc05190d383c2431631b86c0a11b00ec07c801d06ae05f406c805918da01ec7b18153027643143924f6381ca01fc050809f1ec6065a3a4c11d00c6) (ReplayFast.packedGroup 6 0x41dc75c82111dfe039c86f419b81ce066c2d0c2b70b4244e28a2d1430dd201ac00280071065450e1ab8279222e415c8a08013044944664199141033e068c3928eb90e22014488c503fa07e088c6748de70076450c3748070a28739d407e8ee9222e3c1c8a0c35702fa04ea81fc06f04463ba473a81531e0e33a483b8eb9007a039c13c8357207e44fe3ab904f00e1088e73a910504451c061668366844735cc7748de71e0e056402080fd04f20d5c0be829d0276067c0d187250e523ae438890a3009a043c3808222a27b0974316867f035a16cc17581e2a273097c36051378b7218b23c0c53b09a61e02899c58f095d318e0ba8c62a2630e7c1f651258082449288cc10f04b64462896c0550bb20f92895d0470e6944961228074808f011c16d810ea24300e40ab86f6a23f428479150f785f21d02879c5b30c59438e38886f8a1ab1bbc37887390eda062c36682a8a1a3055464b50cba22e04f2855c0d121561bba789c2451e2543262e98682a18700e40678ea6a05b056407e8039019e069403c827700ba01ac37486eb2012415c3698fef0e9240e411082250d2e16b412283592059430622b808ca1571ce485550bb81de3e02859c59f033942b639990aba15606127d6c1551f5942a62c78186a13f0b9c0f15097823e1c6c0f84019823e3e5400c509581ca0652846c7ef0e161ba43d9908ca1233e3c0f04f639ec61d5a846c06b00120fb2842c1551ba941fe34286c0a0fb1fbc7ff506f8fde432282ac4ef022141463898018a09b147c89d4c6d98da0652825c5030bba44ea820c13b210a089281bcff30e911bb606c86eca05b043c0889061099640ae36e87708f271e4c3ab5027873e0fba80ecf710339406623880a2a023028c2bc816ca01b1d2438d8740a01706147fcc7371f63413c0364fad807605d403688190dde0b6439c901106953d9637387709ec7413c0394f5b82ea055401d86f69e5b03a423680a2864b068c01e83249e4f18d41334f138086068c753c08b20fa0882750c16b11dd12a603d8241034612a2740c1951c7b0674636c57302e12c6607981968ecf022c7d686f8875705a436043a987560ea4341473d80a2098423a80a28ddb197c24484b0871f1604096432584423eb43ab41cb84c21b0203ac1a305b608840e5873d0ead01be03782f11d4201d47968e811e2609e41ab817d034a44dc112429d82b20c9203ac38f1d420a743768f1b1af63a941c38e7f02ae05f403a8cf1041200e437b40759af63a941c38e7f02ae034c03c827100c2409c03a47538aee05ba376c29d1d4209c41c7806f05e206943a987590f2e1bb47448e5d070e05e41bd46ed9d4201bc17881a504e20e3c3a9875720a607ac10490a30dfa1d643cb829d0ece1bb468247678ece034c1218b191d5a055c045804508423d1a58cc0d30486421c7ad47679aba362c1c387548ea708843a982431a910a76750829d0ece08041048ec1220633c23b3c06f1d420a7473f838f1af60bc43b38f1b1af62c646784c5d9f6204a258cc38905e200e4069827102fa01ac374879106f51d9e07587671d8201347c0476781a609c402181a1048e07ac3a19009208e1d9c04582a302a60dfc7c5429d9d4209c41c7806f05e2069414e8d49048608843ab905303d608041048e692206330214ec1a504e21d4c3ab875920a61e5c0f5820104120a743848d04853b082410081a50eaa0dfc14a829d163232048978f5a96333e2c7c18153009a3d6c6b34793a0a61d223a9c22504420d5c1218d8a871f3a840379105071e3cb47408f1304f20d5c0d282250eb2404c3a98ea70e4237ca3a9ccf905e23c4c0d28f2d04f23a041ab82250eae414c0f582051d9e01447b28f270ea60c4c1b48df301fa2c623a9cf1306ae09e40d282250eae40843a08e3c871f4414750806f071e39fc78d8cf10f263a941c387531bdd1e4e63782f11bde1e4c0d08ec100a23d8c0a9803b01fa03641048f1b02fa09c40438c6d0dd21bac37891171fde1db409d813d0222043c26486e70ebe1dc48308381049a0a8a3c9c20904e207ac7f586f118da37ba1c7cea1220a01bc62e87931a0a3a241c78eac8f27069413882f11ff208246658cc1070e0d5c3aa822520761e4a7fcc1a504e20bc43a48743207608941ab90409f631ab41904c5d85e2317468282090e923fac3788c6d1bfd31760d2827105e231747d882012242082466d911f19820144189836916323f9e07e8c969f63069413887490e863fac81d86f1044a0d5c6608c6d1b5d317607281a51f6208041048cdb18ba3304657805101fe20cc0a9809f04c23db27d8c1a504e21d243a18feb207608941ab8cc11c2a03640bf9028864b03f4419431f863e19ec1924f9fa05a0fba750ce751e0e3ba4779835704f205f48968e751e0e3ba413c83571de601bc178910519d203647d88ea1070e3e7c6f34fb19bce39d41ab817d1fce054c13c80fd1f6204ec84f8729052a428c1114fe781ca09e40ca903f06fe3f663ac879706e93ec601d8e7501fa03640be835702a604ec3928fada09e01aa7cfc17521193e1e02c9050895309bc2544f6584fa3f9a7adc2791ff13d5603b90189aff017480e44d181a240da267c4cf09a120de07090f28dc3122c37046d580be1b52419c2791f0d20c602e9124843f01ec10f482b81b612ba411c2732151208603e90c0903f))) (q (q (ReplayFast.packedGroup 6 0x11c40bc817f1cba38540788e430dd2415c19282250442082c1b68373047e3a141c882af12b60a1c18c86c49c8735246c9c03900d911c6253811700de088c09a8d49007209dc0d284711cba390c05e806d0dd21bbc82b8739044208fc158837f1b260612721ce5d1a9200e413b81a500da1ba437790570e72088411f8d93026111c6744847104163a141c880f11a9209dc0d28f0721bd11c66a4803904ee06947b1806b044a1ba4804874905ea0dac74283bb1cba364c37b43bb8722244209ace8901ce04d40bc8e5d077608141058e69214e3a121ddc3250dd20eea192c277034a402482b874906e6089209ac0e71d1204d472e8325040a39a483b825b00a24042192c27721ae38540d2832507761ba4377900920ae1ce43a490bf04490c960738c6704ee01ec02e815320ee39a419290b5047e1ba4052809f20121fbc01090390bba390c746847108de1b02721c483090e413474541359d1204d4742820b05ea1d247f586f1077701ac01d8dae826b039c09a8205214e39a209ac39101ce3a2413b90d71c2a06746d7803b00d61ba4804874905e20e3a08bc4a7044601bc08b80e701e23ba409a8d8b07763ab2710c03908ae01b41f4d08f01190eee0ab8039215601b209ac277034a0d5c11287570eb2413c80983e8822f129c1118277034a01bc08b8205041604d40be8ee91db23cd41c890df214e054c7218d8a826b129c11181170416081413b81a500ba01bc09a8e211e6a362c7898ead1bfe055c861823f00723b6403d80fd1c8e0dfc0c290ad0e6e1cd43698711208e043c088808d05b20eec0ef85d91e8d3c4e1c88e471bfd3c1e0a98e429c8f0564721d0c3047e0ada710c06f0446129c08b8205041604d413b81a506ae08943ab8759209e404c71083e9a10e0fa2710c223034a01bc2538117040a082c09a897b0dcb0e4471e90de853b359c14e8dd4826b04d476c8f3507d741dc12d8051014615e4853816c826b09dc0d28357044a1d5c3ac904f202604d41f583e889970bc484943eb82a641dc8428e96826b04d40a983e9a2820c2e002806c826b41dc86f8ed4826306141bf82b6822f129c1118277034a01ec02e806f07d2045c1f5817d0616362c01c806b0dd21bac82b90471fde08941108131026a091404686d31db237fc227839d0222139c1dd912d1e8d0c2e0be8277034a01ec02e8291010e37fc07e803b00d61ba4375900920ae1b4c7f787492072089411085ad0d2e0d64098811109961b74336875f0dca0c2c023824e87d701bc11184a707d238841f544038c6618b21f5c06304ee069403d805d1bfe03f401d806b0dd240243f786d32072120c1ce83eb1e92147c2014e2184ee06941ab8f63044938660d2912305ea25ee6c3829d1bf10fa613b81a507d2391c1ab9145044a054c3ab904f216a01ac71080391e0d0fa613b912712f63fdc18080ff07d23b6470c90751b1640b46ff43e984ee3fdc18081a500f6017401e90b50dd2405c80487ef0da6047c81c8483073a140c1f485dd22763d2270cc37f04ee06947218e4706ae4514891822502a6446c3ab8391209e386485a91211c423c1e83b8d369c870dfc13b91271fee0c0479a83911d5a3d6c6ff4ccb803a3e02631d0171ffd1d7600d8f808e47390c1018e208e13160c06544a7844609dc0d2807b00ba01bc38480ed01ce03c407a8cc11a0a332c6408ee91a1a0d5c0ab8723208208948a18187000a40ec37a9099094e0232384c22304ee01bc3848e8919821d7472e91011a92318c6c9c15b1b5d1d7613b875d02a6441c6a48c639e263e8c734475d84ee06948838d491f163e8c1c88e691d0a0914101822105ea1e4a384c22304ee01bc3ae87091e0e364c6828ccb06ae0e2c6314d9384ee3c4c6c98fa31db1364e13b8f131b253c1e04390868e1306946b987091a0a0a7464b4eaf850e0aba384c2771e26364c3844e75850e0aca6c9c1a5053a3e8c6ea4d73810e054c0ac912f1bfe09dc0d2835702fa08943ac87971f160dfc1c8837505ea37e23aec75d044606946b98d919a0a3f9c4194d738eba088c0d291051b1620cc07e8d288ebb01bc1118277034a01ec02e875d1ae63ba46c98d0519020d5c6c84d93a202421a6b9c75d044609dc0d2807b00ba35cc6828c8106ae05f46c8c07f044a1d5c81d902121323cbc2419139195d35ce1118277034a01ec02e8061220e362c1ab817d044a40ec84c848301960d944244ba79c8e43dc79a497b82fa05ec723475d82a6088c03782871b261d746828c8106ae39d412f836512f51d76213828704ee069402e875d1ae636423aecee9050e054c13b81a500f60174371823f04be08841b2862b20764264757875d174d3ba60be81751d592e9e2448f4d06ae2edc2558ba69d5f3abc0aa8e069ceb054c3718de7a1a2332a6c9c06f1b2606523aec58d050e1b8c025823f04be0284110844f0ae21d7423b87c7081212bc24484871e9d364e13b81a506fe0aac1c88d931b16361c1ab817d05ea3f641124d93a0ee1b8c66d8d0519fe080c17a91229ae701ec6c58d9306ae05f424490588fc309ec81a4223844633a43f08d73019e00e47748e751e0e379c73a87e1208a35ca81fcf930d89379e8a186e900d91f863f0806f044633a47748e751bce00ec78380fd22311f860a98e75207e1f8289cc063019525ee315897aa07f088c674903f00de) (ReplayFast.packedGroup 6 0x1b1434d88e38d8e238a734c5a90c35397626485569c8f01f424687ee9c7b01fc07280ca9c730b5c70cc01d03b937fe87285e081170614895808a9bf3014c0504de786ae0df26e1c449089a0e9c7bf4dafa08e1eaa6cfc0db019e03646c04d9187de43a40354d8b81e643f26b9c15b01153576139838706e93526345868703c534162dc862699ff09cc1c390670f320dd2678c57302e531c601f83ef18df43a40364c67809602825d3c287092e196a4bdc0810b0615fc065802302911e4e08081268ed718ec23f47278ac2052a391c6a50d8917f6045912b030d17de2ec83e5083a15a427d45a184ee069475343eb81aa011422b808e877718c487943b181ea0aca1c2c5c122390cfe2fb85fd0d050b6e2e18682853b15d4111c6890d81066e2bb86c0822f0ec41d7868281571ecc1f6407580f609e4801406f80f609e41ab9058808f01bc1118117019a02ac03a819b19e2035c06d80cf1d4a3c846bd8e7f18de011c6828ec0808f08140d08def1e360a7478b82db05ea07ac3a187471fde1dac02390b7067d0a761c890b2833701d408b806f03363a9406891011af5066e08b8075220e35ec06a84271e4101d608b80cd044601bc14e80d701b6033c03a8e5d1d1a35246d7819b040a082c73483eb1d09066e744803b03363a1417a87491fd61bc4038419b98ce0e442d0819c80eb045c14e80cf01ae02ac066822300de01d46ae8d2901fa362c0d2883302a6437c4bd820b0e4501d608b829d01ae088c0d280a9015601bc03a8ead1b860d5c07e803b044a41043ab8153209e41dc74b820500e101d614e8223034a045c05480ab019a01bc03a82050416066c79a8df91daa0d5c07e907702a641020cdc19b01fa0e141f58ed8870b06941dd883283370fac6ea4075822e0a7406d80ab019a088c0378ba703360e1401d8cff1e6a01d40288ed905b60bbc485407598e202ac06686e5075641dc04f8ed9047e01d21c2c1a51bfe391c6fc419b819a02ac06d8ba70722066c0ce838518e216821c2c1a506ae1c9c11282f10f25066e06680ab01b62e9c1c2803b19fe066a682d07700a21b941d5419b98e20e440668d050336026415b4d0598e2033437283ab033533fe0d28357227e08921c2cdff070a367a5d3c1a51e96381c1ab80fd044a20cc3ab815320a61d2417a90df1e7d0a7608b806f053a33048808d4901aa109c74646e584be4062238c8030fca154214ec223034a045c05580cd00de0a746c8847122021b9407e88331b16034475646e59b8603446944471844606940378117019a02ac14e8d910dca441c7d18ba708e203f44198f3504063b625d3c7231bfe362c79a91251db11c8e0d283571c7225ea372c223034a01bc08b80cd01560a746c88391220e38f406690de853b0a7437244719baa080c6fc429d88e2054c0d28d7321be1c8c5d38c811b16361c7c18203009a0a725d3d077051e336c1018cfe8e4706946828de7034a41dc371823f04421d5c8108ba71e5e1c8a6f3cd8b1bce34da682c1a51a0a32bc6f3c3571e5e41a411244719bce38640d2847106ae08943ab90530e920bd47544e199bce3a2c0a98d731f160dfc8828e191b153a2e0d28d0519fe391e1ab8e3985ea1e4c1124de787761b9684391011bcd11c66ff81551d590eee0a990de870b0c0480641318992154208bc471022e39fc1118f1b02623c5c6f7827d04160bd40be803b00d61ba43c8838506f504c608b8f1b044611c403783bb040a3b041f58d7b1cfe05f46f781591c8e3cbc71c813101e203d47528f211c423c7402a85d9102e08fc74581e1030e00bc2c7911e826339fc76083eb1af637bc0ac86e51d4a205c11f81311d1700e47fc48178072205a723c0391f2a27b6377806c87d7039c1f543bb9cfe3c6c4f68d7b007201ac37590471d16022c6f7806b0dd63fbc374911704fa05f4194829101fa0eec087813b06d638547234e8b82a6055c75280f121bd27b678d827d1cfe05f486b8e3913da24441b2890f06d6243418c8e151d8241e4740c2870d8938560d090b51fe607aa1ddc3bb1eb63a924f6c37f07223a947ad8dee8e8b0b14174447180de045c67880ed1cfe01e4111805d1e3609f40be84710e8a3c5c1018ec10842109c0268f1d1e42105478f839f090e40d481883ef0bba177c79284a3050e196c89e82b28e8b39fc0be80ed05220ca48808def1af603f402081590e8a27b48238fef200e3854045810f0276391e8308e43a1a609224f6c17d04fa018403c805d2132120c7c0801b01951d1673f91011af637bc0ac80fd02fa09f403c82871e4a27b46bd8def00ba38543a290989c2b01048238fef0116070408744a789de2652238c1171e3601bc6788e7f044611c478b84a71c2a27b417a817d04fa03b4030807900ba06840f58feb20ce120c41f80ca9c2b045c6bd8f1b044601bc2388f1705ea39fc1438f251c2a390c76091031d4a055c1c1816b13c9390e0be827d00f201740d081eb1fd6419c3a2c489091e1d1270acf1b1e2e0dfc4f682f504fa06840f587470ed60cfc16d8dee894f4414678404781fa011a238c0ed1cfe37bc8808d7b02b211c425382b493db3e8c76044a781da0a1c740816b13da18ac31a82b688e339fc6f791011af605641c88ea086e703d415a4325893e44ea157c029212504d607382b4822f129c1118277034a01bc08b8e89026a)) (q (ReplayFast.packedGroup 6 0x169c31a869b0c56053c31f85410a8e37fc46084c71175229e06180c10cb63f12451c07f010618e444d826704d2227414881b9065a41b48304895818200ac0fb88730c0e030c04280830c1e0eec44d865b112a229444988e111da239c19a81e91dce3bfc3098f04912b030401581f70d8e2394453889511d2228c0f48641065a3c12698c1e9042932f62d488c78b9622de77487fa913701fc041863903ae09a2439c849197a21cc303887b8a923dea439ccbd1c1a211c4398607055e226c43d88b71a6a226c706887b0182020c01580810266231c474821d1cfa384417c81f71cd9231e042807f0c6612ec7c448b7855e0304042807f010600ac04088b7011234e410e88e90afe231c0998d3103fe16e4328862e9a7301fc04180811a7e04cc69ac57f118d22c60f48dfe911315048564885910a34e42288d34910b114c22a8e4a90eb00ac0fb487390e61b1c45248738c0e44944398e731cf21a2443a86c10ade355a43ac6c7216601fc04088c5026621d410e88e70c6622d404488891a8121d63638083010222c2439d1251ce621cc73c8d570c0e0abc2bf88850d8e020c0408875118a239c099821d116339f4444c3351125221636380c30182021403f802d010600ac04088b5118a02240998d3f1a6208740ff88e70ca216e4806862a90ef12ec2d14875810a01fc319912290e7181c8928e73010a020c6ab85670ae2449c10e888510ee21d421888731e2d221610e8083010222244588e7d066a2212444c08500fe020c0448d7b1af210c419a8888a24f44947398d570ae2159c8934d319a8234c417c8d3ca24f021403f802d0036020c04086c710f2239c45d88c5116a0eec099808907ca23641df8d449b770efc3adc75b0fa213c223ec57908f9369e6dd8da702ae3482303c607224221c2892c6c71131448e25d847ca2431b1c436511f8a8613e288ec5cb22371fdc3bb510b85760b7a706c07f01023832879c6a9221514e62b78538a18736d40ab8d188ebb02e43ae4d439a6234f41808d42916321d409988b09f93070c6de4e798d8e21e2739c07f0102355c706c573032205ba303c60721ee064465e4d998b52087430b4cbd90be1b34436485b88621542303c0c1005607dc1578d99107643cc42390b300360d2405c8f810652210c424883f10b604cc42c8607197a39cc7e48545032e430a303c83f0172006c7c0802b0102383c64d81e9040a219c706860703c539ce05c801b1f020ca4061802d010232f47e48e790a0a39cc89d85ed1f893f2618082051f9132f60408cb9060232f2879c53d09a61a7c46a84070a4542ce04280810ad243ca6ccc3492166366442350b39076210c08688549b33215441d88490692030401581f706520abc85982c10102210c42d82df02661dc46cc8da30f0a0c041ad50b38692446c859857f05820ca442f884305be1de43e88f2f10b1446e2b3885f05820ca442182df0ef21f44797858510b14466279910185be43f63bd87d2a1ef01fc040816aa1e713542b250e5843a39b286fc4cd1ebd43462f28682a18701fc0408e511b46056c69e4d4980fe006c041802b0d82352413450bf843a0d7430b88010f1542ae3fb85c89caf070c79a4dbd8b52172a6d4c0c101720aca3c3c7871b51355e36486c711a11e1e8558dbd02b2355a3bfc7870efd36a66d48e5690e70cd443950b78d161b02859c0850102136c2b2480d807201b4847880ca15b1a7c0a74d4b82b605546a54da99b52056c6a150ab82aa055c6914d6182b235826c4cdfd1d0e05646c450a7851206bc0fc50879fea4092842c28520ed06de02980a2836b06d40db8682a0f301ec1379066a0ef069c0fc507581ea130a834c5df07e5417e0738253014541661c882b0a0ab03c4065504d85060aca822c28304a2410e0d482348a7314e446150418b521732816c45308a2349280cc6cf18b540463678c3e98df31bc1f6500d8c5e18cc22250038fba1bca187c0f301ca34aa183c3070cca0c3a6b6c26f04e235b27ffc17b01fe04ea7fbc04920a93f9e2778fe700d93fce07d80ff1a293f9e82f81109fb3041c7ed47ad80b61eb27c5c05500693d8e2dd8f5b8d561a0a7a7c2ad0c76025c1334f4d84de068c12082209e97197c1544f49820204aa15bc25f01ce028a158c2b7017a0ac27a3c2cd06c13cfe2bc809d02e53cd62d385ca9e5f131c29384f29e4b1f7c3f84f218b4e410a78fc56f09f13c761e885009e37135427c4f138a8a3b52783c5c90fea201a774c77b05b93b6633f85da8f771f9c3dd84589dab15a426a84fa9d430b1c1b34e7f8f961fcc2e4866709e1238e26a84fe91bf075c17648dd87ae235626984fc91930f5c28048c389a613ea45cc3dd0bb522ce2d98626912f06441ca488d8b6e16d401a424b849639fc46f46198cee176a125c8df11861f9c40087bb1d42232403e80770c7e186446e8ed511661164125856f11720efc46a860d11c5092e46187e7100218fc30c88dd11be22341258635112d3b5646f8ea1119215c4319888d8d821a14471424b91861f9c3b1807700f6092c14c888c8c3301f403d86189d83063c06548c39d422324760857f1185057e086815e9d8301e403e85549d5b08bc3144ea9845e0d82753c7bb0fcd3a9615e835c9d431b3446f4e97835208da745c07d00f639a2744c6c506c20a2c742c4a30cb520a641488069cff) (q (ReplayFast.packedGroup 6 0x176a8f9c4bd07aa12028f8c77b221547be0ec85daa3db19a41ae48fd821a23f28f5c6c7189147a6197833b12191f4e3e984f6a3cf06bc144823ca3cb0d3c1ca51e38a5a149c59848299052186a2fbc0550bed17f606885fc80eb05f403a406f82fa01ba7c3c0db1f0d044e0248112a3c3036c633501f81b6407a7a5c0e11e95477e06b81869bcf09e46f3512984e244a28eec489106d1b8606d86e0a34b18d48d2517d808645f2763c20b1d8d462e02e918aa26f0a1489b48e18ad6238269ac6891a6941a62479068a18303548604d73808235ca710c0d51c41087e13c821e9047037441148218916208240ec27b1039447e2b7911ea38706c48e151af80aa46ba8c6c4852319468607391a0a31301048c451db850e3de228ac1010a29476608090928dcb03a437251d7858e0d82459c631116519c62f48670a29314f48a4470f8c421c3a35cc2890d7147562ef8e60a3a7128c14580ca99f333e466d82091d9d33e6100820519f147460e4824ca39f069c0fb51cd838a172a8e5c69b0a8a053a8e4c28503f9471e10b8f350fe61d32089c4ef02254716017801d03c51c163828003002231ba8e1c31103f547060d381faa37f11141dd500da01a18a28dec39f007e082c17c80710dd21ea480483ef016a07ba8ddc2c706c546e61cf83f0a36f03a4052512d893a0a2c311865a9cc336448964d618342080c0f548d1834a23426a6cd4d1ac239828dac56f09f546ce4e9899d077e26aa8d8c0ed05691d9e01c87669f6704247d94c678b1e12ca4fcc1a104fa07aa4fbc0e318cd27d64fa89f9077e27da8d7c251235b17640d481e0a35716f401a518d874211442194703835e1c0a3b3c0cf0ecd3ade75b8209231946a606b806a93d718cc2df843f0c4d27864f089eb13e607144fc49eb8382070c50149e193c227ac0e489e2a34f0214031831d06363f5c34183b50069469611782648ce319dc338867d1fae468e14281f8a343094c029809ea00301e407f817b200144962ef9124a33f15e40b9519d8aea13fa8cdc1630141466626484f0a32f166c2a6858aa32b158c0a45193a116428c83c408b81a2022a8c8c4e50d0535360ad81551a99463e2bf8fdaa31b0814766518982b646228c5c07b034a1b5a8c4c0d10119461e2bb88c29ab701040688d5aa30b19f427f518389a613fa8c0c27104ee33ba8bfc301102545f6123808ea2f720b48bb517990de1b1c43547d38fa61dec17251778cc61aca8bad11b0b9d40e613b90389c2b081470a517382ee062a8b8c6510d8945be06280bb056945b66868455190544fe353913ea2d71a1c31b8f66a2d31acc36e8824a2cf1ebc8188f95206a003408f44d180f213428b2c7b70e85458e13e90d6a1c71dcc1724e5b82ee39426adc15b21c5351e6a38e5b02b2356a6a3c15b02aa351a8b0d0172049457e2ea86c0a2bb0e8c219515b838a418263bcc77191631cc0ab8c8898ef456c63b81591969456e0ad815518e9438e04690e30221364600b80071b2145662d385c8a2af15ac85b5155895e1b3425851538c721b02778c5051c3531c61cf8c709d6f3adc1078ef0a2931a7c8a45151a0560b728a7c1c5116d33f6100820519f922de45b8f34a29b42c4152514b857607142d38f350d2e3fb28a4c06700c6134c29151478ed20f0a8a2c56d028a05b28a1c56d0d8144fe0328063059a0c9a763c209040a3b1a89ec63903ae3b64174485d90d61b3442e51379f02007c0fb501f8dde1ebc80f4d5d82f23572897cff5024144b636a81eca25739f411e45158a2a04a2893c1a1224b09fc0f651238b7218ba88cc5f520ed445623290ad874e11127fec17907063ff2836c6a70d893ece2b08fda9e2f3f5c0fb4f0982f603fc0914f0781ca058c04f4ee9876a1a0a73cc5631ee5234613b81f0919b127430f83b5088d22fe40087e690171fb43b847e982520c9a331c68f0d221a4c34686630cc21b2436386cb1cf2202c3f488cd0b022da445f88c1184e15fc2c186c5182e196432885530aa2032c615812f08622f747d98a31026639f45cf48cd91a223346228b73183e2f342c285890d8a30bc32c86510aa615440658c49025e10c45f38faf146e04cc5d48e7d859a0d8a73cce7911a223346228b73183e2f342c285890d8a30bc31f86590ca2032c62486150c2e10c410d8be71e9e2c0410e8f47175139e62c08b69178e22fc4608c270afe160c3628c170c7e196432880cb1856185430b843104362f747a78af5043a3d1c5cf4e738ef620bc3594e6d929e23fc08689a49c97374c6ec85051b35384603181290052032a6bcc06503f200ac0654d39858204cc7de4d3589a61ab434148ed8cd20b82474c5a90b912396331866522312386220847e8f7b1ef43fc48d78b523c1c30a48a785960bb2451c5a90fe21fb430a48958c8216ac30a48938c760274133486787960f6c01a485f803a445242ac053014d21460428083226d18ae41f884710ce2254306860710e6212444a8893018200ac0fb862b10aa21442d385ab11ad215634d889490a318ac0f4814f083a108c2a48547114618ec431885110be215425683bf1e11228e0f4869700fe020c13481b910c63cd43f887df0bc21904434462b83d21a5c042807f010618d431682690c5616940dc863f0bc21ffc3f98f3510c5224e0428083114a224c47082c103d21a5c45188d9114e) (ReplayFast.packedGroup 6 0x63435e8fe902e5201e40392fa914309bc8c9450b82ca487a161c2c70d163eec09786c523ae18fc93f821b098a4bec45f855282333eec0a292a902320b0c285928725c6228460e8af3165a2d9460885a903920aec19784c922a1228608c850b0d8e312408c82c30a161b1c9718b39098e14a495492870b522dcc44fc2bb065e45a2285c11902ca27321dec2bb065e4542161c9a302334aa47dd8145025e05940a986c90d9a0b0c9718119077a26ea1e0c32922a10ef67dd8145025e277426385a9187e3edc3f287f526024902161c6c9135904665988b351142227c59f8b1323c6131c7db85a90d3239a428587e5077a0f0408c87cd10060b0c79752d7858e4b5a94fc7f3253e36f2987c16517994c364e2930b8d9a274a966d0fd09e91506966877082cb4a5c5868fbb1f8a1f5c2a08164a49749dc06541658d0a18f43608165072e0a1c305865a8a834a5c7dd930b249605048498540a6173eec0a292b6a083446c820450b8a16154a463c69b029e0ca44635297a52e4a3a984d20d20811b9e37387f0a60f0d1417553058d3240ae15d902aa607026c8cf50c7810a431a980c2bb0d32200a97fc12f02d94bf62d3881aa53f06e4176432ba53e0cac19b890ca5f716a430b52f98386242a2a0c7d71f8a05142bc85410c16196c81f828706c20e5c34081631f3210342038fa108f14bde0e48cbca5eb16ac34b864125e707a42f047d789463f12285c7d70a15484e24d858a896b12d490952f19cba4bbe45f8614a5db00cc27252eb9f8a0a2c8eb52cb8c7a1b02734d2cb24e91f260e192e486cf10c41df91990f921f3c09788011cd20d9a946c69b25194ba61a58888a5cf045c89d52e5877e466490685ce961b183458692e3858e4b867dd814525af475c96b92df83520bb296ec35105d54b6e34a92d9898e1d6a96bd1d7046e40fe064828b207d4b5635186c4a5a7137491452d189ba1a0a967c2c706920baa966cfc10aa54b2e3f287cd2331495615d81c124a949c616692851e8e3f14938870f0a3648a2586cb0d259305147dd52c38936111a586cb0d25864ace9598b3aa5872c34828c6c925610b0e1619051021d2c3658692c3258f30c4962c6cd187d4b0e36486c7185d2c36586915fa5362732586c6c90d8e3124586916b22be13245f384310aa21f943ba8b7316020aec19782dd03822aa2960c7d51ebd4afe0d49292a46f48dc391515fa2be487a586ce7d02822c3293ac4c90aa53d6e2648f5e961b3d1c38182cd0d4e4a1483692750b12146c1458b0d0cb52c7628d8682961b1a1c2d88f5a86672c741998b0ca57b0a6412452bb98621324600433986720cec488522f866e24925e7d22f127e250c199895696a72d4c5e75299a54a0d8294ac08106c548be94a9299245d4ae6094831ea56f4a447e252b589361122959c6cd16814ac63638b38a55f16ac32086169fd30d841cb82831fd14ab61b1836501064a92941c08101060d928afd2830aee1a1c8af52ab82820d8a954ce7d028204a494252a7817e162a952c2d305aa00d2951c08100fe05c2950c27d1c294a7e4ad832d12214a762bb84fe9f770d941b180830cf63eea94cc33925314a6e36689dea5330cac4b6522fa45e2d5a94bc6d10d9a264294ac32f0672256a912d22508fd4a0e2bb88e325052f3e5ba832b179d4a0e2bb928309fd4a4e1418236a523128c2c5528f93961b3c4c4528d8696053a945c6c713954a0e26992829f773eec1b2928985161b12943c6910d262d92942c2cd0d4e49a419352838cf24a062c584a30d8949fe1b0870f0d0549f60888ff1030d49ee1d38446a4f30cbc4b15277831a0e5a93ac2cd0fd149ce0e082dc96a70cbc19c8b52a4e31a84166836106c61c0c0a087e88faf1f5c3f24a4f8392293a937cafd179648ec5b8526d951a1b4455545bd8d5616f4341526b81ce027a934c70306c129a6197833b14d134061048d00a4cf19fc1b05263a4c61732932c6a90d05498e1dc84fea4c34474172525f8ad2135492ec05509fd496e3fb8e56a4630efc9185259898e3062524c1c9038a29227eac5791fa9495e1df87c8a4ab0cb416e5253877e39fa928c3bf247348e43e784f0a49f00bc11b524d81ca027a89bc0ed226d39a610d8e68a203440427b5231821a48c4820524b859a3d1c35083470e060c82924c6a1068e0c82923c3bf0b9149163bb87f71e69490e15d86970db9490656981c91b7948fe15d82dca47b16a488e523b85760cac0e482dc8f7b11643de85cca4731fdc47452378c7e185291ac051014d3ba61d98ee8949f071452746738ce61b02919c051014148c63fc87fb0ef61f44171866b8cd613d2917c32d151948b60e28f34a3e304348f84c259886149c612522b877e3e9a914c6a50d05489e3548604a44b11342488480a44715d41ef84fe900f201c3fa88e8a4431e341ae521fa43e1b343638c00a43f2ffc3648c0e979b2f3436786cb243b1b446264bcda43a1b243638bcca43b2f5c3668bce96432cfc3658b20a4370a0c11e5219900239a290bc02103c5485687e84f0a42712f40655211876a1132907c57120fd48363e887f8a4171a8c302520982663972903c1010291481641387730f960b7c33584f2a407438c4135201806a0b548ffc4df0d051f262648e5d0f9213c28fec10d11e947ee33786c0a3f30ab413551f79006201c30d51f587a6))))) (q (q (q (ReplayFast.packedGroup 6 0xb1c345869b25d6182c341889f004a009c2e14709a5924aac94a870902312f968ba82dc97bf0cb44924bc5a126148a5b2c1450ac91d9e123876696631a0427d446b9662227a161c1190ae60b0c34486c10c7a11ac59ac11915e315cc78e489f8ae60594336c5a30b063b02235c1190a860b0a1efc2c705da0bac94a81190d1215cc360863d15e214041ef846b0b06168c44f866c95e30b1c17581190a8a19b244fd2eb03c2009476044b78d5e04641e0c19123c90b0e16183c106cf1b1c4ed42c387821b1c2d481190b023eec33192a9025e051416182b9058e0d9c5a08fbd17890d9e5778b5f16562fec5fb81c91c850b0e08c8af103220e5c7dd81450b024aa41e086c71c1a0d841418237004a00cc5b282c316822f141b38955113e2d647c68ad1096e07241dc8b34978b2ccc44f8b6e85872bbc5af8b2b057607241614b6582322bc41b08191072e0a0c96f8236968313242638c169663009411b4a9f898e2a7a44fc5a9113d2c8e15d92f69643209c3594af187821b2e36386cb132113c626484c7178912fe3638c0a878313c425f8675023215cc1e092ca8a7f14fc43b43c18232160416682c70cf60ae4590895715e20f0257ec16d025e154a578c1191c1a06442bf8fbb072e1b141ca863f050e0ca44ee812f0b522bc459692f10aa610b43f287cd23320ee443784b695e32bf460c8b710392131c34c91508783046416682b917f22bc46068b61039216a434c81910afe2ff41ca8b2d07812c8616682c702322ba62bf8b2116462cc42d48b41165a2ba44c94b419832131c5b24b3197f22bc46068b6117862ff42669192897f04642b9907f0c7a04645988191072a0e5c2b98fc5050e0acc25f8fc29663046416682c7182113c659884f0900f086c4034b35a6124662598c58102312c8680c8bd4961b131c91c4b0786920e52387c54910ed13c6964811925564a542b984f103223eec1cb8361050608dc00f80250066139459a870f20be05ca387c12f0b06113425b83b913862cb42a987e50f9a46644d644f18e1e13c2574c2d90d9e2cc2387c69b0e1e1b3c4c9470f8d36277a278c70f161a13c45968b2116824aa45748b0717aa2fcc5bf83bf242a48ea574c5a906ce2ef45748bdf20562d6a5a0cbf915e230345e185a920564aa45b04b218e1e2c3427881190ae641045908b298d164b2a590cb2906ce2c82278d2c9187a2ff457e8c1917ca16a426383bf09e21f3c3fb85cd03862a92586c1190ae618f483f470f8e1e40445968b0d0d162c8c5a086cf25522cc28c9c5a920552cc662d8b09185a2cc45c085a9260940ae34c902b24752d068088b2d161a1a2c5918bd5179216a41b1812f25522d5c98087e50aa52c8e59186cf16812c36964811925564a543848b0ca27f1b3c4ef504197861b3c6075011a59240445e54b6596e24c14937470fa592046495592950d0a1c24342868316ca046434292710e1e30462a4928c96cb0094013860b0b852cd6342869b16192cb626484cd17f12c3693f86c48e1f1a2c964929502324bac1768f8f03c2008402a8f8d096d1c2633c84e5004e0ea41d984b70a174a241b044b78ae6059423c80950e11059625f84b70195046608c8b0d0a1605943878c42917f22fc7af4a6994d2253a285c6c90232059458684f98d9a314a08cc16509f22cd459681190aee13e428582cd05721a045b286c724f213fc1dc8c1103922c02608d04105b92d9659684f90a160b1c9584b2d82ca273427cc6c909f205943668c5a89f31b242d4850b02ca04645968b650d9a3eec3918081025e18fc61f84f911d7185445f855489f310b42188bf50aee0b54169867f0d02488c4758035079a13e428883b696cb1614596c50b259219ec940450b965a142c0b28b35a3d6312a285c1190d122cd428586c7165a4aa45808c110a162cb493c8b649c8713341de4b658a162cb49438c1103921b1c2d48119261e15dc16c816506c2086c7218b650ec209241488fe9869e0e4a721c4c5077a2dca285c1190d122cd46088b2d02ca2c0c0e48ac9186216a461084cd25522dd434c82bb0a15307635486830b7646aa44fc693113d304660886c7165a4b8459c4c11965a05949708b3a8cdb19b41a84b2d8d920464596868916692d963fa877505ba19a49314b2da5522cb40b292e106c6255c366812f185a3edc3f289dd099a16a49808b80966b134c352927f0e452cb60b289c3159305141b148c38a76230a336c577250a4aa428988c28a1719b43bd82dd065a2aaa161c21b072a0e5c19482911c860b7208ccb0d02320b0c285870f8d8e3102285c6c905870464586816513a9046608c858515920b0c285930f1f7604bc596870f23d616a459a4b3f9fda3cd259ac6c7185e198c59c8b7309920aec7de48d3a10212ba161c1190b0a2b2435281651896234c5818c3125764c3c7dd8723058604bc2c48b3b0e1e154c0e48b750fca0aec3ba82dd06522cfa564c6c90232142c5968165166a2b2458385a90b0a2bf47dd812f24ea1f943fa91cd14a52cd6987850b02322cd42648165165a3eec3878723010204bc2c485530fca1dd43668b4103922cfc19482dd05762e0259fc393072a0a1c4379054966b05942c292c496632d0491d8b80965b161496b4b139f8249d2579c6d115c91c3e35285890d8a3eec04085851e8e44fc1669285207e1c3c28d80cb2452) (ReplayFast.packedGroup 6 0x83c858538d8d1215a4360527d81f605dc93e538b8ace15cc0a453898d7e099a956c04b25594e1656d8abb038a291a373c4c90b520efc2e484310dcd14267d384c70a11216e266885a9cab18d4117836506c219fc08391950c5935069c28d4102b239529c1c2f527054e1e041828b1f714e160ad8d409a7b056c0aa8d3ca70709f40f7443d887a0eda8eac48f23a94e06282901ea6ff033c035537d82f2037c3855313851608f272cc69703d24c4a6acc5750a0135166a2815902aa35626a2cd4502b639626d6cdad1a4d371e9bd8d1a9b83055c6d24dbf9a5a36cc0ab8dc69b5736ac0ab8dbe9b5b37040ab8daca6f7368c0ab8db69aab349468d8d27091e06841cf92f09a8335540aa8d40961f0e7c0d2848f25e12b3e3638aac95732ae458781c1159d2ae60e281c315714de63638a6aa6ef1b1c53e487590ea032a9afc03d26bd4dd601e806ca6e707f40fc83171fad088e2b78222a6e303fc08f536f8832168a9b6c1b504694dae24d856321594da624d90aca6cf05d4805536582ee402a9b1c1af21d942c685882a2a6c317a4341535f841e01aa9aec3a309160fba7fccff9031549ee248927aa6b7022449e435b85820d6a9a0c055006a0f3c9a04d8d8912123c6c644a99a3e34642548d1ca6b3106c2d142a984de0aa29abc1a103d94d563d386fea153037c8545353835e0a240fb5351a66a0414849534f81da41ea9a6c10102514d2e24c83ad22754d261d392c2a1fb18c487e534780b601741865345851a07f2885c10d2215453606c914d00d5443602a910d03c94d0e24284b0a68301540f2533f8936111299ec63320fd4c1e1629306a677137c291434386863f423a2c3430e894c462d487f710024c442e5478d80aa3b122a9c78d0aa54ce631d82b0a66f016480a53359fae07ea955c03b01fa055406b813d255601b2999d1c322764b9c019831703f54cc617c820b0e914cbe243932d8a0a44c2995c0eb0b454ca6041828901954c9e24583a307d94c9608091949fcf00ec7f35323873e13bc1e1532181d2124422f80a10042111287ec5b30c513cbe83290fd1e5d4c7e06c806aa63b16e4756531b84fa0dd298cc48f03424bc27dbc1331f6d402e06b900aa62f1a9c1a7531585721b72989c2c106d60c22988d2fb0372086c132530f904e1f2c7d353098c7246142ed53059d5a08bc9334ead8c6a3ab28bec6011e713d2e13a8f4a9bcf05f46f3512985f244a23b5c09d0ed51c3e2b8870e96cb15b45b248b98c6e22e28b3c0d322f9238631988e09ae703446b94f1b8ad23c6a67fc17919fd11ee02d916688f311ec35f8478a5e3177c7cf9124a03f05dc9384c6f807e01b240ad01f1f2a205400a800518dd3f360268fcca5d70ab415580caa5c71a8c32c86c4a0bb04348324fb981e641720aec15d1f724192970c6c50516142c1b292df820e052296bc6c525a30e541c992cb850e4152964c6c5050e418a962c26b04d20aac11e51f9812647e2958c6290d72181223fc07f010a11fa90acf3d2429042e33c867b02154ab607180a286672d4c19952aba00e1baa2ffc5ff0d054aa60c88cf0a52b132427a51ab87c646aa937c03502824ab2815c4dd076d138e35692d0867b40ac19cc4e306720cf2405c1db24dd092610e82488c2f087491c880b0c2d49e61ee8480a3ff0f3c26b84fe9e2b1aa48ff4ec5810a49e26becd7d1e2a360c1228ed29afb3b1412082471af93b166b582431d894a3614182870c514a261418234a18301148605287858e0baa942ce7d23760d3a70cc02f1c313cc67868d0f04123cc293cc3a7006949d693c894ca4e303ec08f52598c26088262ec3b30889138e19c8942863f317418f41438ada138c0a18565a5861592596cb2d24b22ff2937d1e305d5498e3558f3d0d05490601d806c9d8f1fb430b4cf382ee1eb266accf319aa3b1c759523b8382085291cc1c120c148be08286829e333cac76b82411e31485635691fea3d7466457b51e385920b2c01a51ab879e464a79ec2cf1e793cb60298f2ca2eb0c4c3414f418a1e1a0a679d17519e53cf616880349e730a340fc4e879e863d047818f391e7a340c7a28e8704fe177c0be86e0a327229c17682c9006945d6107820119c521de43b8992a2a31ab426f82d10d0511f604e847c99e73bb47638cf2a0830b5c341470580be1c12815c957245e264a19ec33d121540664c9896d06622492808c6a106413f0e2b9907e9f7b18d4360432185a20c823b5c5790ed52d2615e82bb16913c7608185229c8706940374c19955607a46234c119d82032c0498cf0804f2fcc0138c0d8c1a2f325f9c68715d12cd61178f4692631abc5e640278c6a059c01386870c6a3d9a0b3c6872285009e11785b30c6a18b4314849d010a1a1c2228027045e18d4498836501960aac13381670d812bc63638f5895d318d44d7c5730d8124c604982ad04cd21de4c18529130911ae4d08529135d00961618025023215cc292819110ed009616180250a4a11aa384c9a90a5226da235c2cd252a04647a3906d051611aa012c2c3004a149408c8af10e1204642c08ae9125e14a44984ae995d21abc29489b7129225845e78b2295d31b1c4d547098d5e0f7e16392dc804b009416183df0a4a2cd408c858115d10f7e01282c30a4a4a32012c1190586149416392950d160f7c2c08709004a227e89f8992804b)) (q (ReplayFast.packedGroup 6 0x8149ab541d870e1fbc39990670f320bc418a8d5d0eaa344c1aa8d1520364f7c07c940aa45f040c9175417834609dc10281eca6eb03b463980f11a2e03d469580cd017a505c68d9375283207e29bac0f11a2e03b4639817700b203349ba904f28375014691541998be12142438d291a4e4f8c9a5541782ee08148b18d22a82b10346955413810a34a42138d2b282310548168d26a81f018407680ca86ef0bc41aa8d2307060ddaa06c3552817054c093540982f209cc3f74ffd870605e403d82790e0e3ff43cb81530eaa0dd4a03cd1506aa049aa02c07b04f240d2a01c211040a348418a8d1aa803084c3388d1e9f170ea47c553ff80ca317c9af806b1a3200dc0d3803f006a0ea469253f7870205fc69083151a2540b606f805f090a01f48168d1f26c64fdc81a93fd82f2348a9fdd0a11a5940b6210902d1a4a03b406f848508523e04696801d22661f0c8189327265e140c9fcc1291a254fde81893270a064fdc0bb81751a264d3468a53f7a6c6017c03e848501be1fbc3df842901be12146969133084240b29b1c26d04de09c413a8d1d1a364d8c69753f59a3e083c07082750cbe429c15293f3848234729f7c0eb061e31cc10781b1807a19320d7c1b1035e0d8289bc12b1a2543ee4078d1b04e210a42108d2d1a4a440c68c842703420804695932f0f623fac87c81ea901f0fd469780eb051a17bc87d81f887eb18fc4078d13226e0fd468f513788423494247879b22621ec47f587af1f2a3e8c68c93ef226e4fc61788d2302fe04829f7cd1b04fe177c0d081f121f30c0469143f581d63e0407584211a4a1e6c24780610042013468c83f51a36109c8988d2b0f5640c432f80e120761f0c258844f27b2126c961932920f318447a68d1c87eb08041fa85df0f623fac893480fa0da1b7a3cdc5030f3643e4689479b8a0a1dbe2148d2c8c9b036c03542a98f8a346c0d380e10f361dbc40790310f42123c02f85f70bba429c68e90791a4605fc68982a903f60c5469042a984260e0415445f7902243342fb864d1a514fb624d83b2a7d708041048d1918e61f1441bc4271a551f1613f85df091e038432f927b18e610a48818d2d1a2e319c3e187c520621e841f78649073a0e8c2fb86111a52126c41b8446a7cb177c247903120a60fbc00b9124a4f7038413f820923a9116e22d927aa1af158c7d04f9fa1ae344a41bc18102ee05d46898d15233e4c92326c4870c9a203c3da90310f7e0fbc41b839f089e3e7c692464d84ea197c243864c9f3f4da42b18f9ea0df4d4c68e45f7874634a41cf8d2500220e7413a865f01c2121c02f870b20ce41bc3cd90a3089e4f9432485dd0bbe346c9b4855f0bee34647a693e9a14e34729f3c20f1a314f9622783a31a520e7430892c2a79704047cf50d1a3b23e7e68a817d1a4536362108d25082a109c6938d8d0bbe0e7c7cf84211a4a01ec13f805d0bbe2074247839f05e21b7c68b8d23084e0fbc9e58d2a87eb177c1cf848f07e917ae2f590d09b4f024c0b94af395e62c0a6a0cd411b4d4f8e28c851d1fad4f862d385e2a7bf035c0c253dd925e23c40868926a7b713348914e05a05a38129ecd3d91c0e115469553d988ae1144694517d894245f430080332275319e2438c66a1a701ec86953d780aa0f92406c0cf10194d0e22892650c261f043db8434a4cb11449a148ef9216245408688ee9b7f429c84282688f5b1eb423d801507d92a162ae814c94af295c5248a8488c311842ad93689af7134c93243bd8d260ef269fc577254533be263852909e5226644c8cef1a7e22d223fc63708fd34fe042807f010602040448d7b1a7e10c409988a89a9b35346df475380fe02043a9447f8aea0f7423f53d587ae460a464c56f0a8623229e9c01b0056078a977c5432369448e21892ef0aa1434e13c901aa18709141218dcc9d8f18ec7b34e53810a020c891475f84920874763875e9b7301fc04190d304cd354e6dc8d5302b2394a727d0c31b41353e6a78e4f02b236d2869c07f0036020c015863903c6098a6d6d23921a609226a3c1591aa133466a38dac98f333449e98c79048231f29e9c243048a334a9e8c08301021c029e7c157030d4f3681883eea7971ecc9be4ea1810602047504cef9132239c10e88aa99a331ec668824719dd4616019803105ad22e62ba83dd230a22e29e4c083010a0eea8f7c63907c647ba9e3c22f234a4f1613493c381ce02820e8c5b703a222e29e0c6c9277f1b1c5b953bd8d9a273259bc93f12be04344794aff8d92246a562c05503c52a9e2b1858a94bf297c59b81c31589293e5278aff03822a9a9ddc66905b94ee63d487d8a4974bac92553b7a72a271a9dad0e9264d4ece2d38fed9fda17229d8c6c712a91cee3ee873a8a6314c436485329eef121c7bb932688db11b46fc53af82fe49c29d6c0db18dd4eae4ab81c913a94ea629689caa74f03a42d1532380924c8a9d2c6ab064d23ae21888eaa7470af410e835ca44f100491352f38c6a16e43144233845e08cc0f0523b8d2e4bca835d06b24754b463eb92d11f894e861af872724fd4e7e2dc86510c51066e344819aa73b071419682bb19790ece1d9855f08994e6e0da8236a72b272c3059394a73300cc0fb53978ca241b29cac6c71399485690a8034a597128c965539380b2016c02f8caca72305ec0ba8c9ca71f1afc0b750b1a6be) (ReplayFast.packedGroup 6 0x147c8348d26846717e468d805d0202345403c85ff02fa1aac81a903120ce3fac01883251a4e177c1198d2105ea07c60f8801707dd08ce09685f91a36177c02e81011a2a01e42ff817d20ce3fac0828103003a00bc62f82f1063223440f88d7f0d0634740d093eb2256346468f85b304664112355c1030202123c2468d271a523e949a54447888e1aa4355812c888f34bc0808d1502fa17e468d805d00f2041408185ff01f200c40178c5f0d0616e42fd8d1d034a0d5c3ac82250c2634a42238707202604fc2a68f8c888f00c401180290906122422384b51a551d6603c85ff01f21d6481d9013213204fc247848d0a9a349c7d08d288bf70d8c11e45f98202345403c8105020617fc62f944b05e20c7418a86831a4634840be85fb1a4e017ca2785f90b7234bc87691e7091e34741ab8a7b20ce1e643aa837f07020e0c68f90831a2d29ee8f38d1d003a008c01480cd2866032c7c08d2b092231cc69494010c2629ea2fdd44b0206041462f831d0d0600bc2fd81f88c0717ec3018682a6c3317c09686a926c117fea2685ff1a5d513e01781f8a89b0a04691544b805e07da876c2d102020d8a2ffd44704da00bc87645f98bf217faa24cc5f0bd5511e68d943f84fa348aa1cc4a31a5d50ae9f48c5f27c54fa6019832489271224247848d1a56349c694808509251bde68b817705e2033405c8d1f051a01a407b8d2321f60e1c1bd87950bde413c83b942a800b05dc07c80051fe6502c37b53cd82fe413c02d9433280a3474374800d0fde09f468d85ef214d45f60bf805b28661c7c9c186e9209e1ea480b8121204a140c006801526ea34bc8be8d27090e2044a0285dd27d14e0ea19806c8e3f05fc02d943300060024002803d204a346438f9021210a1ecc2ee88111a4e1804697937589120a0481a457d9a4605e468b80f10af94c7ea19820b00e5462e02e8d1d00f6348c37490090fde15f4690820b05ea1d222becd2302fe344c0be8d15020205e468b90d107220c4c094819d06c215f47ed43b18dd21ea4375840d0832348c6938d2504fa0e7c8d38d1d034a462c07c83b1050e34bc979c48f0bbe0fba1d8d1a71a3a348c37787390dd2415c1b983b11ef20dfc11f8d172116087c0bc83551a2a502c0c251a7850650e2844c209263d403e2ee944687673494693839f090e017c04294330936403c69790891a2e0ecc03080ed21ba438468d8d1d1a46177c0bc93cd28090ece042849b201e34bc6938d2518be31cc97985dd0bbe346c842828521ba19c468c8057214e47240fc8d1d005e00cc9ba83b3234e344a979c487286631c2844cd27090e50cc25283f501e231cc21590dd0b3a346c2ef827f1cc2082c0ce83911a41403e24d8d271a4a0a1ca078c732112345c0788f79201e43740378d211a2646f468d508989360a1ca078c73090e50cc84485dd18e14226243805f286644b468e8d2300f605e413c943ea0b30e7c24785dd07de1ecc379803f203a345c82c8d1b10124fac68f5059807e0e7c24785dd07de1ecc37990591a3e03640365059807e40748448d16a03b035c036480987ea31cc07a8c5f1a36202410582051a42346482c8391161f097480e48098c7e346c2ee83f518e64e0c6908f7920b20a0c11f92f31a3a202458786131a4a116c6945383891e51249c18d22a8931d2c80487b30dd20fbc0048070a4b30a141598487093601bc69490cd0f621e8492c8d1d04f6504e309864ea4b3126c69490cd0f661bcca19825126a6346401e806b1a46500c1408d1302fe1b828b7c27b24b101bea1985dd282631cc0378d1b050a421485391c91af207e415a82b31a323474251849b033e08fc01e8d2f1a5236fc13d86130c7208843078757068e413c690821100d501be2ee84872866017c2ef8d2f09460a1c32d86111a461e6c87080cb1a3a02040d2806f1a291e6e13e80631a2605fc180916f06fe0dec3ca879720421e6c383541387ea345ca09902d1a52126c86e940f1a360a1c2ef8d2ea88f177ca22d0a71a3511ee23d83eca8873fac4685441880e31bc692543fa06a413c637543381b6037ca19543d80da00241f7543b807e3492a1cc251076150de0da823ca86b037406c94339a2e0fd4639543181b20e0413990b106ea08fc1208d1d06aa1ae2a17c5f503f1291e68e8d191a3e098c1208a46a85b123c69751b9a3723492a15d35f1a3150a69a9807b1a39509e12882b2a84b0bc40fb43b38abe40341d954239f0231ca9a7c4a1227545ce13d8d2f04de347c2f79374a1f709cc1408d1f1a5e03d424b90dca01f03c489c4d61890a0e8421a4d5587ea345c06f83e7085210846968d251aaa163c1cf8d6118ce197c68f934f06fe43ec689932f201e45ca87dc37f07ea345c2c780df090e43ec2ee83ef0f5e1ce49fe818aa1f7472418a83949ac30e7c06f848700be1f0c3e3903107de17748538d1d00f609ec9fe870a8f37003481243f5882a349c1fa8d2f0f36347c0308f8300364b2a407c6390c1d1e6e3cd8487106d1e6e2108d25101e346c1fa8d2f26c61e6c89890fb0f62344c7f586df05e2508c0d081eb1ac2080469091db1a3d508e8818d18a84317741448d1d00b6501481885f507e6349aa0fc3870315425e1ab813e9e1305fc02d83011e1240d48249053002607c2784c00d001e425a38dc26d050a346c69181a5060207c438d8f08a6af))) (q (q (ReplayFast.packedGroup 6 0xa2c6918d1d06020d5c17e86ab027e122c2a68d290caa11321bcc10b1a3601d468983791a3e50d41c543798bf603240038d270216346c2ef80751a2605ec07c82831a3a348c38d83570602140c282881d06f234b43a19433200e34ac8cb813e8bf70c6403a8d130216346c1c5d0f906f3001c693848f0715042e017810b06f250d48d18d1e86f3042c2fd802f0c9e0a241428d1d1a46347c1bc86aa8c9f042ca2745fb800e349c03a8d13004600a40178483091e121c6978d2b051a3ee487f81ff019603bc37b8c72871701d4689817b00f217fc07c901a8633008c0148318821701d4097810b005e0e2ca1994351a56347c38c8285084e0dcc168832318e60e4406b8d168717177469185e90bde0e2c0038d271a5e123c03a8d1302f601e402d85ff01f2008c01490670e1641243cc87b30a0a34b42fd864f1a3e43fc2148d2b18e64334694841d0765193e03a8d130bba348c2f78d2f0bd20e2c02d80071a4e123c0bd85ff00f2419c3d086ab1a3a04ec1aa91e70c22193a09dc0071a4e01d4689807902f603e42ff90490a0a34b402d90670f3242648038cff06ea04ec68b837f02a644d2355c0071a4e01d4689807902f603e42ff90490a0a34b402d90670f324264803914106ae1d540a98cff06fe44d468b45fb8512379c68e438b800e349c697848f00ea344c0bd807900b617fc07c8031005e0bc42fd8d1f286a07dc9a9909920ce032468e90070f420d5c09f854d201a1134a098d28800f001c03a8d13071643e468d438b8bea0e2a310c0751a2600a4310438b87165052310c0f51a4643741808d1a871701d4689838b0bf305fc691438b8062127c89d8075082a31cca1985031a2603e408f8f950dde5102003c49f0bf23e54377841518e6001c68d838b1a3e180ea1a9440871700bc1c582850c05001e20a8c730bf23e54377871d1fd617fc00394411a3e02b41c540078412422400381ea8bf3348c03a8d1301f205fc812438b80ea344c02d85ff01f200c431082850506346c6918d1d02fe01ec2fc838b2069188603a8d130bfe03e401180290196503c06680f118e6345c0bb902520363e5400189ec8c07124c697860103f117ee142802f284917e681090530246412c4684381a0920de617881fa85fb1ca43cc90a30e4a414c0d28301043e07ac14a875480eb00c417e8d2f070201d43a38d2680eb01d417e8d2f051a346c1bc828b1a3a007405e82871a3e153c3a482f1025a01d417e8d2f051a346c1458d1d034a007405e82871a3e153c0808d151a460d5c08183692796041407c802f18be291c2fc813f0e52428c10f823f03c2148486445f9803a01d405e82fd1a5e0a3468d82871a3e17fc7c08c7300ba50d49e581011a2a01e42a685f90dd6426424584871a5234ac8448f6b287517e62a6807505fa34bc143810302020a2c1b48d151a4634741ab801d017a347c1468d1b0a9e291c0d285ff1f0231cc0648031005e40ec3b4821f044a08fc30881e1089a17142ec8d291a4a0e8c218803f0789153e104942286f301d417e8d2f051a346c02e81011a2a348c1458d1d06ae06941438d1f286a4f2c06480790bfe03e4018874320a640ec8039035044a04fc245861106f10e0617e8d2f020a040ca2442fda79601d40808d1500f2041408185ff18be0bf468f8283050a347468d83810a9e363463985f90be2349a2fccd1b00ba123c84c943301ae34ac4048d168a9f01d417e8d1f050a346c0808d151a460a0c68e835702060da42a78d270bbe25e22a7c07505fa347c1428d1b00ba4f2c0808d1500f217fc1c086ab21320e2ea1994148703040468a807505fa347c69182831a3a0d5c1428d1b034a4f2c06485ff01f200c481d9007044a04fc308861306f315342268d2885fb01d40648105020600c40178c5f05fa346c1bc8d270c0644ec09281fa86f3040468a807505fa346c69182891a3a0d5c9e5943500f217fc1c58c7300b2123c38387970a9e34841c083788a9f040c082802f062a4d840fd438b80ea02f466542fd85fa08249f58c73067f105469342fd85fa12242478d2b0607103469342fd80ba50d49e581011a2a01e42ff801d20ce1db469182fd18e60fd468b88230cbe42ec69542fda79601740808d1500f217fc81a8075019200c417e93e51a4d0bf628f913b0bba20d2119c49b1a5101d66918233094608cc082810318be17ac19f90130466111c0808d1502fa17e468d8105020603e4018802f14f601d46948e430bf63e3468e854d212d01d60188233088e040468a85ff02fa17e468d805d0206041453d833f0f2e404c07c802f18be18842fd8d1d0d860d5c03a8de70d0604fc1bc830305fa16942a788030e5e0e2c0b0462180ba317c30886c30d0618846bf4e4380ba18443118d7f9c86347253dcc5f0e8e349c53d848b1a511d1e28f934e867f08cc22381011a2a05f42fc8d1b00ba01e408281030bfe317c3838747090e12146938d290a3e0cfc9a547478206041411981011a2a05f403c85ff0bf2346c02e84470e0e00a4011848301961d1c0178c5f1a5643fc0778d1f18e60824a0a8d27091634a453d85dd2072347431185fa94f7196c30fc61f0eb31b0c3414447804600a406694330196125c6954233804600a41198319819a50cc06584951a5508ce69781011a2a05f42fc8d1b00ba01e42ff84470d5640d481882330a06) (ReplayFast.packedGroup 6 0x8f624b83f501e631cc11e820903ce346a11ec0f3286a125c11e83771a3a1ba482b83191a360a3417c437787ea07c218cc00720121d2417882f5a12643e4689423d87ea31cc079849701060a2c9c3913900ce344c69384231a5a141403990e9264e34a489686230bba116c8dc41ef8276347ca1a84971a42109c2068423083231cc6938d2d1a4a084c039839f047a1ba482b87a920120bd407982f91a360c6468e8083270e44e40f78d1301664cb218cc0f3092e001c3a4933105e2344c09591390a06042c1f642f980ca17bc99490770cb6347468c86111e990bd62138c731a4204ec24b82f91a360bd40f342f9884e345c690813b1a3e31cc109943500e61ba480487a9047a1064692840d1a4e0e7c00382f91a26018c849812905e2140c3a483ed1a3a02cc085827104260e34a1a83191a4a00fc86a91a8863309c4a1a82f11c2a34640d4821300b20e3400380551d8a00d469483a500fa349c2458fe520ce08fc3cc837704690bf6003909285f30be440942f59a3e084c68b838d017a50d42f790770cb63464308935f09521ba405b879105e24ff4a188d22847b50d4145828d1a46347468d82f5040e1d2480486e9084e07c60398c7283df01840318c732252344a0f3c28d0bde35e209dc13b0bda349c2f78d1b084e31cc2ee84191a4a00fc0f38d2123b6345c69180d7203a09f437483b120124d5c68c41e7807e0e7c10591bd00e2344c37480630f52048c08583ee82770a1c07a8497174e35e468d813b1a42476c68b8d23056605e413e8635084e10646398d2501ae00fc03683b11a3209a410290e100c63e7a09dc423065234b47bd813b0d6221ba09dc3291ef62e9c09193c90c1d031631a826a80eb0e8c24687a907de177c68d85dd264e140c02f879d20ae01f400380751a3a2084309854d018a347c14281f9033e08941aa83571fb63452062c007286a1fbc0bf93f880eb0e8c24687a9201e0fba011cd1718e6008c03a8d1f1a46019c693848b1a5202b405a80651a36031405d848318be0c0470a8d19056609743608f6f08ba130a011c10b0046048e14390fe82170214694848b060501d603280748047345c6398d1f0216120c06580231a361bdc691838718e6042c05680b5239e34642f790b1016e4fca085c28d00eb346c011d17f1a45001e62f8031000e349c0858d15020e04240118483091e122c6978d290ac6187c2264023804607c468b4023800e349c0f78d2f00460fd463980751a2617fc02d81e702460c6409d85f92119008e0f78d2f047a346c011802903e2345c1fa92cb18e6082468f41f1824607bc697813b0632079c03a8d130bfe03e467941ef8246079c03a8d13047a346c18c85ff000e07bc693412383ce08f468d80071a4e01d468985ff024607c40f78d2e824703240f3823d1a36001c69380751a2603e40549433286a34ac68f8621050e0a0c0918d2f1a3a1c742ef944283e3079c11e8d1b00ea344c2ff80f90516348c68e817f060243aa0f7c5df1e12348a0f3c23d1a36001c69380751a26140c2828d2d03ce50cca1a83191a56347c064859b0c420a1c141858b1a5e34742ef88d122ca0de20f3c0751a2617e469180751a2608f468d85ff01f20c040f381ef1a5e04ec80d41ef847a346c0038d2700ea344c02d85ff0bbe07bc81a903120a607c20f7c0071a4e08f468d85df0c7e042c68a803100f601f41258d1d1a52126c2b1844d0c4a482a0f3c23d1a36042c68a80071a4e00c406481e700f601f468e8d290516158c2268d2f0c4a177c905824a83cf079c68f80bd047a346c03a8d1300b617fc00e903520a607bc697828b1a3a153c3a441ef800e349c2ff85df27d607ba0f3c23d1a36001c69380751a26016c2ff8287050634bc68e85df00f6079c468423d800e349c03a8d1300b617fc11e80c905120a141468d1d1a46347c697807b02fe50d438587b906f20dec68b82fd0a0614142c5859d1a590bf617e80751a2608f41428d1f286a348c0bf942086f708f417e82891a3a0a34697807b0bfe0a1468f943500ea344c02d8d2302fe1c2c3dc83790fde1ccc064838706f6508217ec23d051234741468d2f00f617fc1428d1f286a01d4689805b1a4605fc38587b906f21fbc39980c901f200bc17e8d17070e0e041bdc17f0a0644242c54379821634540038d270a9a158c4108d2885fb08f41448d1d00f617fc1428d1f286a01d4689805b1a4605fc38587b9051a34bc064810b1a2a001c69382fd0a061414696859d028e162c694854d10410bf611e82851a3e50d403a8d131a4605fc1448d1d00f617fc07c802f070108f60858d15021200c400e8023005200bc62f81f703f217a4931414789362a9a09fc58d095d04ee0858d15006200bc03d807d1a3a34a424e8623047a051c226410b9a4604fc68f810b1a3601d46898301027504fe1bc8d2f0216346c03a8d1302f601e40038d270bfe03e40118029050e111c09f80cb01ea34ac24390f9203504fe1bc9438827704fca1a83791a5e042c68d80751a2605ec03c80071a4e016c2ff802f05fa4264833881f0d5604ec3db87990a06141468e83551a5a128c11e86110c4634a41d184370a9a162c2ce837b070e345a17ec0071a4e01d468980230052120c24380cb1a5603bc1878c7322fe345a09fd43506f234bc0858d1b00ea344c0bd80071a4e17fc07c80310192)) (q (ReplayFast.packedGroup 6 0x1064692803f091e0fbc10f87b304161bcc0e640c7826e04ec69780c700ca0a146bc90dd21c2394c0428d1d1a52184c434423387e6349c09b84191a4a0e7c09d8d2f091e01bc19f8c7300b20fbc10f903104660ad46918d170506035c1bb4233826e0cfc6398c5f040a0ac45878d18843f123c9789319034a34648d38d1c826f031c693806f1a56087c69481371a3a020c87090dd1a36018c689833f18e617e4a1f86e0826f349c037833f18e634ac10f8d29219a1ec47f581371a3609dc46882330dc2079e17890d11a2504de10d8d2700de0cfc6398d2b043e34a486687ab0f6e031c0328671050a21d40f390dd0c5e3d1c697808104f6184c4108d150dc204dc45443f3a0f6346a10fcd271a56121c19f8c732866031c0378059000e021486e8d1b043e180c68e82771cc2082c87a8d211a5e348c2be94052062414c1f9881d0a060dce1788301226d087e063808521ba346c693848728660cfc6398059043e34bc14380cb0f36348a119c487067e31cca198059043609dc730820b1a42348c2be8301280a414c468421f890e0cfc639943300de016413f8373040a082c68c8d210722345c6918179035e34748c59405206250f20d7c283284d031e69381af21b201bc10f8d1b018e34aca1c833f18e609fc1b982050416346469082510afa1b841194373867e31cca1991d4843f436435f8dbf0bde34bc19f8c73018e496469541af81920dcc159848301920cfc6398059000e08fc2ff825504ba347468c807b034608141088d1b1a423de468b81731a46035c0bc800504f2419c38c90a3035e087c28745ff98be1b021b9c06f1a4e0cfc63980c71a5650cc1b9849d1a5243343d986f300e50dce2418d2700de0cfc63980c71a5650cc6c886d51a5e449492c8d1a818f032406380c321fd01be1b98d1b00de43d469785df0bfe349a301c283056917fe1b98d1b00de43d4697827f081a101c692849f00ce438419f8c73007e34aca1983731a3612248c5806c80df0dcc68d833f18e601bc73a82b31a5e09b414185df1a4e101c692803f067e31cc2068d2b286612248c5931f039b407469083911a2d01be1b98d1b0bba0cfc6398059055617fc695943300de349c03384071a4a00fc0e68d1d04ee069424f80cb010200b40428d15227634a428f84850742400468941cd880e019c19f800704a2438402b83f707fa4fa47c8406f86e6346c2ff806f1a55068610281a1007a19340e6873f0de117fe09d8d2f0bbe0c0a1b9c5dd050a421485391c90bfe34ac1b982b304d218e430784231f9d17fe2ee85ff00de349a2ffc2850639145e7eb81f887eb090415243b384ea40d219fc33f07ea345c28b8d13084e34aca1983b31a3e4d8c3b784a9890e05dc28284a900221eb21d9c421084e34ac1fa8d17082a349c81683b31a51145e41b83f51a2e4ff42fd85171a3e10842ff851f076517fe1fa8d17282234a22fdc0070251145e28b85919a4e153e003851f0251145e28b84211a49145e00390a1073e0fd468b848726c650cc696858f00be0fd468b80070252424c28182f11a460fb41c387af20621ce43cb90350312357403c8153280d143e0938d14895305dc282847a892f121c813445b9a4e346c22d8d19094634bc93d8d5518e5116e3e29438863b50aca17410b893e042c14284371af1042e24f8c5f1a3e042c89d85030a3e4f8c68986030dd2405c18e4447a8660a241468d231a3a34bc0bf807b26e90c769f881fa821750cc019839d074a0eb46928d29090a429c79c8d1d1a5e197c9a14005a7fa035c1788059000e001468f8285063a34841c18ffd0926042c6978d2b071a3e1c24384851a5a349c69486010a224d2a1c6c2111a3217bc842431d800a347c14293fd01ae0bc403283150762344c695810b21a6444c7f9410b81ea120c08590dc800b09e410d807b27fa035c178805905220014107838d1a3250740d3831d00da01940038037007e349476284071a52122c693431d870e1ba418e879106aa357218ec0070dd21bbc3c887390eaa4f7ca058d14800b4ff41788d1f286a001c6918387088e0c741c68315062e0c4468993ff000a421a223cd231a3a020468a870106ae220a18ed3fd05e250d40038355059a35743ca8799209e40a49ff831d1a250e3668f8d21071a084c0c08399122110de8e490851a3200f40788d1701ea34ac02c80cd017a4ff41d88d21042201ac82781f9214e5064a0d8d1c87630bc418a8d1322fa348a1c0c0bd20ee34641c586e90f520e0405e90771a320e2c3749057209e04ec695848700be03349938d29076203c48968d171a3a4ff4a0d43b19a3202fc05e8d1f0cb644b483c438b807a033480e806b1a2e083c0788d1e8703001c281850527f10dee689817f1f3d08f62478275286a08f468e807b06f6346c9f591d486f734b48e08d23062a344c282817f0f5908f613a9435047a429c9f58d1a86f316cc2ed42f9807a09d4a1a91d500d6346c374806520ae0be21bbcd1d02f2501217cc2751e9a475468e93291a3508f68ea944483df04a4849850f0a2e45d209dc2f901de31cc09d8d1f03de08f41bc8d1b0412345ca1a842306ee34b21bcc0bd0bde07f418a86f71a250be617c84231a590be609d8d1f05f2109c639823d1a2e50d41bbc0730dde1ce46918179070e16440c5431982f2507a17cc49703ce346c104842718e5) (q (ReplayFast.packedGroup 6 0x2406687ef0dd20bc405d80b9000e317c252806f1a3e03dc36d8d2106220c5c05793ef1a3102be0d38f8a80df0cfc63980051a260bc48be406785e200146898d2302fe0024066833f18e601648b18e150412346468f806380c61fbc80d86e90615018e00480051a26033419f8c7300f6003468e9025235e3e5469286ef18dd00160028d1b00ce01bc004806301e2345c066833f18e6016406382051a32348c0bc827d0fde01ec68e9045026e0dfc05740678012018c07a8d2b0bf6121c0334137800a346c19f8c73018e081468c806304a20ac2063c0051a360bf4178806f0f22002403180f11a2e031c1aa8d2302f209f41be40c7800a346c037900905fa0bc43a48d1d00c6411468c89f91a4502be0028d1b05fa0bc403787910012018c0788d1706aa348c0bc931a800b0bf4178806f0f22002403180f11a2e0cfc6398437062a4ff46918d21070600141aa8375050217bc6974005867e31cc004806301e2345c17e8d23000a347418a8d21070610dc0fa9289208a0ab468c9403122101be2fd8009067e31cc031806f1a3610dc35486e9019a02ec05c800718be0e2c6378d191a4a3f840d3831b1f1501be374800900c603d469585fb0a06033419f8c7300de08141058d191a4231bc69291af1a3a101c13b8d27090e15f4382406f8012033419f81f080c717ec0338d1f00de346c138833f18e608242fd8503015e1ba43d49009018e018c0f6801707e1031e2fd8503015e1ba43d48d1f00de346c138833f18e6082480480071a56121c1f68017099607aa057c33f18e6347c063806f9a3e17ec00480cd01720cfc639800721261ab418a831b1a42084c03786e927fd01be2a78d271a3e001c849831b0bf61ab462f806f0bd22c72037c791000e424c18a8d211a46002405e90771a324fec19f8c73007a084c13982f100120e04a188d2f015e4ff4037830f1a2d031e68d8209286a01ca033c51f1a4d019601f864c8013019c0328d1b04e250d419f8c7304120024055c37b1a450026004859080c7177c03a4009801234ac0318075827634ba031c33f18e6019c0328d1b04e20824a1a91d480130f9c03380651a3609c419f8c73041250d493d845b090e34bc0048d1d01060a2c06580631a2617e441c807480130024691407580b242ba004c0651a36069403d8487067e31cc0338271041250d402c8007001240d484690530a060dcc0f54009890e0cfc639806700ca346c1388209000e05fc689807503d61d2c80486e9211200240948503015501d60bf81e680df0cfc6398489286a087a032c06f051a34bc03380751a560a2468e807b1a4609b40609435067e31cc0638d19026e01941518d2680cb1224a1a833f18e607bc2ee91c100ca087e32693370de24fdc3b68f4a80cb47040d38065067e31cc0038037007e00d469283cb083a078c11e8fd083df197c10f8232826f0cfc6398067286a01bc136828d1a5e0a2468e8d23018e34640d380751a560304032800718be084c69082a31a4e07bc14285f3026d0a8e19f8c730bea042a0f7cd25067e31cc03382131a4250d4037826d051a34bc1448d1d1a46031c68c80751a560f9c1cf842b03de470418b86c483df0cfc6398059000e317c2ee85e9102207bc81884471a2501d60378d23051234741468d2f04da019ca1a833f18e6031c68c80750426348420684230832349c6929059047901d61448d1d00f6348c1468d2f04da50d419f8c73081a10646938d25091e0e7c01f806b266e1ba40be81790f5201d468a8d1707da34a42cf8503028d031e03d8059007a083c12081a300d61ba437890570eda3d3484580c705460db432187ee850b019419f8c73000e317c10782131a3234840d391c1062e04de02a85d9213e3e2a037c06500ce50d419f8c7300b201bc69590231a5201f41428d27026e122c1d1820f042604ec68c8d211a5e41dc8e7831504ea17746918d1302fe40ca142c06f282904de0378d2b00ca019c19f8c73092a4ca40658d1d027634bc30982f91a3241dc729889080df019c19f8c7318be01bc6938487026e17742f785f30bd234bc13a865f043e08cc10782131a32348415491cf062a192469183111a261844341817f0dc234a424d855f218d08cea1a833f18e6193401b8009007e00f44088d251a321ec42ec81a70eda078411f82a4843f0cfc63986e90f5217da09bc06705220cfc63990771a3200f4107864d0de21db49fa94391af1031e13783f480cf347c06380671a360a14037c5f50639019e09b8d2b1a3e031c033823300de12242428d2f1a520a1c04280ca839b4a0c303406f9a3e01bc10f8d1d04ee04dc6959433067e31cc02c81cd00f640d482988d105e2001c17a41cd843e0cfc63981cd041634842be8d1e843f0cfc63981cd040a087c68c41cd9a3e031c03381cd093e43820e6c1cd1a4204dc6958d1f018e019c0378d1d2072414c1f78377093e032a1bbcd1d010a223c1bb8d2887df347403d9433067e31cc02c82871a5e348c2be9374839b073468c821f1a3a347c037903920121ba409b8d2b067e4c7c63943778bce17b43178d2f0c262242119cd1f093e031a10fc1af1a3d073609b8d2b1a3e031c033806f067e31cc0e686e92012505c8938d1d1a5e128487041cd867e31cca1990b4826f347c20680c780de349c09b813b1a5e08cc0638d1b083234941cf833f18e6) (ReplayFast.packedGroup 6 0x1dfe19b915a8e9304cc82e8b130ee11c6e3a4877f0e3509f6366827c8f73194468247b18b6202ea3d0c3d306f11e6e24e84448f3301fc1314797826613242a090648f2b04cc264835a8f230714057435b8aa60d6a3b7cf7318ba148a3afcb0b141204345a247558d9e2eea3a5c9ad120e04344ab474986d60d6a3a3c2bd197909f64c88923066e255213cc27d04f23b9a0c1c9cb1322060c48247438d921b1c60f473f8d9a2fd230fc1750c3d143e2dc850e8bff0fcc2ff423385a208ca394c175255512a606f84a88e3f037c633471d8d1235ea38dc3311cb100962e2802485871714161471989164572385c4511ac117de2b785f6855315c415446f7890e44c2378c63b22ad1b8607a8eae8db7033c6c946d580724dfa355c53b11b911b6074846c80c301847e6467181ae3eb229fc5710a7d193e1978bde8b7b0b3c2de4091812247ca326c3a5075e13fa324c1df03c606a49c4464381ca37e2310c0e52335187e06893ce8c2b05ec9b846058ae2168a301c5631f1918062b8863709760f4c23b45cb8b4e14a42e5438b8b4e0e2c90692468bff3b1c08c45cb8b963e9a2fdc7270a4517e615c881a8bef151427d45f58a8a04a408291b48be715cc7df45e989922bf22f3c5a72475172e85587ce8b23135492f90908afb161c065454f8382070c59e450f8ca2341431786350d71132e03d905a833b03c40ce4117a30a045a252c6511f8912860e28493a48a0b9223ecee706ae3be222dc68109ae13647b482ec888f10c445f8614886f04cc1ad43f58b4e491a1f9c6331ecd0de6318837887e3084c67543ef8582206a1d9c48709610ec602283c326aa02321c6c1c90fe61dcc9dd85ca8717149c91543838662250a1c0c3bf015d095e2438814815f0af45f240758b6602bc31b837911c206a4028825700e90df62f7934486f70e541c98377a5961b120fac49b03e90dd668484531a0d0dce4428e4886db02f40ca433f848e090c75f43339202269c0868950863b039405240ad8f561bac1f680ad00d904562778114863742a47f88ff6862f03f47f34315843a4aba187c63520fd0c2e44681d701750c0e0e2926085fb3b6417642f586660bd217cc0c9050e0a0c80642f596a62cea154c66f1ef90a96019823504760a2c4f542a385460a9466482051d390a961078201198d0a8e74a8cc504123a4a144c02f003a0782142c635045e09a211ec7f30ee623b42e542339cfa3d1c08090a7064d07de2dc8021003e18140fb93530192403210fc63b04d507d61d3844c83e3075400741ef8e064e920f6c49108be11220f5c0850936032a0f3caf1139a26b429389ba82771a1c8a941378d0a1a847e7924906460e4c3388f412699042e16588de818f0f446ac40bb8c72176a05ac529245502c631a822f0c5902be2208402815707541764075813e02f40748fa9046d01be319863b023101ae074809e80cf18ec23e40658c8216ac3af4063997e39c41028e66807b03741d9402380a63b12004c0e704a64132003c45f0149001601e82f100c6346c0028d13000e00240118fe11a3245cc8374023867e008c0038065001100f619f8023000e002401e80659a3e03dc13a8074807b348c00480f51a56018c68d803d000a344c19f8c73000e02d405880cd05021c7c697806b0dd24f348b04063a87e001a01ec007288e001c05a800901720cfc6398d2304e643ec1408d1f1a5634bc01e83b1071a3482011c007001203c49b18d1e800f001400480cd067e31cc003806300460c3c03280ab1a35018e0338d1f067e31cc10480631a35008e19f8067001203dc00380230605018e0338d1f000e0cfc639806327cd019e03380070046349c0028d13001202fc05e80f501e2124c6958d171a5e12140328d291a360eb469183010bda44ec2088d2d0b02163c4b14067800e008c69380b3000a344c00480cd017e0cfc63982f100ce346c0378489090a34bc69483ad0bda101c89d8d250a0644bc637406f800a344c004833f18e634ac18780f51a2e204c68f40678046349ca0a80658046349c19f8c73091234bc300810a804700146898009067e121c2478d2b061e008c6974063834e002405e81f9223217bca168d26801f0b1c1764007800a344c00480cd067e31cc02c8d2302fe003c68f80071a360c0470a80631a31001e0078d1f000e348c01ec33f18e63f8468c803d0012001468980f51a5605fc066805926a63474a02904f2705003e003833f18e6003c107820900de34640d38d1a801f0024066833f18e600146898d2302fe003c8b18d1a801f001c19f8c73001e00f468c81a7001202f40fb400f800a344c691817f067e31cc02c8009019a40540038d23000a344c00480bd00f6000c0078d1d00ca34640d4806f00ce1ba480480af239e346a057c30103d501be00480bd067e31cc10481f71a35019e00480cd067e01ac6394065800e00146898d23067e31cc10780651a360c044404065a852001e6918067000e346a006c59d028d001e003800d00060bc40028d1302fe0024066833f18e6421c036400785e20014689817f0012033405e833f18e601643f790350dd21ccc8189021000e01bc0578d1f1a4a01941078d19223241dc69385dd092d001e0028d1302fe0024066833f18e601640038d2b061e03d468b8d1f0e820e1c67f8d15281a4f7a057c0051a2605fc19f8c7300b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x396e1608e5a96cf1a443498b66946b1b2451a4eb99d7209927dcc10d22013eb60e98d189f5318ec14e4fa58d0e18dc7b04fa18c6e455a68ec4df1a393e7e2f98f2d2551342682e810d1a121de27c8d0fd0776194c2224f8b8b320e5a7b7c6a70fd13da66af8193072d3d9e35384ff0d8a0a341934f5da75226aa7abca9b0a522a827a5c677064d3d1605e80c9098527a636489e89e8302f40504eb9a466099a381c6a71e8e1c0c75c432382520c8a79ec9a70a5226d279dc5670d810786019802103c13c263648a5e83df39f47a3920703dd3bce34484d50d053b6636493949ce3099473882669d8b1afc2d14daf9a3636bc0654ec38d923112760c4a320d928de3648a368a57272c29589b88a8315048324eb9859a0c9c9a6812906d200bc8954eaf9a36168a74ec2cd1cfa4d341934e95894635fa32cc6590cae032a533c6c714cd307626e8c1c910b22147a14e9389924b34832435b826613341ad4e7f838609226f3cde72369344e2b88d129ceb0b04727c21d1c9d39c602881e29ccf1a9c733906c8f1716a43c4878b0fea1d8c40085cd23a2115430d4e67a7423d1a730c7e51ebd396e10e91f69cb30aec45b4e4f8862133409992210aad393673982e49b8b4a0c34d92e10196064c2d1839701ea347c6948dc525c11506099854089ff3a1436244d78fe21fb497d41d589fe21f426c84d703aa073c01a4e4982b2205a721d0a70c5938f62c480ca9c774b8c0654d878aee3b5427d84d91c2d36166c3845308a236126c3cf3b08ae361a640c6550c790dd61ba916d08a2115c64048979c1a02542c180cb25924c5c44b4e179fb605c270ac2b504c5383e95180cb1a4643bc3364cd38882334a6f3c68125b9377604f8478846715fc3538e7d046605226e6c1490512003a6e2c67b06c136be0c985a29b271c9c0a482d524fd23b668f866d8ae619b22fbc5f711d920de2fb8836954f17dc5534b3b8bee2cea271c5f709c50dde2fb837688b717dc22d4d918bee4b422bec5f70af90dee2fb837a861717dc18541eb8bee07aa60ec5f7183936362fb9022804717dc0114d8b8bee3e2a3c6c5f70f19048e2fb81229aff17dc9254d7b8bee48026b4c5f7268135862fb929890eb17dc43a4d5f8bee4baa6aec5f724dd35562fb8ec4901717dc4054d4f8bee478a69bc5f7235505962fb81649a5f17dc8c94d2d8bee3cf2608c5f7182112d62fb84b49a5717dc95248678bee219a694c5f721c1349e2fb90549a4b17dc71e4d238bee3b02690c5f71b15347e2fb90fe9a3b17dc7b440cb8bee032a68dc5f71eb900d62fb80349a3317dc7ab4d178c7e1c8a68ac8050ffd344e31d90b68cdb17dc33643f39efa0fcc0124d098fa233ba59fc5a70d2a2cfa590d2531641341e31d907e8e3704cc38d4d05a6261b1267fc5b9256133ce2bc933c99db02549544cd38c661ee2124c2491b79282641088270b8e39fa3adc63b013a09a2124c2490ff50d662d4843109920efc504922b0eb61f3c1ac921891af10c446b4ccb8bee4b5a664c02f25d9331e3519170816308bc93380b0998b029c42a805106f10e1634185f7070932fe328931c993715ac1a04c678caa1b125e8d22f02510dd61ba8c7e9117082c70b48878c6e15c485b487f898e0fba43ecc6705d9219617686812539218659882ec90bb326c17648579bba324c1028dcc90a733e475c8ef3041e33a2426c56f0d8121162a48fce9083169c96c483d8112093a2fbd1790bee2f447bd45f790ba17dc4268349068e182c42b8853108a131c3068865108220f242ec58110b917de42e854710c2053c33c85f690c3182c432884d069215bc30685471f9e32fc8a488611116221c43f887d0b4e1a5415d8fed07721402430c84d069218342a38fcf197e2114420c8412296218265fc85d098a17da65ac57b0d81326e34091b491c715a4471486b840a38a2426c84d10d531ce24383ec98df153409e4c678d0213fa62fc639033519ae33582de98bb027410f4c53815201b230ac6db1fea18525f2d29d0d020baa426c6cf10992f7e1038cd28b970efc2e54bd18a9221725e0c5291f4d2e9e1078cec96a71a0c1af936c96774a0c1bd4b1d8c4e18b4145936c96271b345dd4b0f8aee140252fca4f14bd1d963b28e4e96172c2c0ac81571b892c2e00281551abd2bf64fb86e30ae240ba553c08101951d966a7815b02aa34ea124c76504911eb6044800488f705ac08c8fda80231eb4008847a8abf157c24d8c5c94f72f443678c5294cf1b2462046138c261c2a523cc4f186e300c7ad8bea941310c492b408f890a114c2579081011d27e66de87f722f527b62a189eb8ade1402476cf5709fd23861cf88e089c7138c90a48e180be123c81948dd899a2f02468c6c7171522167a2865f1e550dae5c08bd706d62eea1b9c88506e634dc22b8e4c917f016c02f8e3a91532adc529829b15192246244865f0965223e2d58641224522362398df891073d646268c2d0a4e303a440c88102ea05ec70b48819cb6383a437d391196a05dc64d48698c6a17041168628907314a44d543eb8dee36bc1f548378106474a41ac60f08223dea411cec31ad2090c76848219fa61aca40fc905021a255240ec95f12da14a44b04815a1860012409cf970c29204603d826f206920265338a6d0a5a298a3bfc1c5248a1dfa223c4cd0266111a3e2c6550c51) (ReplayFast.packedGroup 6 0xca4899875996ce1b1c35988270d921fcc5548c41188a395c580445b85da1a2c175835117062ef422d85b30eb243f25ded03f20852e0e2b7884d11924bbc2a180c70cf2160c6d78c810d8917de0e981db07ae17da44fc6cb113d229e60083bf17d121de453902286b329ec89f8b57177a2f245c18bcb17aa21dc5e1869906b14056859901511c523d648286cf11e93e260b28f88a2eb136c91447558eaa2e0a21bca4517760dac5c08437187d351e16081331a8d449e8938bf4a2e730a46048527188d45c631686270caa410a191c6a70645414e36786cd131136ae26f90529a8b35146d5800497a725b44bf82c122e113865728b5717a62ef45c184e117962f5434b8ff0a2e325b44cf89d9137626b434b8dbb8b4e131c6dd508d93be267c4ec89bb13862774266888e83ff42340ff516d8d9e2f4a73acc5b17ea2e046168b09148a30fc73a8bbaa2cb190422351639a36237211cc2390d892f5e90e8bd6a2c3319c11a512f8d9e2ef26a1c0891a85110e2218d978ca6189a6c7c0bf225d360e8cc8bd89aef365c6c18c851b2a363c93d8d769a8704cc6a1515d902a372a8adc3a923211b0e361933f0c4d309e5f78c27016a301a8a9c5a70bc145363638b7aa29718cc7b04fe18c660a727e6c67b08023f3243ecfe110f91c76354853b08023f3438e51498d8e14aa8a0c83913bd35560ca85a292bb35547c4443f92c2257c4b3895d12ca0e2c4b143b78d020eda152c5bf054a10fa89ec4c7276544e69e28264963b0de43188d5516393dfe25d86331efd44de2e78f35077e2fba89ad1192267277c895c6cd18422eac5ba8c431862311c160912aa25f44ec215512b899a2cfa894c6c913952fe65f3852d17b12f6e5168bfd17322f6c2238bf8887f10fc2015127877e303a892c3bf13594466364928a9a8f19046a34ccb8b12332a79bc6cd12d521464288c1c9a8344646a04e459c8a3cdc1808f00a23331dc1058d3ca2271b1c5285109a1f631da548ca9115693c5636489249a3b1a2c91492d31a3930762dc8c1c9c0b07a44804c1d9e2a307401a4e03a7b23814701471d8b721c725f2cc8d0402323a1e6cd3f079a2f92880c92321ff1b3448d50fb8eca081469e50f98d8e2aba877cb7521db1b345c0437da6a60df487e50eb9d4218aa874cf9b0b153dc63638f509def43544924cfd83d234f25d3cba719fa337c1048ed2974f3bdc5d38eba96333dc458c50e18b52111a6b8c0d7177e1cdc82786db00da00fc6b84ffb81a23fea122ceb31ade091477350dd93ba272636489c8a1b31b1c55950d58d8e248a869c599216d434605e819696b31b1c5ac50cd88ae2032864cab70d9a2aaa863cb0916071b3458150c38bba277c36693b6a17f084c108820b1d61228e4518dbca17700ec01c8004977f035c0c543cd879a2efa85ac637053942c6176868109f90ede33f83b6a15f1b344e34a91952210c45524e7f853239fa4c7d09f131d42ae07984c2a01f160c800900f0b45428e143865aa13f27741a48f7b0a92113622689da9f57316c3668c4a88ff1d3410c444d8d9a27220e8c8b908fe0f742ba863723fe489402885f703a2027c05f80e9089a3eaa84bca3d026630da848c3d111c502ae29480aaa11b0a3436244f58cce13d2844c5291641421e041807f04d14216010844c85fb46641dc82fc8bf31acc41385a90bf24a7a841d1f10ff53fae2d584c91fd5420631c81669f4f0cd459040ab83ae02ac7d344f183ae226c89e82e907960f6c6a740ab877202aa270c4f109c1073e0e78d2ea0f716a47f6507987ba238a837c639216d21764f6843d039e2172085c89b03ae042c46f867f0592219c05d4bbf977e0baa2b2c4d50ac941a60eb83d7015513a627488e8a0cf071491f466585ba19943594ae1852a2bd2405c29915c10f3e5f28d3f079e202a82dc98b0d9e274a82cc269243609aa82ad1fd130509c610482709493292452b81c31579414e7da9228a09716142bd481f903e26aa816c0df24f902ae453830b017619fc0554bbf8d022efa1f9c57907e5224607088909a6f037c816425781ae095a432cd371a7e21927f2cd3f1fc921862bb8860828700c40a14137868e04da181c33b06053ec601d8fb08b231a242c8411580920452824c0dd281140e631a93c6a0673cf44ec502d890e44ca22dd3c908b50c2e44d830aa0534a0c6b0480b90160bba813c5a9204d34de69f8d36a04f131c98a929e92e325c42948972a04b1b1c41c4d239a4605b2811c6a90802134c29d8bc4a037195c6654a8b8d8e2a2a80acfe105d93efe2c08bcc9f5b13341f74bbfa446353a46ec5250b46079a2ddc6a30d16475c8dd93a10d89138646e8bbe887b0f6468c92ee87f716ec1fd83c709c210f26f3c1d31f7d369e3648b7290cb219494e81db1f591cf62a185771bce21844f6819125523e7c85b8da70e793d464b583351245136609584d923692d562a18ed495173d44545833516a93c7678e8682a01f064c71d4839907226e251bc6c7146d40260868ceea0034b8c68d4ffd8d922ce27fac6910d262da27f9c2bb169d394629d88d484e309c48a64dc787b214026a3c5ab217d34f66e38d3d1a8e39427f8c5ab1fd710c472d4b678d1e2d9a7f3c57711853f965f282eb1fc30f641e48d4e9fa747a448544dd806213745e24fcd8d020b2c5e24fbf85920bb2507c6c9141d)) (q (ReplayFast.packedGroup 6 0x13fa055c60f00ca0ba473a8a6f0b96344c5b3868b0c72075c2788f3b065226a43ac8a77103a1acc41387cb01560bf45b14a7794ee40cc23584c9147129de0eb86390d66209c41687cb0ffa02ac17e8c1325ea305a3acd0250d8e2d9c35988270fc62fec22d87589353075c31c8b670e121acc41387cb13520bf40558c148b97344c4b88b6714ee172c5578b43168b1b1c5a74b43866a1acc413882d0ffa2d0c5d69253170d2d0e97a897c8b972e545d78b89176a172c5ce4a7796ce1a2c31c81d709e23cec19486b3104e20b43e587fd14ee2d0c05582fd17352d0e5cb8b4525ea2e4a53bcb9501562e72537c92515fe4de40328d1305d239d486c8b67168629bc567871b14ee131c3638aa094ef0b0483d83bf122529be5378a7696874364345863909e23cec19493770e362a7c51c90f8953f132454f4a398b560fbc3638827107245da38dc6c7153510de5e68e7505d20194689857f0d9630a45968a390e362d0c2d5843716d62d445a3ca1717022d6c8b28b70886f1d541608436968745b462c443783d216ac6ff88030c821e2421b4a398d960202519c6c71889226e15583911d5d1cfe3648b5c85d31a2c032863505d23cec73a889b0e7e30a45198a3916862d1c5468b60968f1a2c31a8f3b0de2074e1608883243e1b340e98c4718420efc89e4b43984a301251cca330e7e30a434580650c6a0ba479d8e75113643bc34586351e761bc4420c2c1243e13e451c8c59185a449c4204a398d9a074c6238dbb184113e627c8c4294671a2c032863505d23cec589873f9cea0194174868b0c6a3cec578806505d21a2c31a8f3b27820194174868b0c6a3cec5a3873f16ce019473a82e90d1618d479d889b14661bc443fc6b3104e1f2c3638a6724a6309c5ee85a710fd28ce34586351e76487a39fc68b00ca18d41748f3b16410ba673a806505d229e45a18b1313aa2d3422e8a330e7e28e2519cb4d151a220c6148b2d258e1b345194a8d951a2daa22ecb13169a2cb422e45c783720bba22ec45d21de30a496381331a7239a42d385c722563162519ca33188d2d366148b2d181228b45b08a3317f92c4e5898baa968739d41748af100ca39d41748a791686299c5e18a34968f0cd457f4a3596ce1acc413921f168e28d42d38a2f07de283a517c4c9098e28ba5a3cb670d66209c3f186c716822d1c1f78b6f1f6e2da25a3c5a71d8529e631a868b14f232d25a1c2e916431b1c3648ba8955f1b1c5cb4a7983ae1e82174ce750d16452c69782e912fe2754538c96d18522cb41608bd32066169c7f689ad077e267a174cd2f0d16452c73a8b6705d2206c538881d1ee229cc5908b5894e71b1c5af4a71a04a29c419a8a7314eb1b1c5474a738d8e2a6c55085cb155d29c616086b3104e1f2c53886c7184e2d0497e4a718d8e1f2c6138bfb1a8e2fda40dc6c713a50ba6345914b172229bc1748b45168e2d342e58b4285d32d9c345914b05d20cd415c8971103529be5388a7914e6172c537481b970a1acc4138a7509922c8440d85a7170d29d65c98d8f171d0ba6345914b12e22e2c194833505d229c453a8a6f03724b925c5c97116ce1a2c8a586b30d8e209c5cb925317152e463638bb0970b2e445cd9089170934be032889b9136075c1bc83db079634ba7d6c6cd175539d603290690c1d363e26692fc9a8f169c7d64c2998522dac34a8b7c98531a5c34c8c2890fb19ec2c8856910f9350e577902715e92c763638c02956f26fc26486dd13a216ac4e740658c1e2adc03282e7113e19ec439837a956f320403282cb163a227c439857f0d020b24433911f0cfe176c31b8ab69a833e945e641d1a0f2074258ec2cb059219fc33d86810d160de41ed8b1c97872f0c57f4c578e8633bc90f4bc3866a4f02521d0b50c1d1c6e3658b7f17aa1c6c5214ab7956e39d45c1cbc313b92ade7b88b828103020455b4c3da39220ec0fe4a8d8a4e2dd2519c5a71a711c6e5dc8c3d0e36315a39fc527146502063678a8c80cb183c040806505da1cfc640d11922bd20ee86883968e7f1a2c2eb8f3a88bb29143668a3883a71cfc5f44081810200ac00d807f017218ac0fd81951f020d4441f8d411075047688280511b1e027a032c2ed0372047488c89df22560bac1a882ed0372074c08e8bbd2232019422e8c8080cb277c032893c88bb0bac1a88637216e0f4c176854b07764d2c22e842b22063e8c1cb4c81927a277c0dc868b0af61b043188065a13e1b34032411d823a183a4c7cbd313a904760e982eb06a20dfc1948887023a2e0c4c78e751787241c4ec897f12da270c6a3893c97072e0c363914097072d9c35988270fc61b1c3ac8367138210c44ce445b981610c45ec411d83a60bac1948351110e0bb491a91c10d16116c32a90431f220eec018842d025604745c191410d8e2f0a5c1d23523822e0c5e1c99f120e25fc4b689c31a8624f25c1cb670d66209c3f186c70eb326ac4e0897d2412241222dc63121fa410c82280bd1eda0e5a0e9c68b05d60d445c182ed0372074c85a913483a70bac1a8868b17060bb40dc832903a644cc8a4875883a70bac1a8845b0d162e0c176832903a6076c1eb8d1909fa14945e1908c80cb2aac6238bab053201925e1cb670d66209c3f186c70d9228dc4e4874317ce30bc5d4813321bd116e176868b05d60d445c181b908b62f0c8a491329787) (ReplayFast.packedGroup 6 0x2b445b78f51043a10c4414917688bb0cd41b386c7168228e21acc3590d8e2f621acca73097e1b1c2d58bf717f60d6457743cf91a2160434589af0c6218e41ad8aaf168a1a2c4d786310ae6064419a86c7176e2e8c5cf852922ee209c3f192ff1eb50d6e9bb90f914ea2d9c1ad9379153e2d9c88986c715663fc4551435b9532292c5318a95152616ac1acc431099a396a040cbcd00ca0d6c36583cf06b21a8c80c83510d1626bc6898239267202021accbcd08ba0194270835b0d9616041ac445d8c120f3a040c45d010113861a88fe4879b0d441e643cf8c1e35047df83ce87ff152c0f383fe879f01941a883cf06b61b2c278913f09c10d6e663835a87ff49b480c8bd706a20ac457982991e550d6e5e680650d1626bc0fbc6310c1d075e79a8f250bcd025e0da8d0480cb019444f8581012e02e430381970729025e032889f03ae16041ad858525c618242c486a50d161ee44ef89d50ab63f340fb8e3d13ba025c1ff455b80ca227c0eb858106b61ee44ef860913aa4b8c345855b13ba17e41ffc3ff12491ee603287598b0244620fbc4010d4a19443198cff03ee21a442840978c76357c7a78097217234122fcc6a50a1a38f4a1b8f4e83b72b7456c8adb15ae13242fc41d780ca16043ac860f113e01941ad85850d4a379c0ed8d0503ae1b1c5c14759a252277a0ebc1d71fba1d5615584fe83b7227c1ad83d31f42019431585810f0216cc53c8379054a076c6a78d1c86b70d6c4ef806506b616049de471da7ae0bb232ec5b90ca2143c913455b8ca21c8a1adc35b0ab601942c086c71eba198c43e455b80ca227c2ad858906b61a94269853b21e61c74461902310ee0abc35f802f051234146af82671d7203941cb455b8c1e0d6e03286a50b02379c30481fb0d560d6c2c28d050af60534837855b0cba1d5462c8c5b187e2c245c08bbb148a07a409990e48eab1d543668b748eab19743668c4b188e2fa461884310eb119765588a6d14fe2ad454e8aa51522294c34b85ab0992396a2adc0650c121aac2c0835b0b0a15ec83783bb8d8e0dae6d386930d92272490f8b01188a2ea46178feb17cd0d6e318904b216d0ba610d842d077502ae31a855b0f71019617480650156430a0e9c63524261ee2055c57f06b6074c17480650156344c66386090eaa0dac4ee8841228216a466385831a26112432e86e7138519760a6865c8eab2ee45cc8ba5171a1b9c5d9435b80ca02ac66385831a2611240e982e9165a0d6c1b589dd108249443aa8c0e9083344c4cf47558b52053459692510cbb22f45168bfd17b6400409984310cba3a321b5c0650c120ba44ea435b965a2ee45cc8b8d24a218245d941d380ca02ac17490690ade15fc420852510fe074c4548755187e2e045228c2d06d60d6a3aac0ab1a2601942bf8cc70d9e1d52454c0650ade22a23aac75516ad21fe46d900f14f5210617480ab1a26019466390690b0611240a6887f1082074c61f8b81148a30b462d8bf50266133416086990b524b02420c2e90156344c032814d198e160c224906910fe074c032814d0156331c2c18d1308921b3c4568969142e2dc44208b5a915b15bc03280ab198e344c3aa8543115321c48074755858244bc50f8bc917aa2f2c34c85a90266133496041d38ade22b40e9875490ff31445d98a3f18722fb4420c1330862150c74742e985d2210443f48958d8e3fd443ec6c915fe4f0490f8c411f4e2f9a2adc55b0d8121062bf82e9204a02ac6898065198e1824174887c871728bc51284cd144d0ba603291190d96150c2b79121201d02ae1c582e90156210403243ff87fe2c0a055c0ab05d221fe1c580650c1227240f386c71fea3d44364921f0e86310426385f885d30e2c055857f10fe0ba449289dd0afe2cb44ef89d5112a27f473f8a1a912b16a44dd89c312fe25b434c8d3890ff0ba41c580ab10fe1b1c7fa8f511072276c3598827104a1fcc4e98dbd0386350a43fc38b01561b1c3318f511072276c54d8aad153e17e243ecf7122ee209c36387f30fc6276c43e91b311d121f65d89097148d0ba63048064815702ac1c5806505d22106304861993aa277c492893d13ba0ffe0e1829904923eb2174c0650ade0ba41ff45918a86031a1ffc0ab0716019435182390afe05341ff82b106a2406422ec9df0eaa1b3c5728bd50532087478843ff8562294c55a8a7f13e222a4552821d026639ea1c5ccc700c902ae032838b07fe182435180ab0c7e1b12055d3c122921a4c53380ab104e201459086c90d8e27246cc8b00886f1a8c2c8901487ff01941c586a30b7219447298609086e162c1ff849b0a1e482a21bc87d1de50e2e2b786cb05d321cc0e9c543201d02ae5e186b280cb39d403280ab0c3210dc0e98b6116d62df45ba8a8d16f20e2c22e86f116b5074e0328e750156186421b8b1305d23eac6148a6f0582074c31d9157165a275422e88830b5245cc32088b083a730a427c81d31081186605582e914de39d40328d1313ba25fc30c89d50afe29c23acc8951a2a4bd230cc97f0d1618e479d8b2d185227642d585cb168e2daa2e5c2c103d216ac6ff864113bd02ae0558e7515e202ac9e08e7514de0ba4055843700ca2c8490f8b67066a0b0443f86b30c76455c4128a35156d10de53784371cea0ba4032863903ae41bc2a581e7187a379c9629105174e0aac156888d0c32))) (q (q (ReplayFast.packedGroup 6 0x95635390a1064d08be21385a283e30c748db85a28283013c7c1935880c3018404dc343113d01964e18431133d018603280610102161416386a51d421a2c943800f06a216041b08363207e17fc0d481410e46162471e8d8b1afe49dc93f9075281e143428c842a810301942c2806123ae020403082c711be08bc032868b06c605240a587230bd636aa040c06123ae01943528061058e1a2c1b193a10e45019603082c71d421a2c04d836106c60204564814105b607c41158d5d04aa4a0435180650c1d09564d7825520c50b6e03082c70136020456482db062a0e5c86d858a862b0b1c564928106c604640a386a31d42063409c88b30c1d0b6e03082c7013602041b0906300124aa2141c45708a2359a08ec6c71249046e663860e8103018404d811b0102344c16383610de2003c12890e9072d020600782830b760b1c1b183610102152c0a3811d1d2e4afc41d411d9d421a2c64d82311b9a0f4c0a484b50062047423c4081910e15fc04042838b76290a08dc061058e026c1b0811b05b6096412883970d161b0416383630506434c2ae857a850721349c690e88237046c8af91190237018404d82db062a046c2bf82c706c20a0c95f83631d421a2c86d8daf1b9a05240a586bf0b6600c436186828237149404d80610afe1634163836105b60c547d1928707220a441949235037216ec1b18f4926a60dfc0d790db01ea37340a48031088a17641ad8925127a267c4dd896d13b2241c1b98375011207a408d8d711aa10d6e8bb86c7105a1d3c4eb896b1a62248a18ac06105b6026c1cb8c81058e0d8c345857f032637342eb8f6c86171b1c5f342db801e018214bceb719ce080467b41d58d46183a0dec56b2189042e26b8dbc81370f7c0304081858e37341b1406587960c2a030c0810b0a042c04086f103aa01940858081037a3e842bf84370a96026c43986a300c20b9c1bd40619f420a24971868b00c24b8c35186c50cae0a5a030c3fb0d463e3c03085f1096a362c215409b80ca02040ea81bd10e6042c1fd92e301350a5e2b08faf0195026e1768d4f2606026c1ea84b5031a11e421c80ca83ab042c0408fa10c1d073e7c782da837b019408580810d960f342bf83fe8273195432980ca821702042c2810b00ca02042b68139062a050c0e781e7052e075494d81bc83ab04e418a810b00ca02042b68143039e079c14b8894839f34fc0ea83d90792073c01a431580ca0204345863522850a5e03280810ada41bc09cc0810b0a02040328297027215b45944139852e020409c85b90ca215fc21b835b062a482c1f384f921de487c0f389cd0d9a30b489386990a110d6e04081390afe0a5c21b81dba7821a4c0ed43158d464b8c345850f0abe3c5a14bc609027106f66008c43189630844538b0c8273183c0de813900ca02042b690b710e6042c1ad86310b0a4324589831521da0c5490f8c291f561b3462c829718590c566148b75188e30046258c21052f131c2e541bd837a183a0edc1e70d8e21f20e3d1c9072d06f6032813910e6042c1ad80810ada42dc318858516421b1c7a886c916ce307c5b98bff188a31242638a3882732f34085c57f0103042c04080650d1604e42bc916b1d8e0d0443981bd0c324b8c2c18314837b019422e81398216277c08593bd010201947068139037a4b8c2c18c10837b0194345880f135d04e604080650e7a16042b98191021604e45a88b5b16e22b4c5b5881d037a2dfc10e843110b61f9c3f588010f1e05b430d812f23d906f60858ad316e2019439e8b6114da1a2c4d786310f922de209cc0650216160439e897f124a1a2c4d781390c7a18241608b2d1852270c4ee89d90b560fbc23887ff08624bd45fa413980ca042c04081910ae638342c0873d0d1626bc3188cc70272458c4c74139a592195409c92a882173dc4345808100ca042c2bc83411d8e0a5c0de93c10af2064429f8591097625a446e917713f2209c3f181c70386298c2f48a64838f2b342f48aca837b0a5c3458065021615e41a0916b1d8e113c1dd84bf079e2bfc0ed89c906b216a4160869322ee27e441388250386071c0de87f3100a0fbc3be88e91d164d1c26786c915ed076e57f869313920d640ed81c313f10eee04080650d16042c76388730b060eec25fc065021611768b5860e852f1a2c0408065021615e41a0916b1d8e21cc14b8a66879f1a8c7f3858b0cae1b1214bc579032214fc2c884bb11ba45dc2c188270fc6201414b83bba5c60c5667680ca852f2c742f48c3717422be461983151869042e364810b272a0a5a1acc6c71eb90bf668b85e68217042c04080650d1626bc706829725c6160c6088cc70c790a5e085860e8273160c33b906300120adc010900c82171824085813906b20194040862b06b60eea09cc35900ca0204315835b02162bfc59083cf0d8e3d7409c82178d922c0209ccec30d9230bc5b988cf119607a419a84c90d1e18c48bb8827105a1f2c3f183ef0e9e466417e8fc708ba16b42d78049037204e436b8215042e1bac14b806c88bb18c42d984c90aae0bf42169170879f019404083590c56487c1adc8650aee17da1acc0650102160439e868b135e18c45b386390ae606441ad83cf06b212fc8a6845d1e7a0cd48bb88270fc61b1c5a08c3b17de4bfc7af44bf8d8e315222ec6c7180d0d661ac845d12d22d642d5881d0d8e) (ReplayFast.packedGroup 6 0x4ec22ddc1c91cb116de3638a608b631abc05d811b0b61153e05d8a66850b02ec53380bb0aba0a142a785810afe07bc5c882bd0d8e2c146278beb147a308c7278c3683df0b340f782328a9f02ec142855d0d5e01842d88acf17221b1c5828c4f17d628f45bb854f24aa087404490e68b6315fc7dd8561029200bc00e8031252640a22d6c529098e45a22b0c0611fd11576663851a850b1abc03086c7167902c68d2828500fe02c22acc6890ab102c60589305093a357a2acc6351099155e0e28ac68a5b4614774451b8176143e357860e8a1b1b1c40f408f81aa023a05dc0bb0d9513e6086866a88e33adc14b8cd88177182405d43ff8a863aba193c67d253902ee19380bb07fe41b476090a287ff0ffc831911887ff18241ff8327017611ae353906d1d8213fc851883a87ff232430483ff064e02ec357906d0b0215fc119863f0e1211ac819847112e216ac89188eb02660e2a1ffc8c90a1a182427c82ab064e0ffc05d450d89f20c9c05d860921b6428c83644f989f216741cb44f9864e02ec21c868709f218e47c586c089f318242bf906d0d4e0bc411984ff0472053405e828d014a35f49ee8df11bee37647008db31bd6080441844d78b021c0a267c7650f0e31dc9508d3c896f355c065432186424ae2193c37907ae4f2431880bb064e12dc8fc8481827241b2193c37907b64f2405d83cb1a5a18c430483270b661a1c267928d056612043538f910d064a9c85383ba899f02ec1bc84b7079612048368f9124ee20da25bc3270c621a1c65a848181760de41ed93c9079634b431885b30d0e1b0435385590d0511c64ca8529132d0c9e05d93c9064e116e8368ec11ed204e21dec6a706f50dae20e936e864f02ec31886870b660de49e48f3b06d60f6c1e585811a5a3e443538bd10d720c9a1b5c6310d0e02ec4d781679cce39f205dc4390a1202ec0afc6c712d502ee1de8aff02be02ec1de81670aee4f548a441a18aee4c220b3c0bb02be0ef422d8c5f0a1a143a05dc6c70902059c31c836b0342057c22d82bb0d0e1abc25b80bb0b6226bc2388bf8896f06841b584810a4a057c365845b05761abc25b8bf90c1211c690f86930a5a31246178c45086213242d58470896f10642f944818d8e057c0d086cb02ce18e4343836b0d261acc4d788270f96120425b83b9017619dc2db85b11a0a1d5413244b78d5e1b2490f9199185d120624083b9017619fc33b85b11d11120634986b3104e20143f187cb090212dc6058bfb086215447a98667246e2fda25bd199138112066c18be28343059c0af8bf306b21abc21c816703420dac0af81670c7216cc1bc93c923f204e49b4862686d7059c840815e82cf1b1c25b83bd02ce1204357860906d512de22d857f096e143436385851eb112de2bf850e8903057c0b386cb087212da0b3c15f08ba0de41dc845b02ce0d6424041678c62059a240c6930d66143441387cb09021b34577919915f512068f58aea88bb18c434389ae88b710e482883bd8872057c365835d8d5e0f021a6c6c7164d0cd63638b2a82bf057c21c8fd3066a057c21c84f8866b057c1978439066a242a126c10d11ca4814359415f8d8e25ac28d86c7069a10e434386af02be2a6c5958bd9243e093431c8f3b17f6116c1ae8609180d0d7615d8c0b0d2616ac2c08bf7099a11c2126ca2b18162bbc92a808903821ddc3b1824d043608745cb8fbb0afe4b7c1b0415f88721b1c4aa851b0d8e057c482869322161dec417835d0d650df62d583bc86bb160441c415f8d8e0d3428d8439146e3ff4357910b021a1b243bb877915522f9c62487630e621f4462b835d160202240e0815f049a04bc10e8fbb17510d76343863920961b021a6c4390a120de41dc86310a3610e4343835d0d8e2c4450a8b5f021a1b245b9837d069a3cec5a78e9316dd0df6363835d06f2146c21c8b1116be28543648b73021a29ac1dc8ad103821f4c294858116d10d761bc83b90a3610e435786c90d8e0d7490f8a371672133c2a98f5909921614617435d8d8e1a4c1bc8407083a0f6c1dc86310b664f2428d84390d0e135c1be834d22723cec10d822d10ce0d7422e8553090228c4294930f0d65154e08692cd22151176262845d16810d765158b9717f612040998bf706ba13342a9437d89ae1b1c1bc860907720df428d8cc50aae15744f789fb0a1a14a42c08a308abb0aec7dc85290ab716044dc4557980e2a6c5ec8aef145607a40e080891ac5135e3638379080e10741ed83b90c6216cc9e4851b08721a1c5038b2b09ae0d3489c8f3b1636086c1168b3310ce04cc240835d165e1e243e68bc089af2c9c5038cc5158e022426b453f9536442c4f7451b91924462287c6c90d8e2c02286c6931ce64952284cfd3066a13e619d893e89e30af45a744e1872e3e6c69244d7903e0012267d3c1065e45dc4138a370ee60cbc357910b243d12fe36492748903137c22e434da072014c14241a1847e0de42e2841d083210841a68bcf06fa3b5c7818f430342340a22ec6a51e390d76752835d05822c4221cc6af00c110de6f08c95040a373a1ffc6a709fd0fee35386c5077649fa1f7c4b509010f7e4608cef11750f3e2dc8651244d0f36882842708f10eee353835b8a360c9a11dd16104750d46041807f0172030470a4343805600b42e1431d805200b427243158c6e47d216dd3c90271)) (q (ReplayFast.packedGroup 6 0xcbc0f8823d13921b1c6058a41176e34242c08c2a847b3954357823d0d8e1b2451b921f175209340868f590b0a1e5c617423d8b021b1c33181ef069a40948bb824d104e2d7c3b9823d0a7d0d365158a19146214a42d68a0922ed07c60f89050865f0cbc1e7834d13910f3e0558591065d0d367f080aa865f0c2c19780ab0d5e272436386c9146e487c319824d0aba3d649cf9353079d0cbe185905082cb15c41a0866f0cea18cc1b183610a161b144bd862302ca064c7c4847723420e5a185c1f1065e0c2c3638aef049a27ea197c38d104e198c18586b283e315fc0f8830b8b0240920f8c6c722ee2cac599882709921f2c40f84f28157171435780610155074e0188148816b1b2418540ab816a02ac0e981f10a9e06e45ac82bb0d8e32f45f841d3998e02d405581d303e30cbc5ac41d38a9e06e45ac82bb116e1b1c5f740b5869a02ae3658509016a153c0dc86af27621b2436381d303be4f0457f82bb247e4e7445b877b139231144178651015645dc34487231105074e2a786af03a61a242b781df0d8209742b041ef857a3fca0e9c54f03721b1c0ef81d303de25ac15d923f197a1ddc3fb85cf077e302c3288cbf03e107be6038b7b210644da0e9c6c7116e3cd415d87f90ff62d7c3e8877b077e13e2055d2e30ca202ac65f81ef03a502d62db85c90b6e02d451b854f037223cc2dc82bb197a240a05ac0b50b930cbc47940b58a9e06e451b80b5247e1b1c3bb87f70b9e0efc51540b594160efc2e787f90b021f4405a8a0c8b73153c2ac81de8b6f1b1c503454f8a9e1b2a2b2c2bb1fd9157635886c727822c042dd8c448a9f153c3a280890aa74ec419d90d48a9f3dc4044451b8ad21592278c32d20cd110e2df844289c34b3c03044c38ae6383a25bc061112d11ee3eb8dc487831a8c80d42af8ae6348a142c0b91ed1076e0e4878a82871a9c74e40b19c1a23b2044c0b103b602ec044851b028641b41438ed91d8238346084143a0da194414382b30c7a0634073814325524a9c32885e502e611ec35e9150828741b432885ef0285076e05880891d82418c93b851b25c612da0a1c5850286450c33a8f6e83ab1abc030834e81630a1405d80890d5e01847f482ad055602c40ea811b0782138428d86a30cae076c1a7837b0052408c2c541dba56a130c36381db1c7a21d400d802d00fe181c15788b5114a0f946c28e4489c31abc03081d525061384351834f203513863578061050a3fa415580b11d0a07521e0c56d1d0a195c9518d7e823701841e040b1850a1abc03080bb1fd20ab4058811b0ca218ac09c428583aa157435780611fd236a486d90a30d46089e1a7837a83df16e432e922727324cfa0edc6af03b5075635780bb02370754362408983de2bfc05d81ef023641b431f8ec1011216042bf881b0a9e0a143638a7d13de2a3c5598aa121c22a8a0f7c11b20da022427084f1044e154c0e286c70d922ea415e88b7197a07ba2a9c5f109e3138408d906d1d820224357806101760a1436384f1038a153c2a988ab0e8e239a2a9cec11ed2032c971860e8a9f18d422d8083003644e2278d06d1d820a142bf863f113a2c9c5038b1b1666116c09989530b5223aa270c0bb1035089e760906d166a4f447a382cd1cfa357c113872709c23a1413586bb0bd50a169e88f4704673da441b411b82362bfc08d80890d5e153c1198285038a1b1c36493c10cc64e745d48b4918922f9c0578821116e0ee41df8525188a487c78d86510e46074a142c11b0be108ce044811b0a9e1abc0308e55278241449ce89c88237022405d8233159e0a1408d86c714d629f44f78a8f09e215642c08b5515662a8455185a9099a04cc9808e6089e327bc54d853f077e1ddc2a987f70cce1722142c6af00c216da119c2330bd2172c0e286c7050a17e42b785f7104e45dc29284f112d2239c15d88b7201e3152278c1c5273a13c465e45f7838a1fcc3b98dbd0bed17e60e2896b273a302c5f88381176d0a1605d80890bd21abc14281f18d5e07c211ec1c50ee608f483090670ebd17de833896883e34b5431581f08bd3046c04445b18b06111e7b480ca850b194430742338176022435786c711b207c603085831abe3fa208dc6af0ac24a0c2c18d5e81131abc03082850b6241b4044811b20a22bfc0e286c70d922c045d482bd25ee22dc0f7c9c90ca2311208dc0bb050a16c4044906d0d4e1abc0308f471cfa086c9d085f11e121a2431f810b18c2183c3289070811316c4836863f050a16042bf81ef029a046c1199113071a072441386c722ee2a8c53e89ef151e14947ab8133011215bc0f84233850a16c4836863f0b0215fc0f7811b0d5e02ec363855d0c1e17a443c88991189046e35780610176046c22341ef8afe41b4119865103dd111e4a985a90bee17e44f081c314b2296c52e844714a917e608588a3043a2c542188b168bef2afc4f98ac11586111c55d45b1850a16c42f88aff038a1b1c36493c1273a0aec4e488b7198e31122f8c6af00c241422d8c2850b6221cc28d85cb0bd217c42b7857f029a444c1c681c9104e1b1c8bb8a7d13de2a3c5518525011204cc0f8c1f11a7517c688981c90d8e2a6c53e8381151d17a62c192e3050a1b1c2f4856f12760e3441391770a4a36ba2f4c2850d5e1b1c0e285e9071a209c8bb8581228117a65738adf07022bba2e5c6af00c2) (q (ReplayFast.packedGroup 6 0x50143858ee70c463bfa259c0ef1e021ea437b850301ca3a7c0738eed090e017c066926509663bfc2c681471cde01e439f4789847e091c1218eb31dce01548d64787a09e1b6a3c2c6e90db506c6671820d03623aca3b5c0ef1e020334257844f1ee603bc7808c6b11223c142f688cd22ea4d2a3b1c05b1c5503ce0bb8ddf02b6318c80f40ef819a03a40778d6f19c600e4079806c8ebf101c77e40f381e63a7c3a386ef0e7203cc74f80e91ade03d477680cd1bbe056c0c28755870e3be23a3c1791df11d162068efc8e7f412477c473d8a2638aa398d1891bbd1c763df873301b2163c0c5829f23c1019e04d806714d1092615e81c9049232f4148871b86520e4a2e6c8370d890b6e16d865a85d341743b88fc10f0a39741748ea489eb17343e884f48e130d24444470381ae41f2378cf0f1e66082468846c3852e2e9a35ec7af0f0614d2225c563267d0fee367895487830f048ae407b80f61f820fbc11902874e5c09b81430d0e183a0a1c1430d824e5c09b81f682872cd436186bd059a182422583fb02851b0e9cb81370c1d1aee1d58f6c8d730d1c1de4027804e3952358c29903d241ac92a438385320e0a334c1c5257a1d843ba87f524e619a48e64383838236b2195c09b065624fc1c1890a8d27160c71d468fa17601b21b4cd2b06d119ce3418f8f020e1e32039c0d700e519be07292328ccf0a342f793728cbb017c03e848b2069157604d8a8b2031087610e8a57163e0704571420d841a3352220c55d0a510aa6305806081030204220876b0551147628e85191f1d194e2428451105518be01f806d275a035c751462799923e3a2f4c68b07521c722aec6270bd224aa14bc55d0c5e194c10082970a0a3282329ccd90a0a327a317ceb7041e0824778462785320a544c8455d8aba141470e886b1949186e2158619893e4b9a2fcc9b90bef1b3c4c245f182723f122f5c25d0561155e36689228537155c5268a8305362a822abc55710162f1a2f4c295053e24ea2e5c63d0abe18ba2e4c0c9219d16e627281ce8b6f381447945b1a6a6472413145ad9dd211122d0c0ef26551586367892a8abb0a5c766455b8d3613fa2abc29f15c1154e88488f48a7f4d147e245299222145e367892289f301042d044f38d4e0c82274c8b90175138e9d5893c8997311c6268c312576223c6254277834a09dc26544b79616397c5858d4b1b6112d679c8fc48897429c1b0443b9a5a138a1ffc56b1a0d0fce3668c1a87df1a14763434d9b82001219ec56f07fd0cee49e899f0e9602943d68906855318dc2d98379088245c213ec33b123507e60fc8cc90a2d026e13e809b04fa0aa4438827d07de0cf213ec329111209f4060802b0652182c0fc834c84fb09f419486a10a92053a13ec3291fa20ca41de827c866f0cdc2ab8a50866f070c0e48a6084fb09f448d8989066e25321f7c32907790f4607381728783001440a82471bd9083610683c0879f244c1df8914878342fc5ef8cce841b0834101821119c10a7614e8909038a249a191c02f059e0c8a1cdcbd11f6a04a209bc2cd026e39f21c0cee908950d76760858a869b404495c43358a8a3f3a197c6cd13ad0c2e367898c86070b3459a8e8885d706d489c42a98aa60b1419482ea853b072497c421d8b8a29220edc21d03b64e8a128c63b04ba153a10bc6af00c2154a0f8c0830f3102d603786ca810318cc2bc8673053901be21c80678a12020405a857900ce1a247be80b501021abc03784b7255101be04080670d1202d41f988730d5e094403786a506ee3fa2037c067016a01bc33c83d1233901be36284a32122162a033c081016a15e42e2806f0c763df46a491fb0cea085c03381f0842f142c74a86c483e315e431d91fb1a9207c41bb8f3e83e3224c0af8c5c80df07c404080b50af21abc2e281df069e01bc3608f0918d101be357808104a20d3c2e280b50af24a8c0f8863300de0d6410b86a51995085e357834f03be15e4951854b0c1e1a8c97183c106ee08e425a88851e32085a033c57925460aa41558d5f096a10ec03342a98c7602742bc889318ba08b411481e307aa0fba14ec44116c9094635791e483e30d740404145813a4aa205ac0810d5e171404480ab037247140f88145016a1a242bb81cb04a214946c342518aee45dc41387f30b9e0ee44718e16816b1abc04080890b8a02ac0f881450372414436386c9016a487c1c08ba8828b3fa494182ad055609441b083650cf638f40a2928083e302042e280ab01121abc0f840b1a0c60aac058423d8066485a0f8c1910ae60d3c0b9825b0735057e0d48d048157077c04440818102142436580ab01031abc04040ab8156057c34485751efa08f40f8829d0d8e1b249e08b2316010a76828823d815616440afc1f10d5e057c14e921f047a0cd4197429d82be414211ec5a90d5e0a74507415f82be02ac2bf928306160aa497085b082bf07c40af823d06060cbc364939d152e0cd615d86930b52442c12687770ee21fdc27486dc865f4e744f44303847a057c0f88a0f0e7e16a4357829d821a09341818808847b41440afc1f1047a057c9ce871b05761a4c2d485ad0d8e156a11ec1f10b520a742c083350d261b1c58d823d165d0a763638b10847b0b042d641f181560cbc31d829d065e07c411e834d139202ac31d857105521b0433a850b06c6160c142897a869b) (ReplayFast.packedGroup 6 0x6c640986f68313182c1924157a75a11441d091470dd504862118f0281ff4ee429940f38a0a03be9da86da81c7109c780409393ee3df4371404f8096013a046cf5d13bd013e0018f80808b115c1d8403988ae234c860400381de3c040908e9f0e8e023477d804519c618bc01f86eb208e000c86080388007048474f80031cde05546ef4003811a3bec0778121008a338c31786e90f3a000c0278f01020e05248ca80f2808b048474f80e31ade055c0468efb01de3c0407180ff1add000e0468efb02423a7c3a380ef1e0203340a980031cde024c07680e31dda35bc9c7804508ae43047ea86fb0e723be41cc838704e622bc0c484d10b1e121c781819988263bf2049c153011a3bec0908e9f0e8e03bc7808ce3007e388401cd00b1ade039c3aa8eec8007054c0468efb009e048474f87470cfe19ec34080ef1e02033405e8c6b0006338c02c862f1c42413c6b780e70966024c04a8eed16a639e47738eff090a2042001c153011a3bec027800302423a7c3a3867f0cf603bc78080cd18d603b40718eed1ade011422b90c100721bec37e87390eda3be41c3827303120a9c2558bd10ec63d52046c1b119c606640d88ce301c635bc0908e9f02ae06c4671824301de3c040908e9f0e8e42a439a90470b1e06c467180e31ade03b477680cd0bfa023411a8453074e3bfa121c0e31ade01046ef41b182423a7c0778f01036238ac20e8f030ebe141412b41b18006013c08181288243048477d80b9017e02f46938eed1a4a35bc0758ce301de3c0430e844f08a63bfc1d3844b1cde08d40d88816846b013c05e80b9047e091c1218eb31dce06ac02a8d2b0469048605f80bd1a4a35bc0758ce301de3c040908e6f1c4206c60ac8dde824302f405f8d251ade03bc78084570172349c77680eb19c600e440640f38a9a048201cc04f0cfe19ec34080bd18d608fc1218038800703bc780850300063bec0798ce3275a1ba43d490170dee3bf428f8e2b1df24ebc6ef4121a31a3bfa079c50301de3c0406680e301d604846b78e9f1dfa144428f8f031c56163c079412180063bec0718d6f01de3c0422b85030dee1eac823873e800703bc7808003090e1d7a01ccb531dcd000e281804f0cfe19ec34080ef1e0202fc05e80b918d63be40018d6f00723a7c0758d2719c63bb4139812102fa05fc7378e2b0a3e3bf436d86e90f5231cc993839d1dfe112c339844f03610486671805900ee03343f7878480733be40c0803919c603b41cc81210333107c78141218072338c0768eed070e09cc0bc80031ade03bc780858f00ee212c7fd403982f2000c6b780770a06013c0778f01019a016401c81991e06163c039901d0dd21bbc80b87ef0e7209e41b7861f23be048473781531c560d7c3c9400381de3c0406680e301ce03946718eed1d3e0e1c0bc81991e063e1c03980030cbd0666288878b1df901ce2c78ff8809f03bc78085ed1dfa121c1498d6f03323c0c0278ce301ca3a7c0738eed0632407403980031df2197e02c817920921c7218cc0ef1e020a4c6b781991e06039474f858f01ce3bb406686ef0e720c6477c45ed8bda192e2038efa8bdb0664781804f19c60a4c6b780e51d3e03bc780858f01ce3bb4259862f0dde1bcc39c87c70ca63bfc3b580b30eaa2efa2c9c5ed06490a4e3258efb0b2602e405f80bd05263a7c6938eed009e338c0778f010db6203437486f3047e091c121879d0f8e3acc77386ed1d2e3c1430886230e163bfa325c593017202fc05e82931d3e349c776804f19c618763c4880c8bbb121477f4593817202fc05e82931d3e349c776804f19c603bc780844f08a6115c77f8efb269218442c98f05091209d432f86db0dd21ed43254593889e03bc78084531dfe115c77d934908c218742afcc6b0d810a4e0278ce30072066478180ef1e02163c80e86eb0dde411c39c861f1cde0a4c77d87310a43113c229878e8527013c6718039203a1bac82380ef1e02115c398404f81c603ac6b78e9f009e055e0ad8dde809f038c6b780ef1e02013c77d80ff88ae066478180eb1d3e163c06690c10df61bfc39c87c7095e02cc854404f809e102477e404f81c635bc03b80eb1d3e03b477681991e0603bc78080cd017231ac2ee8efb009e164c22784531dfe0e9c2af934926d2112c2a68e6f02ae05d4149813d01f203fc1c28e2b0a4204a2149c48700be163c3959013222e1f1c38387330e3e0a4c0c4459381de3c040758e9f01c635bc0cc8f030b2634da39fc0e31ade03ac3988e9e8bbb03ac74f80e31ade03bc78084571a6e1f0c3d193231bbd066621481988b271f04823873083331cfc6b780ef1e02104477e80bf017a02e467185931d3e349c3c381b10bba06e405c80bf017a3a7c6938eed01de3c0401c839f03321be437f90310f461f1c37b8497078a477434a91531e4a3cd20ccc0b9017e02f4693859d007203340468153072606623c6c5030ded06c67768eb30362423c8b347878e7e35bc0778f0108ae17722c9cd6f19c603bc7808487019a1e1c39b87c30f1a3bec2c984af0c3e113c2298e6f0f1f4dac77f459381de164c780478d890e115c8aa478b8a06144c12b8e2a8e7f104425985dd883a3bea259c0e51d3e039c77680e319c603bc7808efd090e017c06680bf017a00fc638806d0bba1ba4379904f0f3a1f1c259865f1e0a196c77c861102f2))))) (q (q (q (ReplayFast.packedGroup 6 0x417c8b78ee6807f016406b8fe3007d013e6ef815b002900f62088efd001a3bfc6ef841d009e00f42818513264e01e4715404f883a3bec0068eff0b1a166c78082a70852338a01ec4231df6003477f84111dfa0e8c2458f0101be11442148ce3275a31c437486f30f3a1f1c8c684350766005e2a6864125223c12006c0171ade003474f8ddf02b6027c00a4017807a126c04f8f01001a3a7c03b8efb002e377c02785030a22144c77e8e2b090e44c403ccf97203d013e0068e9f002e377c0278efd1ee639e42a684131cde1ca4671404f801a005c635804f19c627dc95680790b2a05b47de8563256901e60278ce313ee00340a3816d0ada162a027c09f1e02121c03b8efb073e017c0068e9f01be377c024842d275a31c437487a9222e1bdc34a804f0b1a051c737807901fa05d40aa8819027a1c843698f53099a0af42d787d4809f027c780848700be003474f80851bbe000c065826d009e39bc2b1844b089200c401083b501b9013e03c817502aa1c0a006c0170846005c78080a300ee3bec0278ce3275a1bcc3e386e90f52413c06d8059014a00346b78497015238ac094934d003a39bc03c817d090e0214001903504da032c24e8f0500f6191c13a8ee707663bb4227905e8153121c00b80a500ee3bec0278ce3275a413c06d8059000616740a381eb1cde09b403c817b2069029603b8efb014a1ba49d6804f19c5029628180771df6005c3d486f70a223bf2027c00d009e35ba006c0771df6005c00685030152029477e84251e02005406a84570dee121c0a990310f8604fc7c240a9801a021c00b8ce3019e1444671850300ee3bec00b8ddf1dfa1a3c37487a9202e44c405992710e7902960068511002d003600b80771bbe00347378159002a10941b7400d801a005a051c4111df9027e211801680ef107400bc01700ee35bc01ec46908ce157a00bc49b1bbe005c73780fd00ee35bc7818003013e3bec01e80a501464ab40a9802119c63fdc18b84450e1a02a42a690ca807b377c04f8efb0092005c73780fd00f201dc6b78003047e00f4010804b00a24b0c6718eb30c2201640f5826d04523b9c0d182210eae413c36c93ad073e1d14780403d813e3bec24d8ddf002e39bc07e80771ade3c0c00180a102a63fdc3869117007a3a7c0b48101089215341cc403d9bbe3c0c00b8e6f01fa3fdc3888175063600f4780410198d63ef204fc0771ade000c63581b708c23ef49a4401780ee35bc0018563002e054c8ca814d003a00c4083809f1d52180a00bc1391e023c0c03b8d6f0936158c88a8efb1bbe13bc0248003010a032c0808e2b01f63fdc386871520ae1ea43d3932f1dfa3dcc86b844f0786005c0a8814d02c63a7c2c7902c82a3184413683550462089477341018ac604040a89093059a0c7a09cc0771ade000c22f80850ac6112c0f68031004216fc06ecfdb014604e475640779e06377c0018087008201dc74f80d102b6005424880dd1cde158c7b58d8d1df613bc0c38e2b01f649f46ad858d089e051c352876e830f158c992818719e23d1206ec0771d3e377c0ad80151e0603f40ba803d0e223fdc06e8efb0e6a3dac8038c6e807b1cdc01e40779e06377c0cc8ce3019e1b6c03b8e6f02b20c5c1d2801506e23bea03bc19919c63c0c36d86ef0f06377c2b180771ed61cb477d850309de14c203bc563037e126c00a815302964c9403b8f98837f066400181eb19c602141d681bf1cde158c86b8243002a054c0a4814d003a08c46b04243a1ae02142cf8147041b04e439141bf875a377c0ac83a6833306642078199081212640438ddf000600540ac8e6f154e39e486b85631efe3e4c6334199884e377c00a815302b239bc99280770ac6126c3938f9880ef31ac2b191950b3200c499f83411f1901169da806c802b011467180151bbe01dc07e8e6f1e020104290824280ef00546ef8041008a338c12186db102e113c375823f1fde044408784e705b201dc2ec910c80ef08fc0438003041a41341224045884200567808efb21821be438890311c42338c6ef804107623c0c00a84ed008a043c0cc90c10df21e8c81886f508ae01dc02f839f0dee125c1e286d30d2a06fc15f8f20808b377c07d80fd1c5639bc28a934d0f1a3bf200ad0c10df21c4406a8041008a005408843b1a1821be438880d509de3fdc00a8044874f377c02086db0486113c7b9844b0a9a0e94737420d99c63acc776820d0ecd0e966ef815901fa1ba488b839982fa04f21b7cddf1cde056467180cf1df6388418b81211e0105f60be8ef8830f467c90340dd9bbe055407e8f0307323fdc671841b1df500f600184911bbe1c94390803d1dda34a423e403d9bbe03f40ba8725027a15340018d8d073a3c1406e818706de3c0c01e840b1df900f60ba807900be123c01e436f8b1a3dac77d8ddf01fa12441b78ff70e1a1ea42c58f9d0a063bf42479130873b0a1c77683191df10e666ef817521523c0406b83171df63dac2a6872886df05d46ef80fd06de338c06b8fb1062e1c9477d813d06e315347b5436f9c56377c07e841b1df63fdc386901727020d7e2078efc8633037487842a7a75a42f4329429380fa12142288f74807f00fc80e42738836338a12bc44f08ca1774257424782f6405c88b87ef0e823ffc1b88ef884871b6c06783e8823f1ea480b83ed002a047a11ac3a50649) (ReplayFast.packedGroup 6 0x25544a885a700a625342ac857f0b02254c4a589490c824f6a067c69b019d038e02f89411216253c07180ef128e249c1df8fc50b9e18fc3f887ed1b32254c328895512a21b34068894d108a24fa077c05f0d36253c0718947019f033c305895081c7017c34d89411216253c07185470c1624fc0a7895105820ca434b81e91e6a3c843f8877d0fbe0bf418693e10a0e2522071c8430d71037622780dd166a3d1c836813712a6086c31f8957021606e42a740dd927e01bc4ab890b01ba0ee42a389551e361b344a6856f016211ea06ecfc50c7e03444a884a512aa254c46b894b0d9a15fc4a640d18bce3c948ac40cf8b4e0efc92387f10fbe033c4a086c50c7e0374068893e81bb2cd47a3880712a5033e42180dd077a25541a380ce81bb169c49f869705821b7426384c9129216144a540d18bce242a067c6c712ad02ce2c082cd1ece41b4742934d05161c02056c3130255019603289dc815316ac30b40a58b6a176a051cfdf213646fa04fc99f26b6241a049c13305d100fe14e803e810b064c349408388021aa4811853b26750206367894280fb1d2c002407b8a86217203cc09b0a12255c327896c80ef122403d40758f4202ea038c08100e9017e9d8895680b31b344a640538d9a2552027c3fb1285012e0158083003602140f286350c59011631a8d96807f24dc4a781c1123900f62b8854e802b3994009ceb11d7a3b248528e1c801b3a04159400b996e398c1048e64800740dc36a40018002192c0058f031bbe000c671803b0002003477f84ef02ae1034780400b88220002001c415000300042138ce31bbe00ec000800302a6004c0068eff1dfa0e8c02f800b1d3e01f463580ef264e02b46b787b31fde058c3798e6f00e2490407e80d90dae043c77681bb07563acc02886e48003000c0058e9f02a600546b78f01000200fc06d803c807f003477f80131dfa4c9c3d986f30006002c74f8153002a35bc0008ddf248200f61478ce28007004c77e800b1d3e003477f8ddf00063c0401e8f8519c600ec06d8044807b000c78080131dfa003477f8c6b0b1a00f401f8d6f01aa114c7bb403f93ee024c2398afc807b000c780800d1dfe3bf4245803d19c5000e0058e9f0b3e002c74f8003032d00f60058e9f001a3bfc6ef803b01b60a9c0368efb0de61f1c257844f08a6190c6b740138a060004279812c80033bf40058e9f000638ac00080130a0a3c0c81e8153220a35bc2128014802f05240a6801d006240a2009c00d1dfe3bf471593271bbe1ebc7ca93af1df100067158efd001a3bfc6ef8ce30076000401f93268003338c0008e2b1dfa140c2828f0300163a7c2ce8ddf0076003477f8efd0746122c2118f0101b601b437486f30f521e743e3935d0e3210d400b84b08003377c715800d1dfe3bf4245844f00023c040098efb08aa35bc01e8ce300961414090404b809244c401fc7af0f663e543798c5324e100f66ef80fb001a3bfc245800b1d3e012c4fb8621084a054c7378f0302f614147fb811f0e19004e71580011e023bf40098d6f04e6003477f841701e63c0a009ce2b00023c040068eff1dfa122c0058e9f1bbe31ac23681631cde05ec0098eed0836338c01d80d90032105c78140198a0a01b408f86e8802711b402986e5075500062278ddf01f6003477f8efd0746017c0058e9f00fa000c22984511ade3bec0298643036e18840a98e6f02f6004c06d80e119c63bb420f825304b63c0c7738eb30a0a00040d18018802705ec77e800b1d3e003477f8013204219741368d2509463c1413a827b1dda094c773401382f6377c0068eff1dfa122c02f807d24e21414781841f19c600ec03682470dd1002e0068eff0016122c2428efd1e02004c2028efa802700f40068eff00161214780848d1e0a3c0c6ef801319c600ec80e86ef0e721bac3b486e920ae02cc241800309de0e841e1844f08aa10bc6b7807f106e032c0918ee7073a3bb40a98f4d24663aca009c00d1dfe002c2458efd090a027a005c0131e0a3be40bc800d1dfe01f46ef80030016338c01d80d7009e0162005c0131e0a3be40018077001600fc027c83704f1002e01e8f03001a3bfc6ef805b0016017c7158efd009e3c042048efb09de114403c404f80be0d7a01fc0131e0a128c77c8179007a3c0c0068eff00fa377c001903521321fbc3d190470e6600fc6b7807f0096013c0a980a1089e032c1438eed070e062c2c78f01081e106c77e93231df5013e0bc800d1dfe01f43f787332152038a01fc1791bbe056c0278d730632061411f8eed06fe1b82009cef902f2003477f807d1bbe0a040098efb007e35bc02080d1009e09cc02cc059014500fe77c828102f2003477f807d1bbe00fc67180590076035c051cfe3203900fe0098efb1df20a0401e8f0308123bf402f803f08363c0201fc179001a3bfc03e800301be163c9be907d0f8e054c12b8df880273be41408179007a3c0c0068eff00fa377c277803f19c6004c02d800b00be38ac77e807908a2027e2078f0080f3003477f83a11bbe01241e1879f0f4a1e743898433022215340a98155240e39ba009c00d1dfe01f401e8f031df205e4140803f19c6004c03bc0df01c5004e0068eff00fa05e4140803f19c60e846ef84ef009240d484c8e470e221e8c81d87330786113c22a8d6f009627dc9568153047e0c647fb8eed0026)) (q (ReplayFast.packedGroup 6 0x4745d381b706e6380c1ba844101f601246cf806d02d61bac7f78112836f24b41e08441132a13bc0b5419d823a062e36185f8808f011c08e818388e22e9c361848b07461af41f640cf819e2e9a0a3c06101be0d14305853e81bf018443d807780c2062c35b80610c1601840f681e5031614fc0eb8889025a107421481830aae06dc11080df033a01dc4458c9c80ef01dc06fc0df040e082c65240df9942084c714407781be20d49c98077028e080c7188e2f1942121c1088e1b275a38b4112904f02f250147134203850e037c0c08061106a4e4c34d820b040632b464f8487044a2c1c65484ff0452328a0a3ce37041632ca03bc0df0302018441a9393111208c47178ca10422386c9d682250dd2413c713879d00ee184c44081471c6508c606f81810416080c13f8cab195a327c1cf85df044a4bcc1258ca30f5623843db886f0c26051c6574221836e062c0f281ed03ae01840c18557111204b4214841d044238fa114c2b102f2184411f82768443018429f8001111204b465388351c82088479b419d83da018434d819d21d60dda112d2872089088606d848703d231c20dbc06103da14fc1108001031607942a38557036e075c030818b0a8e07b429f8221000207942ab88890a4a08a417f830503d2273c4da84c7048a08944e7422983da3cdc0f24221831607940f681d700c2151c0c185570a4a088479b806111120bec17982f7045208c412384ad13a6090c4eb424786620184122898b133224dc27083ff07de043c4df879511fd09161978243898e01842d392db10061f94943810f0d9a46cc49d83ff07de27047db890484530184444822904631b344dc4229898e4c2c112c1c31e420cba110c6cd1355060e030818b0852108c0f6853f03ca060c2ab8221040e3402110c3f10001061631f8fc4830701840f681e50d361b340c190eb06f5060e491806103da14fc0c58423085206140ce822103063aac666820b1d45088603081ed0a7e22240c58423085206142e4868b05de17ac8a1858a830b33ec77a81851e5107b6983806083cb018498381d703160184947834909c21c242a38975134627149db896313621a5c16084c70b8e3c820ebc60d00c106fe03091b103770a1c7e2416b99ea3bbc1028eca801f003c0b9816b05da15b47ec41b7934e07a44af41a38d9e256a0ccc9cf11fe33f44b2418b80c23dec1a49296830f1a14306907f0d060f9431985c2830b082c08e40d39b3e03840698c8282fb00ac00d81dc82eb3f2408e416f8ade10f4280410f82fa05bc08e810f02ea182c4bc410f869225f443d810e82eb05d44bb8849009e071479a87fb0ef613c435c895882eb05d4306897e82fb25fc0bac6c712f905be4b786cf12f9056e3f887df27c1055e05e84811ecd053e2f981911e5a05ba08ecef702ea055c2928185029e0ca40be811d123a056c1e78915122605a402785a707ea1fc43fc87fb0fa21dec33584eb248624347e78528830b05f408e891d02b60f3c48a8169009e1a3434e869f0d42247c48b890d0b4e131c2b2415b9246047448e817d1226056c77b415792463bdc0ab817d1226047448e86cd123606140adc15b02e906162bf891902d2047448e891511de1b9c972857312420c3c01f41579dee05f408e891d02ae0f3c48a84f70f9e1fdc08e891d122a244c1fa817482af055c48b85392201055e0ab832902fa05a40278185124a0d4c34880890d6606e4901418582ae0ca40be891302d204742ab891b1e2615144f58919030a4da401f8e09086215644904157830e055c48b41878a72246c38b8f1482af05f44898169023a247406e8dfd00f2182c0ab418582d2013c172911b023a247479a817482fb14a486a892502fa242431d920f220105f686a89250d361a140be883f047e06144878fc50aae246c2bf816502723eea0c2d0d5124a44040b4804f057a047448e81c90afe160448c8917099a2cfc0ba417d82fa33cc77b417d823a24740be8025121e05a448489210492013a0bec9230d8e0fbc49241758c16247a0b4c92321fe05a428b8911069221ea0b4c4391249055e0ab891e82c715cc09d411d9246183408e415b82ae245c366891b0ade3f2a0abd101124615fc48c84cd111e24848e583290d9e24441a480530ab20cd448485bb1219054619686b0827f47042d8413d88420f32024c03b0091001e0748006815b040c056406780ce0ce209ccd93029904de34083ba825730645ba41238d360c0a090c09b00de0bd208fc431026641943b88fc10aa904462d9863100420f8c8f78f9106f2410c8b880c90889043e3668974821737ec35b8e0a820f071414a838d08fd04063a985f30246418a07ec6cf20a900e606a8038809301040248c7e81e7018495940dd81ba151c2a1915e81df0b94171809b057625b2071c09b00de157206ec6c90d8e150c4e540cfa2120a5c47d404f819e253c9d8804f12ad033e4aa86c70c1a255a040c5a703d2178c2828306809f014c0274059a762255c04080538b8a1a14485860b12a2255402989451f8a18fc0678347127e179c3ff87f31cae249c31d8f6100b1033e4218d9080bf050c0374053929e113c029805f12ae01e403780891e8e41b40a181b9043618fc085895280bf014c485894f026e3f1449f863f00be00fc30581d712a1017e06e80cf128d014e4a7805f01c600fc06789470c16) (q (ReplayFast.packedGroup 6 0x1ee7bd83291f9e01ec0a8809124e648e415c8965021e19a410d8360812305443bb87f71cae259203dc96b24aa1ddc3fb8e5713a501de6f480051bca0fac6f1406d9f9e1a14306806d230e01dc4e98ec712d646cc0c280d080ef3dec03691870c1a016c194807701020fbc43189a51332161439187d7137e35fc2648655111e274203bc0b11f9e01da036c60d1372016c7bd83291f9e1a14036807b010226bc1f9408183d20aec34b85a7038a47343f887fb0efa1f7c3a88309061a17849f0821502fe0a0432282a1002101ee34289af00ed01b67e7806d016201de366896280db18d402d806d01620fca036c5a7239a1fc43ef92f5136d018e135804d0c9101762038bc480b73dec1a4804e80b347241c94053a2920164029881a80b32324812405386ce1b1c29580b5204a15bc2e285250b2201642a7805b00a61b2c00793d3201d016e007895480b31494365906d03220402029c0b50d4e171481286890d5e038c02985250a9e06e465e850105720af41e481cf029639f4087405380a6149476a40538d5e15fc0f34049a0ca25d200ac0150d36183a00ac0490ae212ec00780590c0a183c43d8015017a03940c9834b059e0b4427f86331efe02444ae4015809212ec2b885810b060164302860f10f6470c33a867f17a215fc00785cd00b60174029847908ee40bc2158d25064a0084783924d02a64b2499c81df088200fc00a4053809219fc2b884bb0b02160c2bf85cd00b2181402d805d0806183c43d91c30b220f1c1ea840700c618ec02980c109fd014e00781df0cea19fc5e8857f1a5634b47ec834b029e0ddc08e80fb0d8641cc7368961273a014a031c6751ec101769a581eb0856118c3e281f480b74414210813d1f023dfc84240598a92183a024c60f0b2215c425d85810afe1634007868510f61524387920f0c32452c19485830c760e6c02d86830686484409e842b07520f540c381b3036a01241dc800f03be3e7c1b0805880b7003c907863b03be1a142b884bb0b0215248a5839b10f60ca430c870f0b2215fc33e831d19924fb425a813d08560ee423a915b021205c41b1805986ee047407d86c3103e39b44b98059053a02ba024c13d0c761abc99c81df023a110401f81831d9d003e34580610d3601dc2bf80df0d6e003c17382a90c1a012468980c722960a240f085810b71012603080df0d3601dc30682a9023a012400782e70372051c1a48345065215fc02e80630882016c03685a71e6a1fc43ef8081109e256c4c28981130e01ec0f486970bd2260c2f183bf25ca141471740819e6a1fc43ef877d053e26e443689c112d6267434a807b13560e2404092e480db262c14f89d280c70aa403080df0c1a003c0dc834900b6018c79a905a80c7047400781b900c2037c1a4834506521fec3a8821503d2068c4b5405d8b0201da02dc30b13ad012606f806100ee0d141c740478d9e2792007c00f01be018403b83490d6e21842b780471aaa1064858404780c201dc007858101be1adc3058591068a136427381470afe163435780b9017a02fc0b7833d00663de40758325088a0474011cba708e21b0c29787d90f524c9c429400f80c201dc06f81470d6e0d241a282ed05960b1c154918f0c1a008c2139105084206fc036800f017202f4075866d023a11040cc88f51a9a354c3b28d45069a070c277892e801f01dc011910505da0b1c165918f001e018406f834918da01da007c06101be0d1403b82ed0596424c0118415069206fc882806d088222fc1638f81006e008400d82a9231e109c02484210d6e15fc0078583267e032c47a826d1a9a12dc6a98cd10952121c1b98d3309a2384a011c06101be01dc35b82ed068a0b2c8498581028e0d2401184c1081a05a40c5806101be0d2487a8fc4804701dc030869b01be0bb416582c7231e051c35b834900460ac41a88fc506ee0a1c33681350aa605a2011c0df00c201dc17683450596424c2c082c7231e0aa416481470d6e0d242c686af0d160b64023802300ba15c4302920f2296039423a855b1aaa09b40a9805a80bb018406f80770d6e0bb41a282cb212616040a3834900ba101c0ce405d81be018403b86b705da0b2416583450552424c2c08047004601fc163918f028e163435782d908560c9401083f700c6054c157826d00b704745d380fb00b605ac27781150a6e1f7438a405b81b2031402d805d19f2080466e8cd7193e0384089405b99d633a46508ce501c2016c089c17b05250366107820901b2002c18b8eb481f7215c5f2820f04123722031c06101be01dc35b82ed05960b1c8c78147069215fc2c686af05b2028406680e502d2043c5d382a311ea018c067813313821b3c4c340cf9b4632241048da480c7018c0aa80c5801632ec1008cb880c7490440c86ef00c61e0c277853680474d2c011842a808f037c030807705da0b2c2c082c7231e0aa435b857f0092011c9a5849b215a10aa024c0df00c201dc35b83490d1615c4302914b02e20db42ad404780c21a6c03b80df05da0b2416383450596424c036823b231e051c35b858d0d5e012420380c50c22011a062c06100ee037c17682c7068a0b2c849858100da1adc306918f0552051c345855b0c7a02f47e18f6d019e0472036c2c70592018434d8263018a3412024c0df00c21a6c17683450596424c16382c9028e1adc1a482d90476) (ReplayFast.packedGroup 6 0x1de0038503031101b60fe80c92665016e7bd8037069208f488193d70b3e10aa021ce4b166e0ccc73681e9238d00de7bd8349009e1a1401b85711efa3f3c7bd80070a0600dc2b8812d023a0d24342804300b601b4305870f0976064c1a08591007e01dc9a5832500420f1c6ee40779c962cdc736939d20e501b6048803680bb0924087405b9f4a00da021cf7b06923e940ef40379ef60d240368037007718340ef40378c1601b402e80c70c1a00ec7e78f7b23920d24003811d007e140c194812d006e376476d8ebb1c4a0c0459b403b8c1a182c036805d018e3f3c7bd8349000e047401f8329008600de01b8b37007500de01b923f0a4e1ddc4d2892f24b6269a021c11d000e3dec1a483291f9e01dc0e093dd1bee08046f5860d00b6010a03bcdd91da64f7414c881e80c73dec1a491051f461834031406d87fe01ae0038503256d01767bd83490d0a15e42ff916b00ba3cfc1ff809d0722385c8e28c5c80bb45ac7bd86850bfe33cc08e8349065200fc08782bd00ba24dc65e893880bb043c02e89d10706274a02ec2bd089a16a446340578d0a1a6c30c40438382071452793851e5e2bb201dc9650926259a01bc9c71396054449a40098e9225d2003c11d0c1618347bd800706920ca47e7804f12c226d44d980811371001e036803b0012001a00cc04f038a2662004c78109a6183434f8f7b06923f3c342837f11aa101c21083d9266a03645e291c501fe0e449e19109086e0014004804313c208fc00c8179011500666db8205191500266468db51b4242ec9b340078076183434f806d1ef60d247e7868500ba001c8ec8009220a01ac9a8805701be2402004cf7b1f9e001c8ec805d00120d24036803b0c1a1a7c342935100d6077c07d8437212600bc00e803101f2137c08192890d0600dc2e180190c22069403b883324d6442203bcc89040a3682035cf7b1f9e01740048607072e0ab41558e3c806f368c6ed8357021d001e02e8fcf1ef60024303834900da00ec306869f06521abc1bf8077009e043c83282bd0eee1fdc3a78007047e00dc002813f00d6101c2068095139e25940f48c8f1bc643346f44095800a0714058880d012a3cd44d340b1843201ce148839680d7001406c85230332131426d806b191e31dc2db406b857a203440b80950a82268201bcfcf006e01ac08482ab1a3d01ae13080c4806f3dec1a4860d0d0a00dc11e8051039601ac215847307c901ae3428f7b06921834028851d03c500de7e78109055a097c83f888d08560ff46af4019992208146e5400783be00fc6468dd91b6a366c06b817700e6001c6eb858f0a6a1cec5df4007881a01ac0038dd3006e3754245801880e736d40bb80d71bb242ec9b280730eca375c20680d880ef01747bd834900da00ec306869f06523f3c8828421084e105406c807703be037c4f08dd11ba6375c6d081b11b3501de002823f027e01dc07080e303d227fc2508a1080bb3dec036803b1f9e0e4402e910301610176036803b00123f3c7bd83490c1a0e4434f83290d0a01740ef80fb016e07ec7eb801f098a136c92680b480bb01b40048fcf1ef60d24306803b072203fc093810100ba0ca408481b92382033c0898005022a367430a8c8e822b07a402782e50eee1fdc79a8b4b1e6a2844099858516d9044e7e78f7b07220424342826101ca3db2084c0fb016e07ec0fe813f1fba007c7a04101a1261b7c07f405d9ef60e441a4860d1f9e01740ef80b18b023e1486881fd01f5017634f805d0a46136c7e78f7b03020d24306832902024fb405891050842109c09e80e31c062e1c592815d17c102c67e78f7b072202c429f80fa81631a7c7e784dd0c1a044c31d810901ca02c2089d3d7085612542cf90aa82131a7c7bd83910c76057c13341019ef60e4430683490d0a3ef431a859901622c647c2857b01ca10ac1ea864904d501763428fcf1ef60d2434f860d07221054203840d07f203fc08081df0212078c16b80510a32073c3418f270c4a0172084c6850a39040634280fb27c607ea07fc02f238a07ec07d400980da00ec00440e380d228a451d8a13140a071487182bb0e9a025410c8a23052218ec0318d0681c333446a283eb096d037e0ef80db807e1d9202ec4791c06266a004cfcf1ef6016c306869f06921a1402e92830b0a3f140ef813906ca00241b140d9a3b217ea02bc00503be015c6e487650b6d015e4f08ab903d24dea004c6810cfe0b541698bc5082a101c1fc80fb1af6002402b405b816e470c1b0403b8c1a01b47bd834906523f3c01d88d506662cdc40f8e6d0102016a02ec69f1caa161497084fe807718340368f7b06923f3c1dc803b06662cdc7368d1701a100ee7bd8fcf0d3e101c20c8421069201b4306805d0d0a139c29c84d31f96148c35f846123b24cd401d804f038a4c3201dc06d1ef63f3c01d8ba719be39ac1c886711d3500ee34286af0076336466d80ff264d00ee01d85330f061bbc920901d019a036c7b68e9880bb471406c84d300ba235206cc32906662cdc40f8e6d0102013a062c0e9246611bc83f40b58782013c08788f10a8224ca058c6851ed902560e283bf05c21ddc3bc87f709e901b6305806c80f7467c04a800c80db01b403d89d70b0242ba048c1910e1d01ee036860b136901b602d806d0c1a01ec49d805b0c1a3dec0368fcf065201ec4948081126d)))) (q (q (ReplayFast.packedGroup 6 0x1d2c111825904ba3d1c4b6871b247d02d603987f11f82267c050913f1326024c4ee857303224aa40b6914504c204bc4e1819b1eb626b2039c07313aa06e40498dbd13b902c604989dd00e627540dc8061009e48f407740a180e601840ef409d877227b204bc10f00f24182039c0730d0e175c03086c1135e15bc3a540738372018402780730eea03ba039c073012b1a1c31c8f3b13861f940498fa50446019409889ac80e706e489f8993127a3e9404a8573032201cc043817280e744fc4c981910ec201cc1274095933e24f43b0872f227e264c483809f107a05841488181072d024e94d89cd0126027404a89d50c621a1c0308fa50d82027c662856f00f9024e04e8907012e043c04a89d50c621a1c030804f00f2156479d89ad0126270a04ec09513aa02744ef4097812a27544ef8097013b11749de4097812a27544ef8061004e1a1c31886c1012e027c662807d0ade4ef204bc9df012a27547d293bc812b331c030804f012a25b415d89d9023a01e48a74095a27e264c030804f01364e5c0a189d9021e0af48a7892481230714492408d8afe16140f3408b81ba031a041d0d11a41020636389550cc6393203bc57f256901ae364893100de171411f800f0d5e048402781c9071a209c03586c7001e1abc0ef808d0a561e04044406b81361acc332866122390126024804e805340a40e98364804300dc26986891ca20f5c1ec800f00421aa481188c3010600bc01486bf23b2040c60e860b0b123efc1b18d5f012e39c2010ce5107ae183c007853b006e0084974404b80de299a021c63503c606b4116804a806f00dc34486ab1ca21ab42698f8f00aa003c0f1403780861aac01b860e808714ec26990f3024a01ac3448f630b7a230c72886bf008500de01b83d700ed00de7e5807700d600dc35684d30d121afc2ba85771a6a0ea430585c3039e007c175407f85ba2552035c06b1ca101de29e88d480db0b1415c809b20a2272465e8a6680d70b4416783d900d601fc036406b87b20b3c168806b00db0f2401a406b80da0b1416783d900d501b616782cd006e18e42ec905880d7230c031c6bf03c6421a025c6290f3618b201bc03707b2394201bc037059e0b4431a804b210e018c01a404b806e0b3c33f800f0d12012c21d806387923942025d3c90095016e16e804e8087421c1ec8034806f34d42d985c1001e14ec46a8ac50a76235426986350d5a1a24843803707b20e1201bc41d0d5a0494203933a80670edc696402d8032030c06080b920da182416d4019981a161400c803306f2182435384ff207e3d1c02180bd20da3b04851863f0c1a1a1c04d80370d7e176c1cb85a51eda066c8b580bb005a24f40798b1321ba1b3402d4037981a41b400c803306f2182435384ff0b0a40fc7a380430c7e183404d9183006e45ac05d802d13b203cc58990c721ba1b342d5805b8c2e248a01bc37908d500ce2e980190066007c0ec8e5120da161430681b90d0e026c3048f39026e48a415c82cd006e03cc16e87711f82277c49e86cd1626487c6188aab070604c486e842d0c6245c201bc2b9001e026c1ac9177104e1dcc16e905080670064306803700660fe48158609179a003c836912d03ba010e76086871abe18e4133839701ca1aea01bc68722a21a9c69680350d06069c1ad402d89962fa200cc3db079634b42c283d30d4e1a1c30485d10baa1a0c8368ec126d204dc1468e430cb5001e305860d1ef60d240278fcf000e047401b80190042016c0168fcf1ef60d24003811d006e0064010930b0085016e7e78f7b0692001c08e8037003200841978043809e271c4e2802d8a0648b43fd877b09e210fa010c019004215a40354021800e140c00c84fb09aa4ada00cc037023a001c2818f7b06920ca47e7860b00421afc2b9856f0ace00b40349105025a016c3068415084e108402180631cda00fc00c82691c06126c6e186231f89018e0e2804e80b700b47bd834900421afc031803a805b008401b80070a063dec1a4805b000e140c7e78f7b0d36182c29f860d069200842b98567023a0ca4342804f00da0c9430c849f005a00c408b82b925c2166406583972716039c8848199229e2402036cf7b0c1a00dc08e80070a063f3c34d812d069200842b785730c1614fc2b383290d0a1b0c1c881cd1f8a1f5c2cb863f0856357c1dc885500ee04e487d819911e60344480405b8ade165c306823d27ae062421540219ef60d24010860d00b6077c83f825d072d016e040805b0042001c2818fcf1ef604b4305811d0d6a022c36181cd00d9022e7e781c6810300841174077807e010a036c0210b4613047bd889b0019016e010840d0b450086306819303223dec7e7860b006e1a14010805b20fe4d4c0fd9345003e06cc050813f0d6a172c99a40219f9e3dec1a48007023a182c281812d072201b4010819122063dec0a089eb220a01a41a4804f1f9e001c281812d0c1600dc08e83290d0a109c02181c5003200fc7368fbd2586380a02dcfcf1ef60d24003811d0c16140c096839100da008402783290d0a1b0c83f81b903be016c12c8fbd13d6371c81483b9021e4184057877712ca274c4e889cf0ffa4bd2010c033004208f40fd8f830d8501b67bd8349009e06441c8860b023a001c2818fcf0d0a0f9c0368077004208f43268f8301f62cdc1998e6d0d3207a40e2815b1e69) (ReplayFast.packedGroup 6 0x5c02493970a1d0126037881a804b1b2452f804f20c225d200bc0170a1d008615c86c700fd005e35186c50cae4b8c00b800d001e009402f86591abe0a14024839706ba01cc07580e50042100405381b9200a471411e8f4f27ae10ac888806d04a9017e6dc93d304a2421a024c6a30d5e003c05c8226804b005c00786a30d8a4b8c00680670156009402f8659009201c49538053067a45dc41386c712aa022440f833721c501c600780670156005c2c087810d8e012c0078955005a209c40f877320ca2c82024c00f0d461b1432b800d0d5e02142c5834f0f0200b441380dd0091017e006800f017221cc6d48397207a065c0638581019100961c98da906f5005e0068071002e1a8c97186c50ca202fc7dd401780e20034007808d00be3eec01283290156005c0a4802f046e005481f405f811a003402f8025804a2cea02fc32900e2003c02f928301560594533408d80e21604061805f14cd01c603885892506357c1cb800d0d4a4b8471e80e5014e003c59d86af01624a12038c00d0a1e1a8c0389280811328f44aa824d1805020e143839680e7020c1cb40718b064b8c9418446806f003c8bb88270d8e1dcc049400d801a161c2c2808d0afe1abc007807301be00b4836882d0c7e00dc2b5863b1f523df46a481e70a96357c0388c6520e64c44736403781be41b4039800d0b0e161401b808d0afe1abc007854f238a08f49e981271abe0e5c7c2808301124f5c2a585930855022634485691f7a146a039c08d0afe012c006800f011a019c0558585212215fc00780d7005900360708587011a1abc0068d5f072e0634039400d801a49dc04680e10d5e01ce039860e801b03842c2800d01120dda006c56d01be1a9c1e8800c81c315b495140df80de02342bf8a66806f4a0c2c286af001e022406f86c5069e050c7a382cd1d3a00dc115910e81bf02241bd40938126255206cc053001e085c8bb80d7904e28dc3e586af0e86487c8049050819f003c33180ce811b1a1c06c808d0bae450a046c57f01ae003c06e80d70d5e023406c81b90afe003c3649051134609f417288e51ce50376364905111fa268a06cc687037a02ea06bc4e90bb2238a068c4bf00b7003c02d917680931dcc3648048819f013c4108b20819300b441387cb1d821b1c2c5881f07be0212035cfdf1c32139201bd2691d3900b636586c90d8e026c06491770a563d7401b8b01005a01ac62040c981921b1c04d85810cc61acc29280531072003c8368ec10ade164432a80ab279236ba064c6c710da026c2c086630d66116c02940c58c6e49e2061c6a51f76161408c92e1017f05249278016816f1adc59d40a18142270202dc6c9104e1dcc02d40b58d92016a043c075010e02ec2da8f8d0c0102c68e28148814f087c2a740a181421b1c02e406180c207dc0b340a18d9e261c00385490d9a26f204fc3470c161a6c19184b5064102762968444812b0a2c311939a8123003c02c405b809e2d2402d40898d4e003c34d8059869e009403e86a30d4e0164000857f0d361a9c351808927820242049c1ef00fd0246876812a81131a6c2bf86a70d4602444918aff011102460f4809081131b3409540258d461a6c30780930d3600940498fa507261a8c3538395032203c402c807d011206bc8818017012a025e2cc813a812b03c4351867700fa003c15990db1fbe0a1c17c84492276014c396859d1d0d024e34d805d0d9201f435186a700b2024c57f800103d24efa049c6a30d3602464ec808b8d9228ca043c315017501f60078079001e0cac34d83290136003c08e804f065a211c1bd407199a6183c1e9807080e74b8c2be4065801e0d2a030d06d1d821a9c7a38143059a142c41b828509ad01768af802581260184039802500ba15fc0328087127a027c045874b067601f405e80bf014e039c224801f1be6375411b82411bdd022e46480610126009402e857f010e027c032899f13ba275427185a9013a1ef2043c093004a15fc4e1899f227e264c4ee8871010e15bc4ef802101ba26ec266900f111e2762043c57f138600944cf805d120e01cc04989dd00c2013c4d6874b010e275403c8639023e043c04a87750f9a442c16f929512da0ae41dc8e7d1e8e176c3d890a7240e3d2a043c9ad00ba0184012899f120e024c4ee804f012248c202ec57f00ba277c012899f012627744e18087135a022c30489d881171324447408780ba0f5c02e802500e6024c89f899303420c9c2ed911f032215cc33c86812592021c00f816d046e0d847d9408783224aa415b839680bb024c4ee89d5227e264c0c88573004a267c954816d010e04bc02e8097135a15fc4e180650115025e89f89930ae606440b6812f2552021c0128021013a26ec2bf809313ba267c4e18065099a11647538f5e81170efc3dd8f5a80bb44fc4c98573032205b409792a9010e024c4ee89d50b5200944cf8061009e24f427181db021e451416180650a4a1ef47cf8b0f2249009689f899301262774030804f0116051449e8fa513aa009402e408b8ae201cc030804f01163e944ea80a1012e3df2050c09313ba3e944ea808b00c2013c49e84e301de1ddc3fb8174812f0244630408b80c2022c3a54073a27e264c03080a1016201cc31d814504461d2a039c1b900c2013c03987fb0ef6025c03987fb0ef602c489f8993014206e4030804f016a)) (q (ReplayFast.packedGroup 6 0x28434d86af0b1a0f9400c804509ce15bc2c085f50052160c9c983770092054c0a485370fb61e0c81d86ef000a367c3474005800a010463e8c7518f635b4099908a80830564020808f198100160028c89192e324c6488c8701aa05ec099848511410146020808e809316042fa857f001e00cc2a48f7b0032182c34d81e3004a13140d593d3000e0284032815709860122026c6050b4615bc1f24037806615242bf869b001e440c02684270b4615bc2c080510c1a078a019c549006600dc07380f501e203b415680cd017206ec33686050b463b142c0856f0c1a182c6df8061064a10ac42f938b0aa60472030cf7b001e00c49c5834b05e2133c47a4037806606ec2a48007056900ce34d803304c6173401980610a92168426080368093018c48140378a9207c405e866d006600dc030858104c61a6c30590a70c1a012415c8b31001e3dec1948007009e047407d806f103e1b3c8fe40639202241444788f6806b240c47f88f90dce23da019c0330d7e15c42b9856f04ca27dc01a860b000e429c007804f023a03ec07e881e806b1654019c54903e2160c03580bd0d2644140f885810b0601ac05e80630d3617343ad806d006a01dc04c81631ef6001c038840d006501ce3678a81150e223c5444033801e010c019407180c6058c0f885810b0601ac05e869b0b9a01b47bd8329000e003c024834b05722cc41888f47023a2e9c07d804f021e01bc27780711322274c3bf89d680e3001c3678791131501be4d2914f134d01b6305811d0282018c0f885810afe1a6c2c1806b017a17343ad803500ee058c05086af0b1a08d40218fc5051a008e3618023132e26cc37389b680d734949d380ca80c707c40314033869600cc0ab40638b06001c03380e9019615fc990869b220a3dec2c0800f0d5e163430680650c161034240906d00860a340314067a12a168a01bc5810c1a00842bf806126d21a6c305800f04c6429c20384210d5e163401b804300c7017c08e40618d7e09aa02fc6c3004603ec47d810d009d01767bd800700c9016e3678abc802f005c0b34059802e16b2029c0170ccd014600b86268097005c30c4049802e186a022c0170701010e00b839a807b005c0fc4037802e3ef201ac01715d100b600b8bd08057005c9b64029802e072a013c0170751009600b8f8e8043182c00a401b802e1b0200cc23d0085005e342800180ba0004365400d936a2e7c61580a915e90026006860b0011003600b800d0c1d005e003869b016e005c1a38889013d005e00386b70c561a6c1bb8392801b1834004c05d0003000400b813b223200f40ec8163001a0064004801b072e0ab40d780288013002400c80170d4e41b4304808309fd006e004875900a6005c000813b223200ac01e40198002005c04b91188013000400b813b223200f40b18fa50d5e003c9e4845b0032064c3378009041a016200cc001002e44649e4845b0091002600b93c92232000422d80270b663e9431c8687001a00246af80191e4e08cc4594019801e0272004c443267e0112000c017003600040258581001a45ac3c080a100fa003c35786c9146e487c00490508003005c006801b22d6000400c84e9010e036200cc001002e006c8b581d1001e3f7c0258001002e006c31b80250d0e003431381dd07c2014491285710032174c02f4019801a0d72000c0170036003c6638001013600b483688270caa1e843b981b91c3241dc00c80211edd006600080172792160400c4001802e4f2400d916b004a1a1c006800f00021b1409c836306ca1a0404a8035041a1e8484e85d9097a11e201ac01b002e4f248b58165004a00349404001802e01d400d8017000200343438025006e189c2c0800f0b6618dc7c784c522e210b40dc807d006a028201bccc700361abc52140359eca02d2000c01b002e4f2401b80010aea0f7468c80511ab2108c0624001802e16cc0128687001a017c00b801b22d6003c0128037198e07fc0dc82a5001a05349e4858109be00d4028805b0d5e0d3c03c800106b244046c485b680b71abc007852500f2016a01bc0170b660094343800f1c721a0a00dc025002e1a1c006800f0176012c00d80370c6216cc8b8852d267d00de030858100a6005c025801b017600ae0dc8217006d006e00b8061017606e4007809b1d8241b42c0860900c6006c02990a320c600aa00dc04b00c216040068025002e1a1c05d80630c4e08ec007801a80c7005c03086091d82012c05d8025001a003c03184ff0222028a031c56f0b0241b400780c1051a3f7c70c87e90d0249746964061801a019c025801701762ef40078fdf1f22018c050860900c2132436489a280cf0034025801701762ef40078fdf1f2206e4012868700c603440078e1902fa149402984d31f1e35a427e4063801a005c05d804b177a003c7ef8f9102fa06e404d80cf0032014a02fc00f1c32017a030c0bb03721abc82890dd27820df4045405f8c4e01ac820404b804a2cec00b868700c20752024c6af001e4792015c50d0101009635386a50d5e024200dcfdf1f21005e00b801b0095005e35780170236006e00b800f01361a9c760801b1c1a06448318d5f00f602aa00dc017001e0094024802b0036018c9514049802e0124836818d0d5e19643074049804a005c8368ec121ee020c6bf4025805a209c3b980170136003c0fb8024802f) (q (ReplayFast.packedGroup 5 0x8a014c4b90982384436185f6804b160430580250006001c7bd800f06960ca434d8325009618341d782cd1e3e005401f804f13a6043c8d980ae804b047400180071ef6003c1a58017000a1a6c215860d0c16130425c8019004a3844021865520d9009615886c31371006625a81f31af1005e20a8f7b000e000c34d800f002e03ac8838f8300ca109c3ae81950c1a182c00a89ed003a120405981530b0204a411c803f00ee000c00382b1000a163400c8033004a208c1e08283094d009600180070ac246ca00bc4270c0a168c2b9856f0b0200d42bf8031267e009400192ad1ef6001c0328017150a00da012c003001e009430689e0804b00740178003255a3dec0038069000a0ca434d800f0b1a183430582b1005212d40968f81020a010c00b80bd019a184401580251d9635946e88eb51d7e0cfc27c402593ea00944114035800e000c76285810b06168c2b785730c0a4ab47bd8069000a0ca42bf80a10d36003c2c6938b025200d401b838b014a278400c860b006600a44fa842d00b2154415c87e50eea1fd416e89e3140a395c5014037800a000c00787650c1a00fa01ac00f1ef6168c2b78581000e04a49c58573000618149568069000a0ca42bf858d267e183406d80298562278400c8033004a3b4477080291c4500ce1588ecb1dba387c014c505053500964f089f5050628844f38a1d020e280200ccedf1ad63b8c772848700710016001800f0075000e0198003000a165c01440059f8a000c2cb813b0006003c01985491ef64f4c68d8655097610643058581238a04a42cb80050652001c2bf80a113da0d2c0b9811d006a013c0ab81230572043c3a4806e800b167c001c033001e000c306823d00090046801868e800b16040c440038a9200dc215803300aa17640078f7b047a013434d81e3004a13140d381a9035647149e98007065208fc2bf860b00820f9400c80450ade16042fa802906ee01240a48003000a011c6588d0b1a1a33ac6618cfb0a0a122c8c0817b01a60042023cd9f00a235d46c08209008d01460288e8d1c92381a028c04700a208247758e771e1638d4137817b0916141438240519bea39247414047814201cc4914005800e34447878f331b2a3a4408586f1217609c40ac80468007152400780331ef600dc21585d927a601540f181ab035208f402083e50d3615bc0148049009a160c1bb80070afe0064022860b034e08fc002800280930d846c340038b1a012485d806506da0bc432d8d77011e3c8c79880031e1901266428c9900a2343a020c0330bb20082002c549006e10ac01980550bb2003c11e804d03c6069c0d481ab033e47149e9823f0afe) (ReplayFast.packedGroup 4 0x200144e586d1000d00060018000800b001482940079322001600080070d6e00241ca40038a92017400584070016160434d8fc5000617d4094802d003a00c42e885e5002a0f92001c003000e0ac40058581084200142c6811d001a004400985710b2e118442a800f0d5e03dc00b805e8023003408e8fc51ef6002c2c08421000a001c2bf869b0d5e16342cf859923b606541b680670172033400c83110bde3ce4029803d004e429c00f872709ce0da400d8d7d18f2004429b401b8016001c001800f003617541dc8f7b0652008402d86cf043a2b540578ae280432c14563879115bd00667bd800d1f8a476c08e800b0b021084002857f001e1abc2c6860d00424da402f400d823a3f147bd800b0842001434d85730026476c0c785cd1e8e005c361860b1ef6160400389851f8a18fc1948003001e013c42c85f10d9e003200bcfc50fae17bc00c401386d6002e2c08023023a000c00382b11ef6003c1a58017000a0ca42bf80a10d36183430580570d020ae41678311015a0b347ec8f1f047600fc027810f0882002c03787490025008e012811d0006001c1588f7b001e0d2c00b80050afe028434d86af0b1a10ac306860b0976130425c8019005241b432a804300ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34159 : (runProg 6 (evenMask 217) (s34159,get4 s34159 0) p34159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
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
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h12 h64 h74 h76 h79 h84 h94 h95 h100 h111 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s34159 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3789,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z971,Z4941,Z971,Z971⟩,⟨(R u100 Z1799 100),Z5772,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2658,(R (R Z7141 u74 74) u95 95),Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4131 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5116 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1976,Z6725,Z1976,Z1976⟩,⟨(R u121 Z2963 121),Z7347,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4746 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,(R Z5295 u120 120),Z1358,Z1358⟩,⟨(R Z2188 u74 74),Z6843,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3382,Z7592,Z3382,Z3382⟩⟩,⟨⟨Z758,(R (R Z4827 u12 12) u76 76),Z758,Z758⟩,⟨Z1611,(R Z5506 u120 120),Z1611,Z1611⟩,⟨(R u127 (R u111 Z2433 111) 127),Z6987,(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3841,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,Z5006,Z1046,Z1046⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5800,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2758,Z7209,Z2758,Z2758⟩⟩,⟨⟨Z295,Z4307,Z295,Z295⟩,⟨Z1201,(R (R Z5162 u84 84) u120 120),Z1201,Z1201⟩,⟨(R u71 Z2022 71),Z6751,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3048 121),Z7417,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4764 u12 12) u76 76) u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1389 u95 95),Z5348,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u111 Z2234 111),(R Z6891 u74 74),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3441,Z7673,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4860 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1666 1),Z5560,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2495,(R Z7054 u74 74),Z2495,Z2495⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3986 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1077,(R Z5051 u120 120),Z1077,Z1077⟩,⟨Z1905,(R Z5840 u120 120),Z1905,Z1905⟩,⟨Z2826,Z7250,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z325 71),(R Z4612 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),Z5199,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2074 100),Z6773,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7506,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z631,(R (R Z4785 u12 12) u76 76),Z631,Z631⟩,⟨(R Z1419 u12 12),(R Z5415 u120 120),(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨(R u100 Z2276 100),Z6922,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3498,Z7755,Z3498,Z3498⟩⟩,⟨⟨Z875,(R (R (R Z4880 u12 12) u76 76) u120 120),Z875,Z875⟩,⟨Z1732,Z5609,Z1732,Z1732⟩,⟨(R u121 Z2551 121),(R Z7075 u74 74),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4026 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1121,(R (R Z5085 u84 84) u120 120),Z1121,Z1121⟩,⟨Z1955,(R Z6114 u74 74),Z1955,Z1955⟩,⟨(R u57 Z2939 57),Z7303,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4700 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1312 u58 58),Z5238,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u121 Z2126 121),Z6807,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3326,Z7547,Z3326,Z3326⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4804 u12 12) u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z5471,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R u111 Z2334 111),Z6942,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3530⟩,⟨⟨(R Z913 u84 84),(R Z4904 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1757,Z5727,Z1757,Z1757⟩,⟨(R Z2635 u52 52),(R (R Z7098 u74 74) u95 95),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3806,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z976,Z4952,Z976,Z976⟩,⟨(R u100 Z1848 100),Z5781,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u116 (R u100 Z2695 100) 116),(R Z7159 u74 74),(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨Z267,(R Z4160 u84 84),Z267,Z267⟩,⟨(R u71 Z1167 71),(R Z5123 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1987 7),(R Z6732 u74 74),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7364 u95 95),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1363,(R Z5310 u120 120),Z1363,Z1363⟩,⟨(R Z2210 u47 47),Z6858,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3388,Z7607,Z3388,Z3388⟩⟩,⟨⟨Z782,(R (R Z4831 u12 12) u76 76),Z782,Z782⟩,⟨(R u64 Z1615 64),Z5538,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u127 (R u111 Z2444 111) 127),Z6997,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1053,Z5016,Z1053,Z1053⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5809,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R Z2767 u125 125),Z7216,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z4408,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1207,(R (R Z5175 u84 84) u120 120),Z1207,Z1207⟩,⟨Z2033,(R Z6755 u95 95),Z2033,Z2033⟩,⟨(R u121 Z3058 121),Z7447,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z4769 u12 12) u76 76),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1394,Z5371,Z1394,Z1394⟩,⟨Z2245,(R Z6895 u74 74),Z2245,Z2245⟩,⟨Z3447,Z7692,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4864 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),(R Z5569 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),(R (R Z7059 u74 74) u95 95),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3996 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5060 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1921,(R Z5847 u120 120),Z1921,Z1921⟩,⟨Z2848,Z7266,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z332 71),Z4655,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1270 121),Z5206,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),Z6782,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7513 u95 95),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z646 u79 79),(R (R Z4790 u12 12) u76 76),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1433,Z5424,Z1433,Z1433⟩,⟨(R u100 Z2285 100),Z6926,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3505,(R Z7776 u95 95),Z3505,Z3505⟩⟩,⟨⟨Z882,(R (R Z4885 u12 12) u76 76),Z882,Z882⟩,⟨(R u100 Z1740 100),Z5623,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7082 u74 74),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3707⟩⟩,⟨⟨⟨Z141,(R (R Z4036 u12 12) u76 76),Z141,Z141⟩,⟨(R Z1127 u94 94),(R Z5096 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1960,Z6362,Z1960,Z1960⟩,⟨(R u57 Z2946 57),Z7314,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4716,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1336 u94 94),Z5266,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2138,Z6812,Z2138,Z2138⟩,⟨Z3351,Z7572,Z3351,Z3351⟩⟩,⟨⟨Z693,(R (R Z4809 u12 12) u76 76),Z693,Z693⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5478 u120 120),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u126 Z2380 126),Z6954,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3546⟩,⟨⟨Z926,(R Z4914 u84 84),Z926,Z926⟩,⟨Z1776,Z5736,Z1776,Z1776⟩,⟨(R u116 Z2643 116),(R Z7102 u74 74),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z984,Z4960,Z984,Z984⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5789,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2719,Z7176,Z2719,Z2719⟩⟩,⟨⟨Z286,(R Z4176 u84 84),Z286,Z286⟩,⟨Z1182,(R Z5146 u84 84),Z1182,Z1182⟩,⟨(R u71 Z2007 71),(R Z6736 u74 74),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),Z7388,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4755 u12 12) u76 76) u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1369,(R Z5324 u120 120),Z1369,Z1369⟩,⟨(R u111 Z2220 111),Z6874,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3415,Z7633,Z3415,Z3415⟩⟩,⟨⟨Z800,(R (R (R Z4835 u12 12) u76 76) u120 120),Z800,Z800⟩,⟨Z1649,Z5543,Z1649,Z1649⟩,⟨(R u64 Z2473 64),Z7022,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1064,(R Z5026 u120 120),Z1064,Z1064⟩,⟨Z1879,Z5821,Z1879,Z1879⟩,⟨(R u126 Z2803 126),Z7220,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4524,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5185 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2053 u36 36),Z6759,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u64 Z3090 64),Z7490,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z602,(R (R Z4775 u12 12) u76 76),Z602,Z602⟩,⟨Z1399,Z5388,Z1399,Z1399⟩,⟨(R (R Z2264 u12 12) u36 36),Z6901,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3456,Z7719,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4869 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1701 65),(R Z5574 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2535 121),(R Z7063 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4008 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,(R (R Z5070 u84 84) u120 120),Z1103,Z1103⟩,⟨Z1925,Z5858,Z1925,Z1925⟩,⟨(R u127 Z2862 127),Z7294,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4664 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),(R Z5219 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2102 57),Z6794,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7517,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4794 u12 12) u76 76),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5429,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6933,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3515⟩,⟨⟨Z897,(R (R Z4890 u12 12) u76 76),Z897,Z897⟩,⟨(R u100 Z1749 100),Z5641,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u116 Z2589 116),(R Z7087 u74 74),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3713⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4044 u12 12) u76 76),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u7 Z1135 7),(R Z5105 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1966,(R Z6578 u95 95),Z1966,Z1966⟩,⟨(R u121 Z2951 121),Z7324,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4734 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1341,Z5275,Z1341,Z1341⟩,⟨(R (R Z2157 u46 46) u58 58),Z6823,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3357,Z7581,Z3357,Z3357⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R Z4816 u12 12) u76 76),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1564,Z5486,Z1564,Z1564⟩,⟨(R u126 Z2388 126),Z6963,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3563⟩,⟨⟨Z943,(R Z4919 u84 84),Z943,Z943⟩,⟨(R Z1789 u36 36),(R Z5747 u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 Z2647 116),(R Z7114 u74 74),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3833,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z996 u52 52),(R Z4976 u120 120),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5794,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7196,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z290,(R Z4244 u120 120),Z290,Z290⟩,⟨Z1195,(R Z5153 u84 84),Z1195,Z1195⟩,⟨(R u71 Z2016 71),(R Z6744 u74 74),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3034 57),Z7406,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z509,(R (R (R Z4760 u12 12) u76 76) u84 84),Z509,Z509⟩,⟨Z1377,Z5336,Z1377,Z1377⟩,⟨(R u111 Z2226 111),(R Z6887 u74 74),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3425,Z7648,Z3425,Z3425⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z4853 u12 12) u76 76),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R (R Z1657 u95 95) u128 128),Z5549,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨(R u111 Z2484 111),(R Z7037 u74 74),(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3903 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1073,Z5040,Z1073,Z1073⟩,⟨Z1899,Z5826,Z1899,Z1899⟩,⟨(R u126 Z2816 126),Z7232,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4571,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,Z5193,Z1235,Z1235⟩,⟨(R u100 Z2061 100),Z6766,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R Z3120 u128 128),Z7495,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z618,(R (R Z4780 u12 12) u76 76),Z618,Z618⟩,⟨Z1407,(R Z5400 u120 120),Z1407,Z1407⟩,⟨Z2269,Z6912,Z2269,Z2269⟩,⟨Z3472,(R Z7737 u95 95),Z3472,Z3472⟩⟩,⟨⟨Z864,(R (R (R Z4873 u12 12) u76 76) u120 120),Z864,Z864⟩,⟨Z1712,Z5582,Z1712,Z1712⟩,⟨(R u121 Z2544 121),(R Z7071 u74 74),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4016 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1109,(R Z5077 u84 84),Z1109,Z1109⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5866 u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u127 Z2869 127),Z7299,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4684 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1288,Z5227,Z1288,Z1288⟩,⟨(R u121 Z2119 121),Z6799,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3321,(R Z7533 u95 95),Z3321,Z3321⟩⟩,⟨⟨Z657,(R (R Z4799 u12 12) u76 76),Z657,Z657⟩,⟨Z1464,(R Z5461 u120 120),Z1464,Z1464⟩,⟨(R u111 Z2322 111),Z6938,(R u111 Z2322 111),(R u111 Z2322 111)⟩,Z3522⟩,⟨⟨Z909,(R (R Z4896 u12 12) u76 76),Z909,Z909⟩,⟨(R u100 Z1753 100),(R Z5714 u120 120),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u116 Z2602 116),(R Z7091 u74 74),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3725⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4112 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5110 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1972,Z6717,Z1972,Z1972⟩,⟨(R u121 Z2956 121),Z7328,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,(R (R Z4741 u12 12) u76 76),Z387,Z387⟩,⟨Z1349,Z5286,Z1349,Z1349⟩,⟨Z2183,Z6833,Z2183,Z2183⟩,⟨Z3375,(R Z7588 u95 95),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4821 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1577 u63 63),Z5497,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2394 126),Z6972,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3569⟩,⟨⟨(R Z966 u84 84),Z4931,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z1793 100),Z5759,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2652,(R Z7131 u74 74),Z2652,Z2652⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3801,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z972,Z4946,Z972,Z972⟩,⟨Z1817,(R Z5776 u120 120),Z1817,Z1817⟩,⟨Z2659,(R Z7146 u74 74),Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4136 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5118 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1977,Z6726,Z1977,Z1977⟩,⟨(R (R u121 Z2964 121) u125 125),Z7348,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4747 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1359,Z5296,Z1359,Z1359⟩,⟨Z2189,Z6844,Z2189,Z2189⟩,⟨Z3384,Z7593,Z3384,Z3384⟩⟩,⟨⟨Z774,(R (R Z4828 u12 12) u76 76),Z774,Z774⟩,⟨Z1612,Z5519,Z1612,Z1612⟩,⟨(R u127 (R u111 Z2435 111) 127),Z6988,(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1047,Z5007,Z1047,Z1047⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5804 u120 120),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨Z2761,Z7210,Z2761,Z2761⟩⟩,⟨⟨Z296,Z4308,Z296,Z296⟩,⟨Z1203,(R (R Z5169 u84 84) u120 120),Z1203,Z1203⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6752,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7418,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z519,(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120),Z519,Z519⟩,⟨(R Z1390 u95 95),Z5350,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2239,(R (R Z6892 u74 74) u95 95),Z2239,Z2239⟩,⟨Z3443,Z7674,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4861 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1672 1),(R Z5563 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2506 u128 128),(R Z7055 u74 74),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3988 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1079,Z5052,Z1079,Z1079⟩,⟨Z1909,Z5841,Z1909,Z1909⟩,⟨Z2828,Z7251,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z326 71),Z4631,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1250 57),Z5200,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2080 u120 120),Z6774,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u127 (R u111 Z3254 111) 127),Z7507,(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨Z632,(R (R Z4786 u12 12) u76 76),Z632,Z632⟩,⟨Z1421,Z5420,Z1421,Z1421⟩,⟨(R u100 Z2279 100),(R Z6923 u95 95),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3500,Z7759,Z3500,Z3500⟩⟩,⟨⟨Z877,(R (R Z4881 u12 12) u76 76),Z877,Z877⟩,⟨(R Z1734 u36 36),Z5615,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2556,(R Z7076 u74 74),Z2556,Z2556⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4028 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5092 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1956,(R Z6146 u74 74),Z1956,Z1956⟩,⟨(R u57 Z2940 57),Z7307,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4703,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5241,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2128 121),Z6808,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3328,Z7548,Z3328,Z3328⟩⟩,⟨⟨Z680,(R (R Z4806 u12 12) u76 76),Z680,Z680⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z5473,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R u111 Z2336 111),Z6946,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3531⟩,⟨⟨(R Z914 u84 84),(R Z4905 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1758,(R Z5729 u120 120),Z1758,Z1758⟩,⟨(R Z2637 u52 52),(R Z7099 u74 74),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3808,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z978,Z4956,Z978,Z978⟩,⟨(R u100 Z1849 100),(R Z5783 u120 120),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u116 (R u100 Z2700 100) 116),(R Z7163 u74 74),(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨Z268,(R Z4166 u84 84),Z268,Z268⟩,⟨(R u71 Z1171 71),(R (R Z5124 u84 84) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1990 7),(R Z6733 u74 74),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7377,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z436 u74 74),(R (R (R Z4752 u12 12) u76 76) u84 84),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1364,Z5313,Z1364,Z1364⟩,⟨(R Z2212 u47 47),Z6864,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3390,Z7613,Z3390,Z3390⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4832 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u64 Z1616 64),(R Z5539 u120 120),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u111 (R Z2449 u79 79) 111),(R Z7003 u95 95),(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1054,(R Z5018 u120 120),Z1054,Z1054⟩,⟨(R u100 Z1866 100),(R Z5811 u120 120),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2769 u125 125),Z7217,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4412 u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1210,(R Z5176 u84 84),Z1210,Z1210⟩,⟨Z2038,Z6756,Z2038,Z2038⟩,⟨(R u121 Z3059 121),Z7448,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4771 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1395,(R Z5379 u120 120),Z1395,Z1395⟩,⟨Z2248,(R Z6896 u74 74),Z2248,Z2248⟩,⟨Z3449,Z7693,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4865 u12 12) u76 76) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),Z5570,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),(R Z7060 u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3997 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5063 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1922,Z5848,Z1922,Z1922⟩,⟨(R Z2849 u63 63),Z7267,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4661 u120 120),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u121 Z1271 121),Z5212,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2091 57),Z6787,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7514,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4791 u12 12) u76 76),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5425,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R Z2291 u76 76),Z6927,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3506,(R Z7782 u95 95),Z3506,Z3506⟩⟩,⟨⟨Z885,(R (R (R Z4886 u12 12) u76 76) u120 120),Z885,Z885⟩,⟨(R u100 Z1741 100),Z5630,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7083 u74 74),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3708⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4038 u12 12) u76 76) u120 120),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1128 u94 94),(R (R Z5099 u84 84) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1962,Z6410,Z1962,Z1962⟩,⟨(R u57 Z2947 57),Z7316,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4722 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1337 u74 74) u94 94),Z5270,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2140,Z6813,Z2140,Z2140⟩,⟨Z3352,Z7573,Z3352,Z3352⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R (R Z4810 u12 12) u76 76) u120 120),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1554,Z5479,Z1554,Z1554⟩,⟨(R u126 Z2382 126),Z6955,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3547⟩,⟨⟨Z938,(R Z4915 u84 84),Z938,Z938⟩,⟨Z1777,(R Z5740 u120 120),Z1777,Z1777⟩,⟨(R u116 Z2644 116),(R Z7103 u74 74),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3824,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z987,Z4961,Z987,Z987⟩,⟨(R u100 Z1853 100),Z5791,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2735,Z7177,Z2735,Z2735⟩⟩,⟨⟨Z287,(R (R Z4180 u84 84) u120 120),Z287,Z287⟩,⟨Z1191,(R Z5148 u84 84),Z1191,Z1191⟩,⟨(R u71 Z2010 71),(R Z6737 u74 74),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3022 57),Z7398,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z4757 u12 12) u76 76) u84 84),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1370,Z5325,Z1370,Z1370⟩,⟨(R u111 Z2222 111),(R Z6884 u74 74),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3417,Z7637,Z3417,Z3417⟩⟩,⟨⟨Z804,(R (R Z4836 u12 12) u76 76),Z804,Z804⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z5546,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R u64 Z2474 64),Z7026,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1067,Z5027,Z1067,Z1067⟩,⟨Z1893,Z5823,Z1893,Z1893⟩,⟨(R u126 Z2806 126),Z7221,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4535,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5187 u84 84) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2055 u36 36),Z6763,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z3095 u52 52) u58 58),Z7491,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z609,(R (R Z4776 u12 12) u76 76),Z609,Z609⟩,⟨Z1401,(R Z5394 u120 120),Z1401,Z1401⟩,⟨(R (R Z2266 u12 12) u36 36),Z6906,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3469,Z7723,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4870 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1703 65),Z5575,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2538 121),(R Z7064 u74 74),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4010 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R Z5071 u84 84),Z1105,Z1105⟩,⟨Z1928,(R Z5860 u120 120),Z1928,Z1928⟩,⟨(R u127 Z2865 127),Z7296,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4668,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),Z5220,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2112 121),Z6795,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3317,Z7518,Z3317,Z3317⟩⟩,⟨⟨Z652,(R (R Z4795 u12 12) u76 76),Z652,Z652⟩,⟨(R (R Z1446 u76 76) u84 84),Z5436,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6935,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3517⟩,⟨⟨Z899,(R (R (R Z4891 u12 12) u76 76) u120 120),Z899,Z899⟩,⟨(R u100 Z1750 100),Z5645,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u116 Z2590 116),(R Z7088 u74 74),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3715⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4052 u84 84),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u7 Z1137 7),(R Z5106 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1968,(R Z6713 u74 74),Z1968,Z1968⟩,⟨(R u121 Z2952 121),Z7325,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4736 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1344,Z5278,Z1344,Z1344⟩,⟨(R (R Z2159 u46 46) u58 58),Z6829,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3359,Z7582,Z3359,Z3359⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R (R Z4817 u12 12) u76 76),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1565,(R Z5491 u120 120),Z1565,Z1565⟩,⟨(R u126 Z2390 126),Z6965,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3564⟩,⟨⟨Z954,Z4921,Z954,Z954⟩,⟨(R Z1790 u36 36),Z5748,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u116 Z2648 116),(R Z7122 u74 74),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,Z4977,Z1023,Z1023⟩,⟨(R u100 Z1857 100),Z5796,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7202,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z291,Z4248,Z291,Z291⟩,⟨Z1197,(R (R Z5154 u84 84) u120 120),Z1197,Z1197⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6748,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7407,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z512,(R (R (R Z4761 u12 12) u76 76) u84 84),Z512,Z512⟩,⟨Z1381,(R Z5337 u120 120),Z1381,Z1381⟩,⟨(R u111 Z2228 111),(R Z6888 u74 74),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3427,(R Z7654 u95 95),Z3427,Z3427⟩⟩,⟨⟨(R Z808 u79 79),(R (R Z4854 u12 12) u76 76),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5551,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u111 Z2485 111),(R Z7039 u74 74),(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3976 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1074,Z5042,Z1074,Z1074⟩,⟨Z1900,(R Z5829 u120 120),Z1900,Z1900⟩,⟨(R u126 Z2818 126),Z7241,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4580 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1239 57),Z5194,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 Z2067 100),Z6768,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z3204 126),Z7497,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z620,(R (R (R Z4781 u12 12) u76 76) u120 120),Z620,Z620⟩,⟨Z1409,Z5401,Z1409,Z1409⟩,⟨(R u100 Z2270 100),Z6918,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3475,Z7742,Z3475,Z3475⟩⟩,⟨⟨Z866,(R (R Z4874 u12 12) u76 76),Z866,Z866⟩,⟨Z1717,(R Z5584 u120 120),Z1717,Z1717⟩,⟨(R u121 Z2547 121),(R Z7072 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4020 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R Z5079 u84 84),Z1114,Z1114⟩,⟨Z1951,(R Z5869 u120 120),Z1951,Z1951⟩,⟨(R Z2874 u120 120),Z7300,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4688,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1302,Z5229,Z1302,Z1302⟩,⟨(R u121 Z2121 121),Z6800,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3322,(R Z7535 u95 95),Z3322,Z3322⟩⟩,⟨⟨Z663,(R (R Z4800 u12 12) u76 76),Z663,Z663⟩,⟨(R (R Z1470 u30 30) u61 61),Z5462,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u111 Z2323 111),Z6939,(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3524⟩,⟨⟨Z910,(R (R (R Z4898 u12 12) u76 76) u120 120),Z910,Z910⟩,⟨(R u100 Z1754 100),Z5715,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2611,(R Z7095 u74 74),Z2611,Z2611⟩,Z3726⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4116,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5111 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1973,Z6719,Z1973,Z1973⟩,⟨(R u121 Z2957 121),Z7332,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4742 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1351,(R Z5289 u120 120),Z1351,Z1351⟩,⟨(R Z2185 u74 74),Z6834,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3376,Z7589,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4822 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1578 u63 63),(R Z5500 u120 120),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2396,Z6976,Z2396,Z2396⟩,Z3570⟩,⟨⟨(R Z967 u84 84),(R Z4934 u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z1794 100),(R Z5765 u120 120),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2655,(R Z7132 u74 74),Z2655,Z2655⟩,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3803,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z973,Z4947,Z973,Z973⟩,⟨(R u100 Z1845 100),Z5777,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2665,(R Z7147 u74 74),Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4148 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5121 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1981 7),Z6727,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7356,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4748 u12 12) u76 76) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1361,(R Z5300 u120 120),Z1361,Z1361⟩,⟨Z2198,(R Z6850 u95 95),Z2198,Z2198⟩,⟨Z3385,Z7596,Z3385,Z3385⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4829 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u64 Z1613 64),Z5534,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u127 (R u111 Z2439 111) 127),Z6993,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1049,Z5012,Z1049,Z1049⟩,⟨(R u100 Z1862 100),Z5805,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2764,Z7211,Z2764,Z2764⟩⟩,⟨⟨Z297,(R Z4360 u120 120),Z297,Z297⟩,⟨Z1205,(R Z5170 u84 84),Z1205,Z1205⟩,⟨Z2030,Z6753,Z2030,Z2030⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7428,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z535,(R (R (R Z4766 u12 12) u76 76) u84 84),Z535,Z535⟩,⟨(R Z1392 u95 95),Z5368,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2242,(R Z6893 u74 74),Z2242,Z2242⟩,⟨Z3445,Z7677,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4862 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),Z5564,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,(R Z7057 u74 74),Z2507,Z2507⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3990 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1082,(R Z5054 u120 120),Z1082,Z1082⟩,⟨Z1919,(R Z5844 u120 120),Z1919,Z1919⟩,⟨Z2831,Z7252,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z328 71),(R Z4640 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1265 121),Z5201,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2083,Z6779,Z2083,Z2083⟩,⟨(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),Z7508,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨Z635,(R (R Z4788 u12 12) u76 76),Z635,Z635⟩,⟨Z1424,Z5421,Z1424,Z1424⟩,⟨Z2280,Z6924,Z2280,Z2280⟩,⟨Z3501,Z7765,Z3501,Z3501⟩⟩,⟨⟨Z879,(R (R Z4883 u12 12) u76 76),Z879,Z879⟩,⟨(R Z1735 u36 36),Z5617,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2560,(R Z7077 u74 74),Z2560,Z2560⟩,Z3694⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4030 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1124 u94 94),(R Z5094 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1957,(R Z6154 u74 74),Z1957,Z1957⟩,⟨(R u57 Z2941 57),Z7309,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4704,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5245,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2131,Z6810,Z2131,Z2131⟩,⟨Z3339,Z7557,Z3339,Z3339⟩⟩,⟨⟨Z682,(R (R Z4807 u12 12) u76 76),Z682,Z682⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z5474,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R Z2346 u125 125),Z6951,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3534⟩,⟨⟨Z915,(R Z4908 u84 84),Z915,Z915⟩,⟨Z1763,Z5730,Z1763,Z1763⟩,⟨(R u116 Z2640 116),(R Z7100 u74 74),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3818,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z981,Z4957,Z981,Z981⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5784,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u116 (R u100 Z2706 100) 116),Z7174,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨Z269,(R Z4171 u84 84),Z269,Z269⟩,⟨(R u71 Z1174 71),(R Z5125 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1993 7),(R Z6734 u74 74),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,Z7383,Z3018,Z3018⟩⟩,⟨⟨Z459,(R (R (R Z4753 u12 12) u76 76) u84 84),Z459,Z459⟩,⟨Z1365,Z5320,Z1365,Z1365⟩,⟨(R u111 Z2216 111),Z6869,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3412,Z7619,Z3412,Z3412⟩⟩,⟨⟨Z798,(R (R Z4833 u12 12) u76 76),Z798,Z798⟩,⟨Z1623,Z5540,Z1623,Z1623⟩,⟨Z2454,Z7017,Z2454,Z2454⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1056,Z5019,Z1056,Z1056⟩,⟨Z1871,(R Z5814 u120 120),Z1871,Z1871⟩,⟨(R Z2770 u125 125),(R Z7218 u95 95),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z4416,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1222,(R (R Z5180 u84 84) u120 120),Z1222,Z1222⟩,⟨Z2044,Z6757,Z2044,Z2044⟩,⟨(R u121 Z3060 121),(R Z7455 u95 95),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z4773 u12 12) u76 76),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1396,Z5383,Z1396,Z1396⟩,⟨Z2254,(R Z6897 u74 74),Z2254,Z2254⟩,⟨Z3451,(R Z7699 u95 95),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4866 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1698 65),Z5572,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2521 57),(R Z7061 u74 74),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3998 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5064 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1923,(R Z5850 u120 120),Z1923,Z1923⟩,⟨(R Z2850 u63 63),Z7278,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z334,(R Z4662 u120 120),Z334,Z334⟩,⟨(R u121 Z1274 121),Z5214,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2095 57),Z6788,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7515,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R Z649 u79 79),(R (R Z4792 u12 12) u76 76),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R Z1442 u84 84),Z5426,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2295,Z6928,Z2295,Z2295⟩,⟨Z3509,(R Z7786 u95 95),Z3509,Z3509⟩⟩,⟨⟨Z887,(R (R Z4887 u12 12) u76 76),Z887,Z887⟩,⟨Z1743,(R Z5635 u120 120),Z1743,Z1743⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7084 u74 74),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3710⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R (R Z4040 u12 12) u76 76) u120 120),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1129,(R Z5100 u84 84),Z1129,Z1129⟩,⟨Z1963,Z6426,Z1963,Z1963⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7320,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4724 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1339 u74 74) u94 94),Z5271,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2145,Z6814,Z2145,Z2145⟩,⟨Z3353,Z7578,Z3353,Z3353⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R (R Z4811 u12 12) u76 76),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1556,Z5482,Z1556,Z1556⟩,⟨(R u126 Z2384 126),Z6959,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3550⟩,⟨⟨Z940,(R Z4917 u84 84),Z940,Z940⟩,⟨(R Z1787 u36 36),Z5741,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 Z2645 116),(R Z7107 u74 74),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3825,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z992 u52 52),(R Z4963 u120 120),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5792,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7182,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z288,(R Z4184 u84 84),Z288,Z288⟩,⟨Z1193,(R Z5149 u84 84),Z1193,Z1193⟩,⟨(R u111 (R u71 Z2012 71) 111),(R (R Z6739 u74 74) u95 95),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u57 Z3032 57),Z7400,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z466 u12 12),(R (R (R Z4758 u12 12) u76 76) u84 84),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1375,Z5329,Z1375,Z1375⟩,⟨Z2224,(R Z6885 u74 74),Z2224,Z2224⟩,⟨Z3420,Z7639,Z3420,Z3420⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R Z4849 u12 12) u76 76),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z5547,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R u111 Z2481 111),Z7027,(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,Z5037,Z1070,Z1070⟩,⟨Z1894,Z5824,Z1894,Z1894⟩,⟨(R u126 Z2807 126),Z7222,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4544 u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5188 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u100 Z2057 100),Z6764,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u116 Z3106 116),Z7493,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z611,(R (R Z4777 u12 12) u76 76),Z611,Z611⟩,⟨Z1403,Z5395,Z1403,Z1403⟩,⟨(R (R Z2267 u12 12) u36 36),Z6909,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3470,(R Z7735 u95 95),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4871 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1704 65),Z5577,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),(R Z7068 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4012 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1106,(R Z5074 u84 84),Z1106,Z1106⟩,⟨Z1931,(R Z5863 u120 120),Z1931,Z1931⟩,⟨(R u127 Z2866 127),Z7297,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4675,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1280 121),Z5222,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2115 121),Z6796,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3318,Z7525,Z3318,Z3318⟩⟩,⟨⟨Z653,(R (R (R Z4796 u12 12) u76 76) u120 120),Z653,Z653⟩,⟨Z1447,(R Z5440 u120 120),Z1447,Z1447⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6936,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3519⟩,⟨⟨Z907,(R (R Z4892 u12 12) u76 76),Z907,Z907⟩,⟨(R u100 Z1751 100),Z5648,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u116 Z2598 116),(R Z7089 u74 74),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4080,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),(R Z5107 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1969,Z6715,Z1969,Z1969⟩,⟨(R u121 Z2953 121),Z7326,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4738 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1346,(R Z5282 u120 120),Z1346,Z1346⟩,⟨(R (R Z2161 u46 46) u58 58),Z6831,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3372,Z7583,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4819 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1574,Z5492,Z1574,Z1574⟩,⟨(R u126 Z2391 126),Z6966,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3566⟩,⟨⟨Z958,Z4926,Z958,Z958⟩,⟨Z1791,(R Z5750 u120 120),Z1791,Z1791⟩,⟨(R u116 Z2649 116),(R Z7123 u74 74),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3837,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1032,Z4980,Z1032,Z1032⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5798,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2748,Z7204,Z2748,Z2748⟩⟩,⟨⟨Z293,(R Z4304 u120 120),Z293,Z293⟩,⟨Z1199,(R Z5155 u84 84),Z1199,Z1199⟩,⟨(R u71 Z2019 71),Z6749,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),Z7412,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4762 u12 12) u76 76) u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1387,Z5345,Z1387,Z1387⟩,⟨(R u111 Z2232 111),(R Z6889 u74 74),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3428,Z7661,Z3428,Z3428⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R (R Z4856 u12 12) u76 76) u120 120),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1659,Z5555,Z1659,Z1659⟩,⟨(R u111 Z2487 111),(R Z7040 u74 74),(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z3978 u12 12) u76 76) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1075,(R Z5044 u120 120),Z1075,Z1075⟩,⟨Z1902,Z5833,Z1902,Z1902⟩,⟨(R Z2821 u120 120),Z7242,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4584,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1242 57),Z5195,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2069 100),(R Z6770 u95 95),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 Z3205 126),Z7501,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z621,(R (R Z4782 u12 12) u76 76),Z621,Z621⟩,⟨Z1412,(R Z5405 u120 120),Z1412,Z1412⟩,⟨Z2271,Z6919,Z2271,Z2271⟩,⟨Z3491,Z7750,Z3491,Z3491⟩⟩,⟨⟨Z868,(R (R Z4876 u12 12) u76 76),Z868,Z868⟩,⟨Z1720,Z5606,Z1720,Z1720⟩,⟨(R u121 Z2548 121),(R (R Z7073 u74 74) u95 95),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4022 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1115,(R Z5080 u84 84),Z1115,Z1115⟩,⟨Z1952,Z6006,Z1952,Z1952⟩,⟨(R u64 Z2886 64),Z7301,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4695,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5231,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2123 121),Z6801,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3323,Z7539,Z3323,Z3323⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4802 u12 12) u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5466,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u111 Z2325 111),Z6940,(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3525⟩,⟨⟨(R Z911 u84 84),(R (R Z4899 u12 12) u76 76),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1755,(R Z5722 u120 120),Z1755,Z1755⟩,⟨Z2613,(R Z7096 u74 74),Z2613,Z2613⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4126 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5112 u84 84) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1974,Z6720,Z1974,Z1974⟩,⟨(R u121 Z2961 121),Z7333,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4744 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1352,Z5290,Z1352,Z1352⟩,⟨(R Z2186 u74 74),Z6835,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3378,Z7590,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4823 u12 12) u76 76) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1579 u63 63),Z5501,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u111 Z2428 111),Z6978,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3572⟩,⟨⟨(R Z968 u84 84),Z4935,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u100 Z1796 100),Z5766,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2656,(R Z7133 u74 74),Z2656,Z2656⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3805,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z975,(R Z4949 u120 120),Z975,Z975⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5780 u120 120),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 Z2694 116),(R Z7158 u74 74),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z247,(R Z4154 u84 84),Z247,Z247⟩,⟨(R u71 Z1165 71),(R Z5122 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1984 7),(R Z6731 u74 74),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7358,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4749 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1362,Z5308,Z1362,Z1362⟩,⟨Z2204,Z6857,Z2204,Z2204⟩,⟨Z3386,(R Z7599 u95 95),Z3386,Z3386⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4830 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1614,Z5537,Z1614,Z1614⟩,⟨(R u127 (R u111 Z2441 111) 127),Z6995,(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1051,Z5013,Z1051,Z1051⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5808 u120 120),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R Z2766 u125 125),Z7215,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z298,Z4364,Z298,Z298⟩,⟨Z1206,(R Z5172 u84 84),Z1206,Z1206⟩,⟨Z2032,Z6754,Z2032,Z2032⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7438,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z4768 u12 12) u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R Z1393 u95 95),(R Z5370 u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2243,(R Z6894 u74 74),Z2243,Z2243⟩,⟨Z3446,Z7691,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4863 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),Z5568,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),(R Z7058 u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3992 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1088,(R Z5059 u84 84),Z1088,Z1088⟩,⟨Z1920,Z5845,Z1920,Z1920⟩,⟨Z2832,(R Z7259 u95 95),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z329 71),Z4644,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1268 121),(R Z5205 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2086 57),Z6780,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7512,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z644,(R (R Z4789 u12 12) u76 76),Z644,Z644⟩,⟨Z1427,Z5422,Z1427,Z1427⟩,⟨(R u100 Z2282 100),Z6925,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3503,(R Z7770 u95 95),Z3503,Z3503⟩⟩,⟨⟨Z880,(R (R Z4884 u12 12) u76 76),Z880,Z880⟩,⟨(R u100 Z1739 100),(R Z5622 u120 120),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2570,(R Z7078 u74 74),Z2570,Z2570⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4032 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5095 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1959,Z6270,Z1959,Z1959⟩,⟨(R u57 Z2945 57),Z7312,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4712 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1316,(R Z5265 u120 120),Z1316,Z1316⟩,⟨Z2136,Z6811,Z2136,Z2136⟩,⟨Z3341,Z7568,Z3341,Z3341⟩⟩,⟨⟨Z687,(R (R Z4808 u12 12) u76 76),Z687,Z687⟩,⟨(R (R Z1498 u94 94) u125 125),Z5476,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2377 126),Z6953,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3545⟩,⟨⟨(R Z916 u84 84),(R Z4910 u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1765,(R Z5735 u120 120),Z1765,Z1765⟩,⟨(R u116 Z2642 116),(R Z7101 u74 74),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3821,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z982,Z4959,Z982,Z982⟩,⟨(R u100 Z1851 100),(R Z5786 u120 120),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z7175,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨Z270,(R Z4172 u84 84),Z270,Z270⟩,⟨(R Z1177 u95 95),(R (R Z5145 u84 84) u120 120),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u7 Z1996 7),(R Z6735 u74 74),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),Z7384,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4754 u12 12) u76 76) u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1366,Z5321,Z1366,Z1366⟩,⟨Z2219,Z6870,Z2219,Z2219⟩,⟨Z3413,Z7623,Z3413,Z3413⟩⟩,⟨⟨Z799,(R (R Z4834 u12 12) u76 76),Z799,Z799⟩,⟨(R u64 Z1626 64),Z5542,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2472,Z7018,Z2472,Z2472⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1058,Z5021,Z1058,Z1058⟩,⟨Z1874,(R Z5820 u120 120),Z1874,Z1874⟩,⟨(R Z2771 u125 125),Z7219,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z308 7),Z4425,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1229 u84 84),(R (R Z5184 u84 84) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2052 u36 36),Z6758,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3071,Z7474,Z3071,Z3071⟩⟩,⟨⟨Z599,(R (R Z4774 u12 12) u76 76),Z599,Z599⟩,⟨Z1398,(R Z5387 u120 120),Z1398,Z1398⟩,⟨(R Z2263 u36 36),(R Z6900 u74 74),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3454,Z7712,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4868 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),Z5573,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2522 57),(R Z7062 u74 74),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4000 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5066 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1924,(R Z5857 u120 120),Z1924,Z1924⟩,⟨(R Z2851 u63 63),Z7293,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4663 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),Z5216,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2100 57),Z6793,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7516,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z650,(R (R Z4793 u12 12) u76 76),Z650,Z650⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5428 u120 120),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2313,Z6932,Z2313,Z2313⟩,⟨Z3512,Z7822,Z3512,Z3512⟩⟩,⟨⟨Z895,(R (R Z4889 u12 12) u76 76),Z895,Z895⟩,⟨Z1746,Z5636,Z1746,Z1746⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z7086 u74 74) u95 95),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3712⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4042 u12 12) u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u7 Z1132 7),(R Z5104 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1965,Z6470,Z1965,Z1965⟩,⟨(R u121 Z2949 121),Z7322,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5274 u120 120),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2151,Z6818,Z2151,Z2151⟩,⟨Z3355,Z7580,Z3355,Z3355⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4813 u12 12) u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1558,(R Z5485 u120 120),Z1558,Z1558⟩,⟨(R u126 Z2386 126),Z6961,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3551⟩,⟨⟨Z942,(R (R Z4918 u84 84) u120 120),Z942,Z942⟩,⟨(R Z1788 u36 36),(R Z5744 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 Z2646 116),(R Z7112 u74 74),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z994 u52 52),Z4964,(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R u100 Z1855 100),(R Z5793 u120 120),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7189,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z289,Z4235,Z289,Z289⟩,⟨Z1194,(R Z5150 u84 84),Z1194,Z1194⟩,⟨(R u71 Z2013 71),(R Z6742 u74 74),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3033 57),Z7405,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z493,(R (R (R Z4759 u12 12) u76 76) u84 84),Z493,Z493⟩,⟨Z1376,Z5332,Z1376,Z1376⟩,⟨Z2225,(R Z6886 u74 74),Z2225,Z2225⟩,⟨Z3422,Z7646,Z3422,Z3422⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R Z4850 u12 12) u76 76),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z5548 u120 120),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u111 Z2482 111),Z7033,(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3610⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨Z1072,(R Z5039 u120 120),Z1072,Z1072⟩,⟨Z1897,(R Z5825 u120 120),Z1897,Z1897⟩,⟨(R u126 Z2815 126),Z7226,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4548,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5190 u84 84) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2058,Z6765,Z2058,Z2058⟩,⟨(R u116 Z3117 116),Z7494,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z615,(R (R Z4778 u12 12) u76 76),Z615,Z615⟩,⟨Z1405,Z5397,Z1405,Z1405⟩,⟨(R (R Z2268 u12 12) u36 36),Z6911,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3471,(R Z7736 u95 95),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4872 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1706,(R Z5581 u120 120),Z1706,Z1706⟩,⟨(R u121 Z2542 121),(R Z7069 u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3663⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z4014 u12 12) u76 76),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1108,(R Z5075 u84 84),Z1108,Z1108⟩,⟨Z1937,Z5864,Z1937,Z1937⟩,⟨(R u127 Z2868 127),(R Z7298 u95 95),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z339 7),Z4680,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1282,Z5225,Z1282,Z1282⟩,⟨(R u121 Z2117 121),Z6798,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,Z7527,Z3319,Z3319⟩⟩,⟨⟨Z654,(R (R Z4797 u12 12) u76 76),Z654,Z654⟩,⟨Z1461,Z5441,Z1461,Z1461⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6937 u95 95),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3521⟩,⟨⟨Z908,(R (R (R Z4895 u12 12) u76 76) u120 120),Z908,Z908⟩,⟨(R u100 Z1752 100),(R Z5650 u120 120),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u116 Z2599 116),(R Z7090 u74 74),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4092,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5109 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1971,Z6716,Z1971,Z1971⟩,⟨(R u121 Z2955 121),Z7327,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z386,(R (R Z4740 u12 12) u76 76),Z386,Z386⟩,⟨Z1347,Z5285,Z1347,Z1347⟩,⟨(R (R Z2162 u46 46) u58 58),Z6832,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3373,Z7584,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4820 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1576 u63 63),(R Z5496 u120 120),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R u126 Z2393 126),Z6967,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3568⟩,⟨⟨(R Z964 u84 84),Z4927,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z1792 100),(R Z5758 u120 120),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2651,(R Z7124 u74 74),Z2651,Z2651⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3840,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,Z4989,Z1044,Z1044⟩,⟨(R u100 Z1859 100),(R Z5799 u120 120),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2757,Z7207,Z2757,Z2757⟩⟩,⟨⟨Z294,Z4305,Z294,Z294⟩,⟨Z1200,(R Z5157 u84 84),Z1200,Z1200⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6750,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u121 Z3047 121),Z7413,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4763 u12 12) u76 76) u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1388 u95 95),Z5346,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u111 Z2233 111),(R Z6890 u74 74),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3430,Z7667,Z3430,Z3430⟩⟩,⟨⟨Z811,(R (R Z4857 u12 12) u76 76),Z811,Z811⟩,⟨(R u1 Z1663 1),(R Z5556 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2489 111),(R Z7047 u74 74),(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z3980 u12 12) u76 76) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,Z5045,Z1076,Z1076⟩,⟨Z1903,(R Z5835 u120 120),Z1903,Z1903⟩,⟨Z2825,Z7249,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z322 71),(R Z4610 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1244 57),Z5197,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2071,Z6771,Z2071,Z2071⟩,⟨(R u126 Z3207 126),Z7504,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z625,(R (R Z4784 u12 12) u76 76),Z625,Z625⟩,⟨(R Z1415 u12 12),Z5413,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u100 Z2273 100),Z6920,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3495,Z7754,Z3495,Z3495⟩⟩,⟨⟨Z873,(R (R Z4877 u12 12) u76 76),Z873,Z873⟩,⟨Z1729,Z5608,Z1729,Z1729⟩,⟨(R u121 Z2550 121),(R Z7074 u74 74),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4024 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1118,(R Z5081 u84 84),Z1118,Z1118⟩,⟨Z1954,(R Z6030 u74 74),Z1954,Z1954⟩,⟨Z2888,Z7302,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z343 7),(R Z4699 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5232 u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),Z6802,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3325,Z7542,Z3325,Z3325⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4803 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1490,(R Z5470 u120 120),Z1490,Z1490⟩,⟨(R u111 Z2332 111),Z6941,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3527⟩,⟨⟨(R Z912 u84 84),(R (R (R Z4901 u12 12) u76 76) u120 120),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1756,Z5723,Z1756,Z1756⟩,⟨Z2632,(R Z7097 u74 74),Z2632,Z2632⟩,Z3732⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4130 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5113 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1975,Z6723,Z1975,Z1975⟩,⟨(R u121 Z2962 121),Z7337,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4745 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1355,Z5292,Z1355,Z1355⟩,⟨(R Z2187 u74 74),Z6842,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3380,Z7591,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4824 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1606,Z5504,Z1606,Z1606⟩,⟨(R u127 (R u111 Z2430 111) 127),Z6986,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,Z3574⟩,⟨⟨Z969,Z4937,Z969,Z969⟩,⟨(R u100 Z1797 100),(R Z5771 u120 120),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2657,(R (R Z7139 u74 74) u95 95),Z2657,Z2657⟩,Z3786⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34159 ok34159)
