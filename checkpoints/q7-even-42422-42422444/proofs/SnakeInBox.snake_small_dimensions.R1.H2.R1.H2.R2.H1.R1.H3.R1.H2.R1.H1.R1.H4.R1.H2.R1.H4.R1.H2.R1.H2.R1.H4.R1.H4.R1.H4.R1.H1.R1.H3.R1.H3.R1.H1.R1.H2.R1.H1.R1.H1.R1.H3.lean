import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s27293 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 128654404042796) (lf 90117) (lf 90117)) (node (lf 1958059) (lf 9150539933640156676168) (lf 1958059) (lf 1958059)) (node (lf 14430134419) (lf 630578719991365640) (lf 14430134419) (lf 14430134419)) (node (lf 136905708437688) (lf 8781442897289941483546) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 94568470126724) (lf 123159932829786) (lf 94568470126724) (lf 94568470126724)) (node (lf 9076653868811560468630) (lf 1130494775062216712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 6051198665889813790732) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 882796792335859750) (lf 3293463) (lf 3293463))) (node (node (lf 32437539397651) (lf 837768491032854580) (lf 32437539397651) (lf 32437539397651)) (node (lf 13624713411) (lf 1103492969447112726) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012188368994) (lf 6051225691885624573972) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3162443) (lf 882809986475393086) (lf 3162443) (lf 3162443))) (node (node (lf 10773132750418740527108) (lf 954865381221597242) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979623499) (lf 138000118513706) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856897103) (lf 7453250300183650320406) (lf 62129856897103) (lf 62129856897103)) (lf 524299))) (node (node (node (lf 1597587) (lf 119858981978166) (lf 1597587) (lf 1597587)) (node (lf 3959873587) (lf 9150593983432754987092) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 675614716265152520) (lf 1761367) (lf 1761367)) (node (lf 8523735135) (lf 1071941381092212762) (lf 8523735135) (lf 8523735135))) (node (node (lf 10403111059) (lf 136354877866086) (lf 10403111059) (lf 10403111059)) (node (lf 1414164371814629418) (lf 1130525561388253192) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14967062742) (lf 7453160222693544607756) (lf 14967062742) (lf 14967062742)) (node (lf 3195173) (lf 909820588586516522) (lf 3195173) (lf 3195173))) (node (node (lf 1286173) (lf 9150539922645040398388) (lf 1286173) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 1130511268944838682) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755045) (lf 765693306419363860) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391829) (lf 1071964470836330564) (lf 3391829) (lf 3391829))) (node (node (lf 1324087979878400006) (lf 8855419042361449857082) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 44535388921925) (lf 1103486374658949176) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584210993) (lf 8781478923887937257494) (lf 7584210993) (lf 7584210993)) (lf 125354795368476))) (node (node (node (lf 11074084997) (lf 14630469696) (lf 11074084997) (lf 11074084997)) (node (lf 1387137825643986964) (lf 1053962168028708954) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769429) (lf 7453223270889304653832) (lf 66526963769429) (lf 66526963769429)) (node (lf 3219847) (lf 909815091565248544) (lf 3219847) (lf 3219847))) (node (node (lf 14295474325) (lf 1053936877918748716) (lf 14295474325) (lf 14295474325)) (node (lf 12685107357) (lf 134699570298892) (lf 12685107357) (lf 12685107357)) (node (lf 7181475939) (lf 765688908372852748) (lf 7181475939) (lf 7181475939)) (node (lf 3244337) (lf 8781505959779352690736) (lf 3244337) (lf 3244337))) (node (node (lf 121506572181645) (lf 8043618185729653817398) (lf 121506572181645) (lf 121506572181645)) (node (lf 8412670172896167502018) (lf 1103503965234642976) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904835899593) (lf 999880487445594132) (lf 136904835899593) (lf 136904835899593)) (node (lf 3318163) (lf 1044957166320730200) (lf 3318163) (lf 3318163))) (node (node (lf 129204227498147) (lf 112158642372672) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465227) (lf 1130525565012131902) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 999881586957221910) (lf 2007219) (lf 2007219)) (lf 837755296893321244))) (node (node (node (lf 13490004101) (lf 125358016593996) (lf 13490004101) (lf 13490004101)) (node (lf 65424633159703) (lf 9150666050922397696102) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245066907) (lf 7453367386077380771848) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 7453313358275015016484) (lf 3244301) (lf 3244301))) (node (node (lf 10805764245) (lf 8412724198492798189612) (lf 10805764245) (lf 10805764245)) (node (lf 35738356228145) (lf 134700107169812) (lf 35738356228145) (lf 35738356228145)) (node (lf 1603338648727339044) (lf 1044912086343876620) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3359035) (lf 8781650074967428808752) (lf 3359035) (lf 3359035))) (node (node (lf 2617548835) (lf 100064014368822) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 1130507971215212582) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175177963) (lf 7231844335302459260950) (lf 16175177963) (lf 16175177963)) (lf 3285391)) (node (node (lf 103915728511117) (lf 1117015860944044096) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396716465226540220488) (lf 134705744511056) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 8523800679) (lf 7231871359099246788634) (lf 8523800679) (lf 8523800679)) (lf 981870489130188828)))) (node (node (node (node (lf 155655) (lf 100067638165556) (lf 155655) (lf 155655)) (node (lf 1071961176731369638) (lf 9150539935839179931724) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 48933972369429) (lf 7010429355525432049672) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056411) (lf 7231979445490303877146) (lf 2056411) (lf 2056411))) (node (node (lf 918828892453707908) (lf 14630764634) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 66524816023607) (lf 1103483072902791176) (lf 66524816023607) (lf 66524816023607)) (node (lf 52232909938767) (lf 6789068428839538032652) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244315) (lf 8560199068592405823526) (lf 3244315) (lf 3244315))) (node (node (lf 10404368996933625331722) (lf 900818886352961588) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1728707) (lf 1103503964563554326) (lf 1728707) (lf 1728707)) (node (lf 135805726957799) (lf 7010456383720266088468) (lf 135805726957799) (lf 135805726957799)) (node (lf 3440973) (lf 8560199081786545356862) (lf 3440973) (lf 3440973))) (node (node (lf 125906229436579) (lf 1035930175722225722) (lf 125906229436579) (lf 125906229436579)) (node (lf 99740291179273090748661770) (lf 1103483075587145776) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324303) (lf 8781415873493153955862) (lf 69826438324303) (lf 69826438324303)) (lf 102258876825607))) (node (node (node (lf 872488965) (lf 136351656640566) (lf 872488965) (lf 872488965)) (node (lf 12148170899) (lf 8855491114249139077204) (lf 12148170899) (lf 12148170899)) (node (lf 14967038163) (lf 6272586614173472079880) (lf 14967038163) (lf 14967038163)) (node (lf 1040497) (lf 7453250305681208459296) (lf 1040497) (lf 1040497))) (node (node (lf 14161240211) (lf 15704506474) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648923) (lf 1130484879725854732) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332689952801) (lf 6272586616372495335436) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227943) (lf 1044928579018358826) (lf 3227943) (lf 3227943))) (node (node (lf 18143888187405) (lf 8855446060660679245876) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289283) (lf 1130531060154433562) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454227529) (lf 7453313349478921994260) (lf 62129454227529) (lf 62129454227529)) (node (lf 3539285) (lf 111056580640842) (lf 3539285) (lf 3539285))) (node (node (lf 15503646887) (lf 1008908579568877626) (lf 15503646887) (lf 15503646887)) (node (lf 1495239061920104516) (lf 1130514569493037112) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507124990184) (lf 855766398478565398) (lf 132507124990184) (lf 132507124990184)) (lf 10470015004))) (node (node (node (lf 13221601413) (lf 15704342592) (lf 13221601413) (lf 13221601413)) (node (lf 101716973625493) (lf 1026943868799320160) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691900407449987498068) (lf 747672310303211528) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3293443) (lf 8781650066171335786528) (lf 3293443) (lf 3293443))) (node (node (lf 7822230220957683957892) (lf 7822320301741961707564) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 851282596235411612) (lf 1103509461450686476) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 15772459235) (lf 8781442889593360089100) (lf 15772459235) (lf 15772459235)) (node (lf 3391797) (lf 8560172052492199690288) (lf 3391797) (lf 3391797))) (node (node (lf 8117414157133615939724) (lf 8855274924974350483510) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14430052547) (lf 1130496975964553252) (lf 14430052547) (lf 14430052547)) (node (lf 1117024664621449416) (lf 1071938082557329428) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3424613)) (node (node (lf 1417261) (lf 1117009263874179136) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 1130514570298343492) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 1071939182068957206) (lf 2023603) (lf 2023603)) (lf 837755301054070812))) (node (node (node (lf 352267) (lf 119860995244116) (lf 352267) (lf 352267)) (node (lf 101717107957927) (lf 1117021358905032810) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224362949183415074970) (lf 8781532959386884407304) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211535) (lf 7453367401470543560740) (lf 3211535) (lf 3211535))) (node (node (lf 12416458903) (lf 9150611975841031946284) (lf 12416458903) (lf 12416458903)) (node (lf 4362592305) (lf 1130531059751780372) (lf 4362592305) (lf 4362592305)) (node (lf 128108474425541) (lf 5903633724897170210836) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522875) (lf 8781505964177399201848) (lf 3522875) (lf 3522875))) (node (node (lf 6644129827) (lf 963870384271835190) (lf 6644129827) (lf 6644129827)) (node (lf 57730333810761) (lf 134701315194918) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175177957) (lf 8781370837496880168982) (lf 16175177957) (lf 16175177957)) (lf 3359091)) (node (node (lf 6936768500368374268044) (lf 1053968763756265536) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 134705744511064) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 8781397861293667696666) (lf 7986798647) (lf 7986798647)) (lf 1053928083168247836)))) (node (node (node (node (lf 286739) (lf 125356405981236) (lf 286739) (lf 286739)) (node (lf 167133284016172) (lf 1008918475173527628) (lf 167133284016172) (lf 167133284016172)) (node (lf 1531272257522515988) (lf 8781316786604770230280) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056381) (lf 882790194729222170) (lf 2056381) (lf 2056381))) (node (node (lf 1812111379) (lf 136354475212896) (lf 1812111379) (lf 1812111379)) (node (lf 1405189058732695604) (lf 1130511267736879112) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 12913288357932669026382) (lf 666609716033650700) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3440925) (lf 792726998811541546) (lf 3440925) (lf 3440925))) (node (node (lf 102814874558611) (lf 1053941275965259828) (lf 102814874558611) (lf 102814874558611)) (node (lf 1613893) (lf 1130491477735243802) (lf 1613893) (lf 1613893)) (node (lf 16040911075) (lf 693635712381304852) (lf 16040911075) (lf 16040911075)) (node (lf 3440975) (lf 1044939574134636606) (lf 3440975) (lf 3440975))) (node (node (lf 810742502000967812) (lf 102263037624378) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 129206375243971) (lf 1103492971191943216) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192090855) (lf 7453277321781414592534) (lf 132507192090855) (lf 132507192090855)) (lf 126452293746699))) (node (node (node (lf 1409392645) (lf 123157785346106) (lf 1409392645) (lf 1409392645)) (node (lf 12550824099) (lf 8855446079352376918102) (lf 12550824099) (lf 12550824099)) (node (lf 1108007568553951382) (lf 7453178234893030866952) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 991329) (lf 8560081971703559094304) (lf 991329) (lf 991329))) (node (node (lf 46732801187861) (lf 9150395803058917769260) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911211163) (lf 1130491476795719692) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025212065) (lf 7453205258689818394636) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162411) (lf 828759093828583472) (lf 3162411) (lf 3162411))) (node (node (lf 88521223397525) (lf 8855473082258443518004) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907840344261) (lf 1130496975696117792) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789404901) (lf 855765298966937620) (lf 132506789404901) (lf 132506789404901)) (node (lf 3342681) (lf 999910174259609674) (lf 3342681) (lf 3342681))) (node (node (lf 10994520700901422022666) (lf 1053944575842664506) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 121509793800333) (lf 1103503966845255736) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506990739632) (lf 882787995705966614) (lf 132506990739632) (lf 132506990739632)) (lf 6715425576528734748700))) (node (node (node (lf 73735) (lf 112163608428616) (lf 73735) (lf 73735)) (node (lf 1499191) (lf 9150639026026098540640) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 765686709349597192) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 7453232293481722200100) (lf 3178761) (lf 3178761))) (node (node (lf 10256777044238822162438) (lf 8265060173910305767468) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 69823350956087) (lf 1130491477332590612) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007363) (lf 8781478918390379118604) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 8560199074089963962416) (lf 3522869) (lf 3522869))) (node (node (lf 53330676293661) (lf 954863182198341686) (lf 53330676293661) (lf 53330676293661)) (node (lf 14362935490) (lf 1103489671851704356) (lf 14362935490) (lf 14362935490)) (node (lf 1630363545429098570) (lf 7010456384819777716246) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3359079)) (node (node (lf 26941055082509) (lf 117656200593472) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843434573) (lf 138002265931850) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859795) (lf 6125057707475405668378) (lf 1859795) (lf 1859795)) (lf 1008892084880932892))) (node (node (node (lf 9887652997285959254020) (lf 131955623329876) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 135802102669479) (lf 1130484879457419272) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853197) (lf 8781559980984648679432) (lf 14832853197) (lf 14832853197)) (node (lf 3326223) (lf 8191264186018032074788) (lf 3326223) (lf 3326223))) (node (node (lf 12416360585) (lf 8855491092258906521644) (lf 12416360585) (lf 12416360585)) (node (lf 4362543137) (lf 1103472078725873686) (lf 4362543137) (lf 4362543137)) (node (lf 9003074085041039229124) (lf 6493929535256949604372) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277119) (lf 909828285704781880) (lf 3277119) (lf 3277119))) (node (node (lf 15235063971) (lf 1008906380545622070) (lf 15235063971) (lf 15235063971)) (node (lf 12101532535098123517960) (lf 1130504672948715562) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15906676909) (lf 7453223278585886048278) (lf 15906676909) (lf 15906676909)) (lf 3506547)) (node (node (lf 8707709974640019669132) (lf 1117021358502264896) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5704933395) (lf 5460866824533992112136) (lf 5704933395) (lf 5704933395)) (node (lf 16712130743) (lf 765696604417376282) (lf 16712130743) (lf 16712130743)) (lf 100067101294636)))) (node (node (node (node (lf 1204357) (lf 102266795671606) (lf 1204357) (lf 1204357)) (node (lf 16107577516) (lf 8265105231896812109908) (lf 16107577516) (lf 16107577516)) (node (lf 1098999269653364932) (lf 6272568599774962565128) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1941725) (lf 8560199061995336056858) (lf 1941725) (lf 1941725))) (node (node (lf 10134659219) (lf 136354743648356) (lf 10134659219) (lf 10134659219)) (node (lf 136351858475188) (lf 137997836746760) (lf 136351858475188) (lf 136351858475188)) (node (lf 123160269373654) (lf 8781316788803793485836) (lf 123160269373654) (lf 123160269373654)) (node (lf 3211553) (lf 8781478934883053535274) (lf 3211553) (lf 3211553))) (node (node (lf 119857237680274) (lf 7822320306140008218676) (lf 119857237680274) (lf 119857237680274)) (node (lf 46734412161093) (lf 1130496975293464602) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 738671708118220820) (lf 16577781927) (lf 16577781927)) (node (lf 3260753) (lf 909834882774548548) (lf 3260753) (lf 3260753))) (node (node (lf 8412526040113556504708) (lf 963872583295090746) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128657491853515) (lf 134701986283568) (lf 128657491853515) (lf 128657491853515)) (node (lf 131957436268774) (lf 8560081966206000955414) (lf 131957436268774) (lf 131957436268774)) (lf 102265050841116))) (node (node (node (lf 4630683653) (lf 13422362688) (lf 4630683653) (lf 4630683653)) (node (lf 29140480991253) (lf 9150593986731289870426) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348809) (lf 7453205256490795139080) (lf 53332287348809) (lf 53332287348809)) (node (lf 794689) (lf 8781478929385495396384) (lf 794689) (lf 794689))) (node (node (lf 12147925139) (lf 8043618180232095678508) (lf 12147925139) (lf 12147925139)) (node (lf 9224218816401005428890) (lf 1130496974353940492) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101313184) (lf 7453232280287582666764) (lf 15101313184) (lf 15101313184)) (node (lf 3309867) (lf 8781478938181588418608) (lf 3309867) (lf 3309867))) (node (node (lf 88521223348365) (lf 1116991672091082804) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907571875973) (lf 134700912476192) (lf 125907571875973) (lf 125907571875973)) (node (lf 132506789404873) (lf 909808493958610964) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490139) (lf 127550328864848) (lf 3490139) (lf 3490139))) (node (node (lf 10994736881380117200906) (lf 109959619084352) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1062962225558880396) (lf 1130514569895690302) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1666396739890462770) (lf 8191264178321450680342) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 819740898383806492))) (node (node (node (lf 145136138895364) (lf 131954818023496) (lf 145136138895364) (lf 145136138895364)) (node (lf 31339772698647) (lf 1053967665586847844) (lf 31339772698647) (lf 31339772698647)) (node (lf 1558295504352788506) (lf 7231979435594699227144) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293449) (lf 765702102512386084) (lf 3293449) (lf 3293449))) (node (node (lf 14429642899) (lf 918828890439909420) (lf 14429642899) (lf 14429642899)) (node (lf 1432213955031851062) (lf 1103478675661520916) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 8634112179769926238370) (lf 909804096448970764) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522871) (lf 1071953475720052784) (lf 3522871) (lf 3522871))) (node (node (lf 158336117375009) (lf 1035927976698970166) (lf 158336117375009) (lf 158336117375009)) (node (lf 15436792002) (lf 1130534359360454692) (lf 15436792002) (lf 15436792002)) (node (lf 9224444023324234498218) (lf 693636811892932630) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3359083)) (node (node (lf 95119232770189) (lf 1026943867054456896) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418185) (lf 1130531063375659082) (lf 62127843418185) (lf 62127843418185)) (node (lf 2040053) (lf 738675007189975066) (lf 2040053) (lf 2040053)) (lf 85770363207708))) (node (node (node (lf 81000834017453136196747268) (lf 125358687682646) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 9076653869361651925158) (lf 1103469878763061256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101304989) (lf 1044909887320686600) (lf 15101304989) (lf 15101304989)) (node (lf 3162391) (lf 7453313359374526644262) (lf 3162391) (lf 3162391))) (node (node (lf 101165137297544) (lf 819754092523339828) (lf 101165137297544) (lf 101165137297544)) (node (lf 5570601027) (lf 1130500273559961622) (lf 5570601027) (lf 5570601027)) (node (lf 1892455) (lf 675621313334919188) (lf 1892455) (lf 1892455)) (node (lf 3457347) (lf 1044936275599753272) (lf 3457347) (lf 3457347))) (node (node (lf 15235113123) (lf 1080963974583681078) (lf 15235113123) (lf 15235113123)) (node (lf 128106595131529) (lf 1103492970789290026) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856929895) (lf 747680006884605974) (lf 62129856929895) (lf 62129856929895)) (lf 3187075)) (node (node (lf 1564849) (lf 136347898544192) (lf 1564849) (lf 1564849)) (node (lf 14698586323) (lf 6272523563778688778248) (lf 14698586323) (lf 14698586323)) (node (lf 8121032761) (lf 7453277323980437848090) (lf 8121032761) (lf 8121032761)) (lf 116559775957036))))) (node (node (node (node (node (lf 155653) (lf 131952938975276) (lf 155653) (lf 155653)) (node (lf 1564839) (lf 1008916276150272072) (lf 1564839) (lf 1564839)) (node (lf 14698569923) (lf 8781280757807751200776) (lf 14698569923) (lf 14698569923)) (node (lf 1121531563521933496) (lf 7453313352777456877594) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 112160656171140) (lf 128657491050586) (lf 112160656171140) (lf 112160656171140)) (node (lf 1515577) (lf 1130496974085505032) (lf 1515577) (lf 1515577)) (node (lf 53332690034775) (lf 6124985642184786214924) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326231) (lf 909818389563260966) (lf 3326231) (lf 3326231))) (node (node (lf 50029725442067) (lf 8264979113515059462196) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161584323) (lf 1130514567211335702) (lf 14161584323) (lf 14161584323)) (node (lf 13208400238713586335782) (lf 6125012668180596998164) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3195211) (lf 909831583702794302) (lf 3195211) (lf 3195211))) (node (node (lf 10773348923200854310916) (lf 981886979388473402) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979639883) (lf 1130525563669954602) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826572574799) (lf 765694405394120726) (lf 69826572574799) (lf 69826572574799)) (lf 16107044871))) (node (node (node (lf 1597603) (lf 125356540198966) (lf 1597603) (lf 1597603)) (node (lf 12282405043) (lf 1008922873220038740) (lf 12282405043) (lf 12282405043)) (node (lf 48934106587159) (lf 8781325793804024987656) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523735103) (lf 8781695098869074690074) (lf 8523735103) (lf 8523735103))) (node (node (lf 12013723795) (lf 15436071014) (lf 12013723795) (lf 12013723795)) (node (lf 1414164371814629402) (lf 1103509461182251016) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1843297) (lf 675616915288408076) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 909820589123387434) (lf 3227941) (lf 3227941))) (node (node (lf 18143888236565) (lf 8265123228703135580212) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681115941660810297348) (lf 1130514567479771162) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273498697) (lf 7453277320681902964756) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424597) (lf 1044942872669519940) (lf 3424597) (lf 3424597))) (node (node (lf 1324114368157466630) (lf 981886981804605498) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 44535388921869) (lf 1130507972423172152) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856716849) (lf 7231979443291280621590) (lf 62129856716849) (lf 62129856716849)) (lf 126454307012636))) (node (node (node (lf 13221568645) (lf 15033172032) (lf 13221568645) (lf 13221568645)) (node (lf 1387139475112755220) (lf 1080983765792981082) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 66526426865737) (lf 738665111048454152) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227907) (lf 8781559994178788212768) (lf 3227907) (lf 3227907))) (node (node (lf 14295408773) (lf 1080958476085624876) (lf 14295408773) (lf 14295408773)) (node (lf 12685058221) (lf 137998105182220) (lf 12685058221) (lf 12685058221)) (node (lf 7181492323) (lf 7453277316283856453644) (lf 7181492323) (lf 7181492323)) (node (lf 3260721) (lf 7453367408067613327408) (lf 3260721) (lf 3260721))) (node (node (lf 6936696433977169445004) (lf 8264979114614571089974) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8412634141899923931268) (lf 1130525562998865952) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803273) (lf 1044916484390387732) (lf 136905372803273) (lf 136905372803273)) (node (lf 3514795) (lf 1071978764487606360) (lf 3514795) (lf 3514795))) (node (node (lf 129205167038635) (lf 981901273039798336) (lf 129205167038635) (lf 129205167038635)) (node (lf 6376005711) (lf 1130531062570352702) (lf 6376005711) (lf 6376005711)) (node (lf 2056439) (lf 1044917583902015510) (lf 2056439) (lf 2056439)) (lf 7527109337371195686940))) (node (node (node (lf 13422895236) (lf 136353133035596) (lf 13422895236) (lf 13422895236)) (node (lf 93696104730989123407855654) (lf 1080990362862747750) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610245001371) (lf 882780299124572168) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 828752496758816804) (lf 3260685) (lf 3260685))) (node (node (lf 10134659209) (lf 8486511174787770613804) (lf 10134659209) (lf 10134659209)) (node (lf 35738356228129) (lf 137998642053140) (lf 35738356228129) (lf 35738356228129)) (node (lf 13134550210374361710628) (lf 1044912086343942156) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3391803) (lf 8781695110963702595632) (lf 3391803) (lf 3391803))) (node (node (lf 2885984291) (lf 8043699250522946633782) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745221) (lf 1103492970520854566) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726117) (lf 7453205264187376533526) (lf 15906726117) (lf 15906726117)) (lf 3309935)) (node (node (lf 130304007577741) (lf 123153758814272) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396716473473078771788) (lf 138004682096720) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 8523800663) (lf 7453232287984164061210) (lf 8523800663) (lf 8523800663)) (lf 9150593952646429409308)))) (node (node (node (node (lf 548871) (lf 12080119860) (lf 548871) (lf 548871)) (node (lf 1450033) (lf 954875279644983372) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 7453151213295266594824) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056379) (lf 7453340374375221149722) (lf 2056379) (lf 2056379))) (node (node (lf 148439304323078) (lf 125359358771296) (lf 148439304323078) (lf 148439304323078)) (node (lf 66524816023605) (lf 1103486371437723656) (lf 66524816023605) (lf 66524816023605)) (node (lf 69825364451415) (lf 7010429357724455305228) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277083) (lf 8781559997477323096102) (lf 3277083) (lf 3277083))) (node (node (lf 10404369013426366930954) (lf 954862082686713908) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1859779) (lf 1130525562327777302) (lf 1859779) (lf 1859779)) (node (lf 16040927463) (lf 7231817312605183361044) (lf 16040927463) (lf 16040927463)) (node (lf 3457357) (lf 8781560010671462629438) (lf 3457357) (lf 3457357))) (node (node (lf 125906229502117) (lf 1053944574500143162) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291233317385855918090) (lf 1130504673351368752) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438291535) (lf 6789194535126662774806) (lf 69826438291535) (lf 69826438291535)) (lf 126450682822667))) (node (node (node (lf 1409359877) (lf 12214845494) (lf 1409359877) (lf 1409359877)) (node (lf 12550856883) (lf 1053958869493825620) (lf 12550856883) (lf 12550856883)) (node (lf 16577716439) (lf 6493947543058389352456) (lf 16577716439) (lf 16577716439)) (node (lf 1040481) (lf 6789194540624220913696) (lf 1040481) (lf 1040481))) (node (node (lf 7748434236364146507923) (lf 136355548954736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399583387) (lf 1130485979237498892) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510338081) (lf 6493947545257412608012) (lf 6510338081) (lf 6510338081)) (node (lf 3260711) (lf 1071950177185234986) (lf 3260711) (lf 3260711))) (node (node (lf 1279039888305635348) (lf 9150593965840568942644) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125907840311491) (lf 1130534358689366042) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500738633) (lf 828743701202665492) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408215) (lf 999910174259544138) (lf 3408215) (lf 3408215))) (node (node (lf 126456052375714) (lf 1026922978078392378) (lf 126456052375714) (lf 126456052375714)) (node (lf 1495237412451287052) (lf 134702523088952) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1085498367919587504) (lf 8560145016600784257046) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 8486276978811053899804))) (node (node (node (lf 11074183301) (lf 16107044928) (lf 11074183301) (lf 11074183301)) (node (lf 9002857885867424759972) (lf 8855473106447699329120) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691900403601495457864) (lf 6494019600652427411464) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3318163) (lf 8781695102167609573408) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 7896107278036934131756) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1130534357749841932) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 7231952416195958210572) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 909823887121399856) (lf 3424565) (lf 3424565))) (node (node (lf 8117414155484147122316) (lf 9150422830154240180278) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15503794371) (lf 1103478676735262756) (lf 15503794371) (lf 15503794371)) (node (lf 1925227) (lf 8781695095570539806740) (lf 1925227) (lf 1925227)) (lf 3457381)) (node (node (lf 26941055131685) (lf 116556688949312) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 134703328395332) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 8781650060673777647638) (lf 2056419) (lf 2056419)) (lf 900805692213428252))) (node (node (node (lf 614411) (lf 123159530176596) (lf 614411) (lf 614411)) (node (lf 101717107957911) (lf 1117024657439916144) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 909801896888844296) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244303) (lf 882795692287361060) (lf 3244303) (lf 3244303))) (node (node (lf 12416376969) (lf 1026915281496997932) (lf 12416376969) (lf 12416376969)) (node (lf 4362592289) (lf 1130534358286712852) (lf 4362592289) (lf 4362592289)) (node (lf 130307766132901) (lf 6051207677487115059220) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162431) (lf 7453367412465659838520) (lf 3162431) (lf 3162431))) (node (node (lf 11208532131) (lf 8634058111277509328950) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852041) (lf 1130525563401519142) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177933) (lf 6125057705276382412822) (lf 16175177933) (lf 16175177933)) (lf 3391859)) (node (node (lf 8707709976289488486564) (lf 1080990361923141696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839167571) (lf 134706147213400) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 6494019610548032061466) (lf 7986667575) (lf 7986667575)) (lf 9150666010240467468316)))) (node (node (node (node (lf 548883) (lf 126455917625396) (lf 548883) (lf 548883)) (node (lf 1369155863667154988) (lf 9150611993433217990732) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1531270608053633044) (lf 5682272789415183171592) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007277) (lf 909811792493494298) (lf 2007277) (lf 2007277))) (node (node (lf 1812127763) (lf 15033417824) (lf 1812127763) (lf 1812127763)) (node (lf 12416639157) (lf 1103492968507588616) (lf 12416639157) (lf 12416639157)) (node (lf 12913288357932668993614) (lf 666609716570521612) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3490077) (lf 8560081977201117233194) (lf 3490077) (lf 3490077))) (node (node (lf 120409073885339) (lf 1080962874132135988) (lf 120409073885339) (lf 120409073885339)) (node (lf 55530236715075) (lf 1103472078994309146) (lf 55530236715075) (lf 55530236715075)) (node (lf 15504007335) (lf 8559982885914686996500) (lf 15504007335) (lf 15504007335)) (node (lf 3178833) (lf 8781650082664010203198) (lf 3178833) (lf 3178833))) (node (node (lf 1026919682631049378) (lf 8043699252721969889338) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 129207314784459) (lf 1130514568956166192) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194347) (lf 792716003158392854) (lf 16175194347) (lf 16175194347)) (lf 94568469331996))) (node (node (node (lf 2483134469) (lf 128655343566906) (lf 2483134469) (lf 2483134469)) (node (lf 12550824083) (lf 9150593984532266614870) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348821) (lf 693629114774667272) (lf 53332287348821) (lf 53332287348821)) (node (lf 991297) (lf 8781442900588476366880) (lf 991297) (lf 991297))) (node (node (lf 10182836931262867980292) (lf 819749698637578284) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9224227824150620029098) (lf 1103472078054785036) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101313244) (lf 7453223273088327909388) (lf 15101313244) (lf 15101313244)) (node (lf 3195179) (lf 828759094365454384) (lf 3195179) (lf 3195179))) (node (node (lf 88521223397517) (lf 1053941277307781172) (lf 88521223397517) (lf 88521223397517)) (node (lf 112713432342661) (lf 1130507970812559392) (lf 112713432342661) (lf 112713432342661)) (node (lf 136904835916005) (lf 7453367392674450538516) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359067) (lf 1044946171204403274) (lf 3359067) (lf 3359067))) (node (node (lf 10994736873683535806474) (lf 1080966173606936634) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130305886822541) (lf 1103509464403476536) (lf 130305886822541) (lf 130305886822541)) (node (lf 811091) (lf 8781532967083465801750) (lf 811091) (lf 811091)) (lf 810733699129049116))) (node (node (node (lf 188423) (lf 116561655005256) (lf 188423) (lf 188423)) (node (lf 31339772796967) (lf 1053965466563592288) (lf 31339772796967) (lf 31339772796967)) (node (lf 1558297154224275530) (lf 7231916385199915925512) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211529) (lf 6789167521225479897124) (lf 3211529) (lf 3211529))) (node (node (lf 1252047979033059334) (lf 8412634126500250615852) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 69823216705591) (lf 1103472078591655956) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007331) (lf 7453340366678639755276) (lf 15504007331) (lf 15504007331)) (node (lf 3359031) (lf 8781560002974881234992) (lf 3359031) (lf 3359031))) (node (node (lf 158333969637404) (lf 981884780365217846) (lf 158333969637404) (lf 158333969637404)) (node (lf 15436677314) (lf 1103492970386636836) (lf 15436677314) (lf 15436677314)) (node (lf 1630361895557480490) (lf 7231817313704694988822) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3408231)) (node (node (lf 1351106279510458404) (lf 1008926169741606976) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62127843434569) (lf 134703731114058) (lf 62127843434569) (lf 62127843434569)) (node (lf 1859763) (lf 6789140494130157486106) (lf 1859763) (lf 1859763)) (lf 1053928081825726492))) (node (node (node (lf 9887797112474035109892) (lf 136353669906516) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 135802102669463) (lf 1103464381204840456) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832853149) (lf 74772696924168) (lf 14832853149) (lf 14832853149)) (node (lf 3178773) (lf 8781559996377811468324) (lf 3178773) (lf 3178773))) (node (node (lf 12416458889) (lf 1053936879261270060) (lf 12416458889) (lf 12416458889)) (node (lf 4362477601) (lf 1130493676490096662) (lf 4362477601) (lf 4362477601)) (node (lf 9003074085041039229092) (lf 7010438369321756573716) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309887) (lf 8560199078488010473528) (lf 3309887) (lf 3309887))) (node (node (lf 12013854883) (lf 1026920779055136822) (lf 12013854883) (lf 12013854883)) (node (lf 15638012101) (lf 1130507971483648042) (lf 15638012101) (lf 15638012101)) (node (lf 15906480301) (lf 6272640665065582018582) (lf 15906480301) (lf 15906480301)) (lf 3539315)) (node (node (lf 8707709976289488437388) (lf 128651317035072) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107619411) (lf 5534653800828964536328) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 765696604954247194) (lf 16577781943) (lf 16577781943)) (lf 102266124582956)))) (node (node (node (node (lf 1335429) (lf 12214337590) (lf 1335429) (lf 1335429)) (node (lf 1466419) (lf 8855401042256591503444) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364884) (lf 6493929528659879837704) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1941693) (lf 8781559990880253329434) (lf 1941693) (lf 1941693))) (node (node (lf 10403094675) (lf 15301853284) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 134699301928968) (lf 1531963) (lf 1531963)) (node (lf 123160269373654) (lf 6124994649384040972300) (lf 123160269373654) (lf 123160269373654)) (node (lf 3244321) (lf 7453340383171314171946) (lf 3244321) (lf 3244321))) (node (node (lf 119859250954395) (lf 8265042163909842763828) (lf 119859250954395) (lf 119859250954395)) (node (lf 55530505183301) (lf 1130500273828397082) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266394278) (lf 7453232284685629177876) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293521) (lf 107758045757508) (lf 3293521) (lf 3293521))) (node (node (lf 1026919682631049348) (lf 8265123232001670463546) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1053962173263995074) (lf 1103503966308384816) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1974385) (lf 8781442895090918227990) (lf 1974385) (lf 1974385)) (lf 10469507100))) (node (node (node (lf 4630814725) (lf 13690830912) (lf 4630814725) (lf 4630814725)) (node (lf 31339638464533) (lf 1008926171754922074) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769431) (lf 720650713075810312) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162371) (lf 7453340377673756033056) (lf 3162371) (lf 3162371))) (node (node (lf 14295408787) (lf 8633913990591875072044) (lf 14295408787) (lf 14295408787)) (node (lf 9224227823600260169882) (lf 1130507969470382092) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101296800) (lf 747674509326467084) (lf 15101296800) (lf 15101296800)) (node (lf 3457325) (lf 7453340386469849055280) (lf 3457325) (lf 3457325))) (node (node (lf 103914654638221) (lf 837769590544482358) (lf 103914654638221) (lf 103914654638221)) (node (lf 125908377247941) (lf 137999447359520) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835915977) (lf 909808494495481876) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539291) (lf 130849266401360) (lf 3539291) (lf 3539291))) (node (node (lf 12550774955) (lf 1008918473160097856) (lf 12550774955) (lf 12550774955)) (node (lf 1062970472097464460) (lf 138001460625470) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023669) (lf 8560199059796312801302) (lf 2023669) (lf 2023669)) (lf 8633895967397272535068))) (node (node (node (lf 1188989884648439812) (lf 136352864600136) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 65424767508503) (lf 9150666049822886068324) (lf 65424767508503) (lf 65424767508503)) (node (lf 122610379350219) (lf 7453340364479616499720) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326217) (lf 792723699739787300) (lf 3326217) (lf 3326217))) (node (node (lf 14429905047) (lf 7896161321232462676012) (lf 14429905047) (lf 14429905047)) (node (lf 1432213954964701238) (lf 1130507970007253012) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1876069) (lf 8191264172823892541452) (lf 1876069) (lf 1876069)) (node (lf 3178809) (lf 1044931877553242160) (lf 3178809) (lf 3178809))) (node (node (lf 15100813469) (lf 1053942375476887606) (lf 15100813469) (lf 15100813469)) (node (lf 1646665) (lf 1130496976098770982) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234301610) (lf 8559982887014198624278) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3441003)) (node (node (lf 103915728511141) (lf 1035951066443415616) (lf 103915728511141) (lf 103915728511141)) (node (lf 62128917192781) (lf 1130534361910591562) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007269) (lf 8781388854094412939290) (lf 2007269) (lf 2007269)) (lf 8265042150715703230492))) (node (node (node (lf 112710479093893) (lf 131955757547606) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653869361651925142) (lf 1130491476527284232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832804045) (lf 5534689831825006821388) (lf 14832804045) (lf 14832804045)) (node (lf 3211543) (lf 7453340380972290916390) (lf 3211543) (lf 3211543))) (node (node (lf 101165808402568) (lf 8043600170231632674868) (lf 101165808402568) (lf 101165808402568)) (node (lf 5570650179) (lf 1130504671606538262) (lf 5570650179) (lf 5570650179)) (node (lf 57731273482279) (lf 675621313871790100) (lf 57731273482279) (lf 57731273482279)) (node (lf 3195205) (lf 8781695115361749106744) (lf 3195205) (lf 3195205))) (node (node (lf 1351717) (lf 1116992771602710582) (lf 1351717) (lf 1351717)) (node (lf 127556839309448) (lf 1130514568553513002) (lf 127556839309448) (lf 127556839309448)) (node (lf 69826572574827) (lf 747680007421476886) (lf 69826572574827) (lf 69826572574827)) (lf 3219847)) (node (node (lf 1958065) (lf 7822338331533634011208) (lf 1958065) (lf 1958065)) (node (lf 14295916739) (lf 6493884492663606050824) (lf 14295916739) (lf 14295916739)) (node (lf 66527500640313) (lf 792718202181648410) (lf 66527500640313) (lf 66527500640313)) (lf 123156845821996))))) (node (node (node (node (node (lf 286725) (lf 136350985551916) (lf 286725) (lf 286725)) (node (lf 1958055) (lf 9150611991234194735176) (lf 1958055) (lf 1958055)) (node (lf 14698569875) (lf 5534689829625983565832) (lf 14698569875) (lf 14698569875)) (node (lf 136905574121656) (lf 828746999737548826) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 112161729912964) (lf 131956025983066) (lf 112161729912964) (lf 112161729912964)) (node (lf 35737953558581) (lf 1103478674856214536) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332690034767) (lf 6272559594774731063308) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162395) (lf 909818390100131878) (lf 3162395) (lf 3162395))) (node (node (lf 50031738724379) (lf 9150422829054728552500) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235326147) (lf 134700241387542) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777123) (lf 6272586620770541846548) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244363) (lf 909831584239665214) (lf 3244363) (lf 3244363))) (node (node (lf 99517413499043) (lf 1008908577555349562) (lf 99517413499043) (lf 99517413499043)) (node (lf 58829979607107) (lf 1130531061228175402) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324327) (lf 765694405930991638) (lf 69826438324327) (lf 69826438324327)) (lf 16107044875))) (node (node (node (lf 106663500726404) (lf 128655075131446) (lf 106663500726404) (lf 106663500726404)) (node (lf 12550840499) (lf 9150611997831264501844) (lf 12550840499) (lf 12550840499)) (node (lf 52232775720983) (lf 6051225685288554807304) (lf 52232775720983) (lf 52232775720983)) (node (lf 69826438225983) (lf 7453223284083444187168) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161207443) (lf 131957099724906) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559987) (lf 1130534357481406472) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332690018385) (lf 8781325796003048243212) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162407) (lf 8781559999676346351658) (lf 3162407) (lf 3162407))) (node (node (lf 18143888236557) (lf 9150566944242804670516) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111478853827) (lf 137999044706330) (lf 117111478853827) (lf 117111478853827)) (node (lf 66528037642343) (lf 792714903646765076) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473749) (lf 1071964470836396100) (lf 3473749) (lf 3473749))) (node (node (lf 1324114369164140550) (lf 8634085135074296856634) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 42336231399437) (lf 1103489673193881656) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454063665) (lf 7453340372176197894166) (lf 62129454063665) (lf 62129454063665)) (lf 128653330300956))) (node (node (node (lf 10000375941) (lf 15301640256) (lf 10000375941) (lf 10000375941)) (node (lf 103915996995749) (lf 1117012562812010586) (lf 103915996995749) (lf 103915996995749)) (node (lf 66526963769417) (lf 7231871349203642138632) (lf 66526963769417) (lf 66526963769417)) (node (lf 3252619) (lf 1044923081460154400) (lf 3252619) (lf 3252619))) (node (node (lf 14295670933) (lf 1116987273641459756) (lf 14295670933) (lf 14295670933)) (node (lf 12685058205) (lf 134699570364428) (lf 12685058205) (lf 12685058205)) (node (lf 6913024067) (lf 792710506137124876) (lf 6913024067) (lf 6913024067)) (node (lf 3309873) (lf 882802289357127728) (lf 3309873) (lf 3309873))) (node (node (lf 8117288054694580748428) (lf 8412553067204515938358) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8412670170696942895236) (lf 1103509462792863776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1080992019110461640) (lf 1071938082557263892) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375461) (lf 1071984262045827160) (lf 3375461) (lf 3375461))) (node (node (lf 129205167022243) (lf 1008922871206674496) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449747535) (lf 1130534361105285182) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 1071939182068891670) (lf 2023651) (lf 2023651)) (lf 8043618171436002656284))) (node (node (node (lf 106507) (lf 13691240524) (lf 106507) (lf 106507)) (node (lf 93696104730989123407855638) (lf 1117019159881777254) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 882780299661443080) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293453) (lf 8781478931584518651940) (lf 3293453) (lf 3293453))) (node (node (lf 12416376981) (lf 9150593961442522431532) (lf 12416376981) (lf 12416376981)) (node (lf 4362592313) (lf 1130525562193559572) (lf 4362592313) (lf 4362592313)) (node (lf 1603336999258325028) (lf 8781695091172493295628) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3440955) (lf 7453340390867895566392) (lf 3440955) (lf 3440955))) (node (node (lf 2886000675) (lf 918834387998048310) (lf 2886000675) (lf 2886000675)) (node (lf 48933166948361) (lf 1130514568285077542) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726093) (lf 720658409657204758) (lf 15906726093) (lf 15906726093)) (lf 3342703)) (node (node (lf 103915460010125) (lf 1117018059967332416) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396716473473078771784) (lf 134705073340504) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8523800631) (lf 747682205907861530) (lf 8523800631) (lf 8523800631)) (lf 1008892086894460956)))) (node (node (node (node (lf 155659) (lf 109963242962996) (lf 155659) (lf 155659)) (node (lf 62126769446957) (lf 981896877409255500) (lf 62126769446957) (lf 62126769446957)) (node (lf 48933972254741) (lf 666607517010395144) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056429) (lf 855768596964950042) (lf 2056429) (lf 2056429))) (node (node (lf 1204243) (lf 126458870415456) (lf 1204243) (lf 1204243)) (node (lf 1405158271937331252) (lf 1130507969201946632) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 69825364451407) (lf 7231790286609372577804) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293467) (lf 1071947978161913894) (lf 3293467) (lf 3293467))) (node (node (lf 85232590957988797898440714) (lf 981883680853590068) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 14161633475) (lf 1103509462121775126) (lf 14161633475) (lf 14161633475)) (node (lf 16577798375) (lf 7453178241490100633620) (lf 16577798375) (lf 16577798375)) (node (lf 3490125) (lf 104459510874174) (lf 3490125) (lf 3490125))) (node (node (lf 125905692565637) (lf 1080966172667019322) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385788735498) (lf 1130507971886301232) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503521126143666995278) (lf 7010555464011580047382) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 128649974513671))) (node (node (node (lf 2483101701) (lf 12482773050) (lf 2483101701) (lf 2483101701)) (node (lf 12282388643) (lf 9150666041026793046100) (lf 12282388643) (lf 12282388643)) (node (lf 14967038103) (lf 7010456377123196321800) (lf 14967038103) (lf 14967038103)) (node (lf 1040449) (lf 7453277327278972731424) (lf 1040449) (lf 1040449))) (node (node (lf 1220629) (lf 16107159664) (lf 1220629) (lf 1220629)) (node (lf 105015911276715) (lf 1130488178260787212) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288977) (lf 7453178237092054122508) (lf 6510288977) (lf 6510288977)) (node (lf 3309863) (lf 8781695107665167712298) (lf 3309863) (lf 3309863))) (node (node (lf 1279038238836817932) (lf 1008905281033994292) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377182403) (lf 1103472079396962336) (lf 125908377182403) (lf 125908377182403)) (node (lf 66528037642313) (lf 7453340371076686266388) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227993) (lf 1044946171204337738) (lf 3227993) (lf 3227993))) (node (node (lf 1400875) (lf 8855473085556978401338) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 138001057972280) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507124990128) (lf 8781505945485701529622) (lf 132507124990128) (lf 132507124990128)) (lf 9150359765465805717532))) (node (node (node (lf 13221666949) (lf 16643981376) (lf 13221666949) (lf 13221666949)) (node (lf 9002857885867424759956) (lf 1035951068054077536) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691900407449987498056) (lf 7231889363602151653384) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3350935) (lf 6789149506826970382372) (lf 3350935) (lf 3350935))) (node (node (lf 1252030384766599174) (lf 7822338316140471222316) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 35738356244535) (lf 1130485979774369812) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789603) (lf 7453313345080875483148) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 909823887658270768) (lf 3473717) (lf 3473717))) (node (node (lf 8117414157133615890572) (lf 837769594705231926) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15503909065) (lf 1103483074781839396) (lf 15503909065) (lf 15503909065)) (node (lf 61030076604459) (lf 6272586621870053474326) (lf 61030076604459) (lf 61030076604459)) (lf 3506533)) (node (node (lf 26941055131661) (lf 1008923970718318656) (lf 26941055131661) (lf 26941055131661)) (node (lf 12322920488879407095882) (lf 134703328460868) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 2056403) (lf 8781695096670051434518) (lf 2056403) (lf 2056403)) (lf 954848888547180572))) (node (node (node (lf 1155085) (lf 125358553464916) (lf 1155085) (lf 1155085)) (node (lf 105015777091735) (lf 1130480481410842632) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305051) (lf 909801897425715208) (lf 15101305051) (lf 15101305051)) (node (lf 3260687) (lf 909817290051633188) (lf 3260687) (lf 3260687))) (node (node (lf 10805747849) (lf 8634112148975479734316) (lf 10805747849) (lf 10805747849)) (node (lf 35737953509409) (lf 1130488178931875862) (lf 35737953509409) (lf 35737953509409)) (node (lf 128108474179749) (lf 6124994653782087483412) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211583) (lf 882806687403638840) (lf 3211583) (lf 3211583))) (node (node (lf 11476967587) (lf 9150566945342316298294) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874249) (lf 1130534359494672422) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175177901) (lf 6789140491931134230550) (lf 16175177901) (lf 16175177901)) (lf 3424627)) (node (node (lf 8707655931444491223180) (lf 1117019159478976576) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107603027) (lf 138004682096728) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 7231889373497756303386) (lf 16712130791) (lf 16712130791)) (lf 1116978477951549468)))) (node (node (node (node (lf 548899) (lf 136351522422836) (lf 548899) (lf 548899)) (node (lf 167133284139057) (lf 1053954471447314508) (lf 167133284139057) (lf 167133284139057)) (node (lf 1531272257522401300) (lf 6051207670890045292552) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007261) (lf 909811793030365210) (lf 2007261) (lf 2007261))) (node (node (lf 3422773267) (lf 126459138850916) (lf 3422773267) (lf 3422773267)) (node (lf 16711622839) (lf 1130514566271811592) (lf 16711622839) (lf 16711622839)) (node (lf 12913288357382577635406) (lf 8191020978444014092300) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3522845) (lf 8781442906086034505770) (lf 3522845) (lf 3522845))) (node (node (lf 120409073868947) (lf 1116991671687970868) (lf 120409073868947) (lf 120409073868947)) (node (lf 46734412128323) (lf 1130493676758532122) (lf 46734412128323) (lf 46734412128323)) (node (lf 16577847527) (lf 7453205263087864905748) (lf 16577847527) (lf 16577847527)) (node (lf 3211601) (lf 8781695118660283990078) (lf 3211601) (lf 3211601))) (node (node (lf 1026915284114751620) (lf 9150539925943575281722) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119860459299010) (lf 134701986218032) (lf 119860459299010) (lf 119860459299010)) (node (lf 16175194343) (lf 792716003695263766) (lf 16175194343) (lf 16175194343)) (lf 98966515908636))) (node (node (node (lf 4630618117) (lf 136351925076026) (lf 4630618117) (lf 4630618117)) (node (lf 6863008549520194945170) (lf 1008923972731666518) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48934106603593) (lf 693629115311538184) (lf 48934106603593) (lf 48934106603593)) (node (lf 925793) (lf 7453313356075991760928) (lf 925793) (lf 925793))) (node (node (lf 10182981046450943836164) (lf 837764092986343468) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227824150620029082) (lf 1130493675819008012) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709958095008) (lf 738667310071709708) (lf 123709958095008) (lf 123709958095008)) (node (lf 3244331) (lf 8191183127821809025072) (lf 3244331) (lf 3244331))) (node (node (lf 86322065875085) (lf 9150666023434607001652) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377215173) (lf 1103489671583268896) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608659657) (lf 882786896194338836) (lf 128108608659657) (lf 128108608659657)) (node (lf 3440987) (lf 1071967769371279434) (lf 3440987) (lf 3440987))) (node (node (lf 10994736881380184383498) (lf 1116994970625966138) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1062970472097464516) (lf 1130534360702631992) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 811059) (lf 909809593470238742) (lf 811059) (lf 811059)) (lf 8264952078723155656732))) (node (node (node (lf 319495) (lf 123158724870216) (lf 319495) (lf 319495)) (node (lf 34638441930791) (lf 1080987064327864416) (lf 34638441930791) (lf 34638441930791)) (node (lf 1558297154224275482) (lf 7453277314084833198088) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227913) (lf 7453250307880231714852) (lf 3227913) (lf 3227913))) (node (node (lf 10256777044238822162438) (lf 8633995055385167888428) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1432179870104240182) (lf 1130494775867523092) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 15772442819) (lf 7453367388276404027404) (lf 15772442819) (lf 15772442819)) (node (lf 3408183) (lf 96762929479728) (lf 3408183) (lf 3408183))) (node (node (lf 158336117121052) (lf 1008906378532094006) (lf 158336117121052) (lf 158336117121052)) (node (lf 126458200129730) (lf 134701180911652) (lf 126458200129730) (lf 126458200129730)) (node (lf 131407411962059) (lf 7453178242589612261398) (lf 131407411962059) (lf 131407411962059)) (lf 3539303)) (node (node (lf 97318390292645) (lf 1117012562409111616) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192783) (lf 138002265997386) (lf 62128917192783) (lf 62128917192783)) (node (lf 1728691) (lf 7453223280784909303834) (lf 1728691) (lf 1728691)) (lf 1080949679992602652))) (node (node (node (lf 9887797121270128132100) (lf 14228111444) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015642742935) (lf 1130485978969063432) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305045) (lf 1044909887320621064) (lf 15101305045) (lf 15101305045)) (node (lf 3195157) (lf 7453250308979743342630) (lf 3195157) (lf 3195157))) (node (node (lf 87970997764232) (lf 1116987274044571692) (lf 87970997764232) (lf 87970997764232)) (node (lf 1597507) (lf 1130494776001740822) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 7231799298206673846292) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3350935) (lf 8781560007372927746104) (lf 3350935) (lf 3350935))) (node (node (lf 15235080355) (lf 8855491097756464660534) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 1103489672254357546) (lf 13490495625) (lf 13490495625)) (node (lf 8855504637150434525356) (lf 6494001593950499291158) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3252619)) (node (node (lf 1450155) (lf 1117024657037197376) (lf 1450155) (lf 1450155)) (node (lf 6107586627) (lf 5682227753418909384712) (lf 6107586627) (lf 6107586627)) (node (lf 16577650871) (lf 7010555466210603302938) (lf 16577650871) (lf 16577650871)) (lf 11543248940)))) (node (node (node (node (lf 1597573) (lf 109963377180726) (lf 1597573) (lf 1597573)) (node (lf 3691421747) (lf 981901275455766612) (lf 3691421747) (lf 3691421747)) (node (lf 1098995421161226388) (lf 7231799291609604079624) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1810621) (lf 1044919782925271066) (lf 1810621) (lf 1810621))) (node (node (lf 12013707411) (lf 128658296356966) (lf 12013707411) (lf 12013707411)) (node (lf 34638576050203) (lf 137997836812296) (lf 34638576050203) (lf 34638576050203)) (node (lf 15034212570) (lf 6272568601973985820684) (lf 15034212570) (lf 15034212570)) (node (lf 3277089) (lf 882798990822244394) (lf 3277089) (lf 3277089))) (node (node (lf 981886983818403986) (lf 9150485879449511854132) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 55531042054213) (lf 1130504671874973722) (lf 55531042054213) (lf 55531042054213)) (node (lf 1908841) (lf 747678907372978196) (lf 1908841) (lf 1908841)) (node (lf 3342673) (lf 999906875724660804) (lf 3342673) (lf 3342673))) (node (node (lf 1368103) (lf 8486484160886587736122) (lf 1368103) (lf 1368103)) (node (lf 128657491845314) (lf 1130525564072607792) (lf 128657491845314) (lf 128657491845314)) (node (lf 62129856913489) (lf 7010591492808599076886) (lf 62129856913489) (lf 62129856913489)) (lf 109961632350236))) (node (node (node (lf 9463472261) (lf 14227767360) (lf 9463472261) (lf 9463472261)) (node (lf 1387139475112869924) (lf 8855473103149164445786) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 66526426882121) (lf 6272631650169745866760) (lf 66526426882121) (lf 66526426882121)) (node (lf 3187075) (lf 855771896036704288) (lf 3187075) (lf 3187075))) (node (node (lf 10537312389) (lf 918828887084367916) (lf 10537312389) (lf 10537312389)) (node (lf 12685107381) (lf 1103489670241091596) (lf 12685107381) (lf 12685107381)) (node (lf 1859683) (lf 747674509863337996) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 855780692129726512) (lf 3178801) (lf 3178801))) (node (node (lf 121506840682637) (lf 7527109351664846848054) (lf 121506840682637) (lf 121506840682637)) (node (lf 117111747289221) (lf 134700912541728) (lf 117111747289221) (lf 117111747289221)) (node (lf 136905372803301) (lf 8781559987581718446100) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162463) (lf 1044957166320730192) (lf 3162463) (lf 3162463))) (node (node (lf 15772000427) (lf 1053954470104891456) (lf 15772000427) (lf 15772000427)) (node (lf 8707854107422429315212) (lf 138001460691006) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056437) (lf 8781559988681230073878) (lf 2056437) (lf 2056437)) (lf 9150404801462079504412))) (node (node (node (lf 1188989884648439812) (lf 13422805064) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 30239992635415) (lf 1117018060370149476) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610379350171) (lf 855758701360300040) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178765) (lf 792723700276658212) (lf 3178765) (lf 3178765))) (node (node (lf 118209782145171) (lf 8855392013067104190508) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819325111) (lf 1103489670777962516) (lf 12819325111) (lf 12819325111)) (node (lf 57731139018789) (lf 8560199054298754662412) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227961) (lf 1071953475720118320) (lf 3227961) (lf 3227961))) (node (node (lf 15033704604) (lf 1080963973643763766) (lf 15033704604) (lf 15033704604)) (node (lf 48933703852101) (lf 1130500274633703462) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224435015574619766954) (lf 8781343815899115896854) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3457387)) (node (node (lf 97318390243469) (lf 1053965465221333056) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192777) (lf 16442392656) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007253) (lf 6272640667264605274138) (lf 2007253) (lf 2007253)) (lf 9150485866255372320796))) (node (node (node (lf 112711552835717) (lf 136353804124246) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076626847213796245654) (lf 1103472077786349576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832803997) (lf 5682263784414951669772) (lf 14832803997) (lf 14832803997)) (node (lf 3227927) (lf 7453367402570055188518) (lf 3227927) (lf 3227927))) (node (node (lf 101165808386184) (lf 8264961099116549947444) (lf 101165808386184) (lf 101165808386184)) (node (lf 11880144581317376901187) (lf 1130507970141470742) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 61029942616103) (lf 8559964871516177481748) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227973) (lf 7453367415764194721854) (lf 3227973) (lf 3227973))) (node (node (lf 55528894341157) (lf 900822184887844922) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 138000118448170) (lf 1663051) (lf 1663051)) (node (lf 62129856929871) (lf 8781397859094644441110) (lf 62129856929871) (lf 62129856929871)) (lf 3416479)) (node (node (lf 1400999) (lf 9150503904843137646664) (lf 1400999) (lf 1400999)) (node (lf 14295916691) (lf 7231754255613330292744) (lf 14295916691) (lf 14295916691)) (node (lf 136905775456441) (lf 792718202718519322) (lf 136905775456441) (lf 136905775456441)) (lf 125355869110316))))) (node (node (node (node (node (lf 548869) (lf 11543756844) (lf 548869) (lf 548869)) (node (lf 1958079) (lf 1117002667207360584) (lf 1958079) (lf 1958079)) (node (lf 1744981) (lf 5682263782215928414216) (lf 1744981) (lf 1744981)) (node (lf 2056427) (lf 8781478926086960513050) (lf 2056427) (lf 2056427))) (node (node (lf 112161730035853) (lf 136354072559706) (lf 112161730035853) (lf 112161730035853)) (node (lf 66524279136309) (lf 1130500272620437512) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825498701915) (lf 6493920523659648335884) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195163) (lf 8191264187117543702566) (lf 3195163) (lf 3195163))) (node (node (lf 10404224881745549475850) (lf 837768495193604148) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1663171) (lf 137998776270870) (lf 1663171) (lf 1663171)) (node (lf 15638257891) (lf 6493947549655459119124) (lf 15638257891) (lf 15638257891)) (node (lf 3260747) (lf 8191264200311683235902) (lf 3260747) (lf 3260747))) (node (node (lf 125905692565667) (lf 1026922976333267002) (lf 125905692565667) (lf 125905692565667)) (node (lf 99739700883462732043010058) (lf 1130534359763107882) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076833871) (lf 8560054944608236683286) (lf 61030076833871) (lf 61030076833871)) (lf 1032203))) (node (node (node (lf 1089541) (lf 131953610063926) (lf 1089541) (lf 1089541)) (node (lf 12148170915) (lf 1035944470984310868) (lf 12148170915) (lf 12148170915)) (node (lf 12618104422856315822162) (lf 6125012661583527231496) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1040505) (lf 7453232291282698944544) (lf 1040505) (lf 1040505))) (node (node (lf 12013756563) (lf 136355146301546) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648939) (lf 1103463281961631756) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332690018337) (lf 6125012663782550487052) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211559) (lf 1044928579018293290) (lf 3211559) (lf 3211559))) (node (node (lf 15944730714125) (lf 8412724202890844700724) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907571876035) (lf 1130525562596212762) (lf 125907571876035) (lf 125907571876035)) (node (lf 66528037642341) (lf 792714904183635988) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490133) (lf 8781695121958818873412) (lf 3490133) (lf 3490133))) (node (node (lf 10847144912192639614982) (lf 9150593969139103825978) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535388872717) (lf 1103492971728814136) (lf 44535388872717) (lf 44535388872717)) (node (lf 7583965233) (lf 855766397941694486) (lf 7583965233) (lf 7583965233)) (lf 136349911810076))) (node (node (node (lf 11074117765) (lf 15435874368) (lf 11074117765) (lf 11074117765)) (node (lf 99517816152213) (lf 8634103170363527299168) (lf 99517816152213) (lf 99517816152213)) (node (lf 12691792317210438565960) (lf 7453232278088559411208) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3285391) (lf 1044923081460219936) (lf 3285391) (lf 3285391))) (node (node (lf 99516339626117) (lf 94566456229932) (lf 99516339626117) (lf 99516339626117)) (node (lf 12684992669) (lf 1130525561656688652) (lf 12684992669) (lf 12684992669)) (node (lf 15504023779) (lf 8560081960708442816524) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 882802289893998640) (lf 3375413) (lf 3375413))) (node (node (lf 8117414157133615939732) (lf 8633913996089433210934) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8412670172896167501956) (lf 1130534359092019232) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1117020816129425608) (lf 1044916484390453268) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391845) (lf 8781695136252470034526) (lf 3391845) (lf 3391845))) (node (node (lf 1053944578930204834) (lf 1080980466318344256) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6375989323) (lf 1103492972534120516) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 999881586957287446) (lf 2023635) (lf 2023635)) (lf 9150422815860589019164))) (node (node (node (lf 221195) (lf 117661971955796) (lf 221195) (lf 221195)) (node (lf 93696104703966975552176150) (lf 9150666053121420951658) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9224371956933029675162) (lf 8560172030501967134728) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162383) (lf 7453340379872779288612) (lf 3162383) (lf 3162383))) (node (node (lf 10805764233) (lf 1008900882987483180) (lf 10805764233) (lf 10805764233)) (node (lf 35738356162593) (lf 1103509461987557396) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603338648727093284) (lf 5682272796012252938260) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3506491) (lf 855785090176237624) (lf 3506491) (lf 3506491))) (node (node (lf 3422904355) (lf 954863185017077814) (lf 3422904355) (lf 3422904355)) (node (lf 57729259970569) (lf 137999850012710) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726061) (lf 8560009908611962896406) (lf 15906726061) (lf 15906726061)) (lf 3482023)) (node (node (lf 130303739076749) (lf 125352782102592) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716473473078755400) (lf 138003608223832) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7986798679) (lf 747682206444732442) (lf 7986798679) (lf 7986798679)) (lf 8855491083462813499420)))) (node (node (node (node (lf 286731) (lf 123157382692916) (lf 286731) (lf 286731)) (node (lf 167130062790700) (lf 9150593979034708475980) (lf 167130062790700) (lf 167130062790700)) (node (lf 1531272257522516036) (lf 666607517547266056) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056413) (lf 855768597501820954) (lf 2056413) (lf 2056413))) (node (node (lf 1543675923) (lf 128657893703776) (lf 1543675923) (lf 1543675923)) (node (lf 1405189058732695606) (lf 1103489669972656136) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 69825364418639) (lf 7453151215494289850380) (lf 69825364418639) (lf 69825364418639)) (node (lf 3375389) (lf 7453277332776530870314) (lf 3375389) (lf 3375389))) (node (node (lf 10404369013426299748362) (lf 1008905279020466228) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 15235375299) (lf 1130534358420930582) (lf 15235375299) (lf 15235375299)) (node (lf 15638257831) (lf 693635711844433940) (lf 15638257831) (lf 15638257831)) (node (lf 3539277) (lf 1044939574134571070) (lf 3539277) (lf 3539277))) (node (node (lf 125906229436549) (lf 1116994970222854202) (lf 125906229436549) (lf 125906229436549)) (node (lf 120410282221763) (lf 1103489672657010736) (lf 120410282221763) (lf 120410282221763)) (node (lf 13503584177088541540430) (lf 7231916392896497319958) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 918844280247222279))) (node (node (node (lf 4630585349) (lf 119859250413626) (lf 4630585349) (lf 4630585349)) (node (lf 12282388627) (lf 1117009264277127252) (lf 12282388627) (lf 12282388627)) (node (lf 16577650839) (lf 7231817306008113594376) (lf 16577650839) (lf 16577650839)) (node (lf 991345) (lf 792721501253402656) (lf 991345) (lf 991345))) (node (node (lf 29139004465157) (lf 16644030584) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015911276699) (lf 1103469879031496716) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287299617) (lf 8781343810401557757964) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326247) (lf 7453313364872084783152) (lf 3326247) (lf 3326247))) (node (node (lf 1279039888305586188) (lf 1026919679543509044) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 117111747322053) (lf 1130494776672829472) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282196226605860044872) (lf 855765298430066708) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3277145) (lf 1071967769371213898) (lf 3277145) (lf 3277145))) (node (node (lf 58827831877675) (lf 8855491099955487916090) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871693) (lf 134702523154488) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507124957360) (lf 7453367393773962166294) (lf 132507124957360) (lf 132507124957360)) (lf 774704906270769180))) (node (node (node (lf 13221798021) (lf 1032256) (lf 13221798021) (lf 13221798021)) (node (lf 9002857884217955877012) (lf 8855491120846208843872) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1794139) (lf 7453250292487068925960) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 7010510435711887654948) (lf 3547567) (lf 3547567))) (node (node (lf 1252047976952643590) (lf 7896125292435443646508) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 69823350956091) (lf 1130488178797658132) (lf 69823350956091) (lf 69823350956091)) (node (lf 15772475619) (lf 828739302619283468) (lf 15772475619) (lf 15772475619)) (node (lf 3506485) (lf 8191264192615101841456) (lf 3506485) (lf 3506485))) (node (node (lf 1318945) (lf 918834384642506806) (lf 1318945) (lf 1318945)) (node (lf 15503909059) (lf 1130507971080994852) (lf 15503909059) (lf 15503909059)) (node (lf 58830516477995) (lf 6493947550754970746902) (lf 58830516477995) (lf 58830516477995)) (lf 3539301)) (node (node (lf 24741897609229) (lf 1117010363385823296) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412365) (lf 1103509465208782916) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056371) (lf 7453205266386399789082) (lf 2056371) (lf 2056371)) (lf 981870486714056732))) (node (node (node (lf 42334217805837) (lf 126458065109076) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107859607) (lf 1103463281693196296) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853205) (lf 8191264170624869285896) (lf 14832853205) (lf 14832853205)) (node (lf 3293455) (lf 909817290588504100) (lf 3293455) (lf 3293455))) (node (node (lf 12416458901) (lf 8855473077860397006892) (lf 12416458901) (lf 12416458901)) (node (lf 4362543153) (lf 1130491477466808342) (lf 4362543153) (lf 4362543153)) (node (lf 130307497435301) (lf 6272568606372032331796) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244351) (lf 909828285167910968) (lf 3244351) (lf 3244351))) (node (node (lf 12013838499) (lf 981884782781349942) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745161) (lf 1130500274902138922) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676941) (lf 7010501420816051503126) (lf 15906676941) (lf 15906676941)) (lf 3473779)) (node (node (lf 8707709976289488486540) (lf 1080992560946430016) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5704933443) (lf 1130534363252768862) (lf 5704933443) (lf 5704933443)) (node (lf 16712130775) (lf 7453250302382673575962) (lf 16712130775) (lf 16712130775)) (lf 98967589650476)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12080627764) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16174686381) (lf 1117004866230616140) (lf 16174686381) (lf 16174686381)) (node (lf 121510330671253) (lf 6124994647185017716744) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007229) (lf 8191264180520473935898) (lf 2007229) (lf 2007229))) (node (node (lf 5570256915) (lf 131956697071716) (lf 5570256915) (lf 5570256915)) (node (lf 16711622837) (lf 134699301863432) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195735) (lf 8559955859918876213260) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178785) (lf 7453313361573549899818) (lf 3178785) (lf 3178785))) (node (node (lf 102265051635858) (lf 98964502741044) (lf 102265051635858) (lf 102265051635858)) (node (lf 55531042021443) (lf 1130494776270176282) (lf 55531042021443) (lf 55531042021443)) (node (lf 16040911015) (lf 7453223277486374420500) (lf 16040911015) (lf 16040911015)) (node (lf 3244369) (lf 909834882237677636) (lf 3244369) (lf 3244369))) (node (node (lf 1026919682161262724) (lf 954865384040333370) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128656552321218) (lf 138000521101360) (lf 128656552321218) (lf 128656552321218)) (node (lf 16040943847) (lf 8191147084731138834454) (lf 16040943847) (lf 16040943847)) (lf 100066027552796))) (node (node (node (lf 2483200005) (lf 12483280954) (lf 2483200005) (lf 2483200005)) (node (lf 1482805) (lf 8634085152666482901082) (lf 1482805) (lf 1482805)) (node (lf 66526426882133) (lf 8781343808202534502408) (lf 66526426882133) (lf 66526426882133)) (node (lf 925761) (lf 828750298272432160) (lf 925761) (lf 925761))) (node (node (lf 10182981059645083369476) (lf 7527109346167288709164) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9224227824150619963546) (lf 1130494775330652172) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709958095008) (lf 738667310608580620) (lf 123709958095008) (lf 123709958095008)) (node (lf 3260715) (lf 8560118009296671146032) (lf 3260715) (lf 3260715))) (node (node (lf 121506572230805) (lf 1080962875072053300) (lf 121506572230805) (lf 121506572230805)) (node (lf 117111478853765) (lf 1130514567882424352) (lf 117111478853765) (lf 117111478853765)) (node (lf 136905372803303) (lf 882786896731209748) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473755) (lf 8781695125257353756746) (lf 3473755) (lf 3473755))) (node (node (lf 90068884532266470469812234) (lf 1008916274136809536) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 990904631520952460) (lf 1103492972131467326) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 679987) (lf 909809594007109654) (lf 679987) (lf 679987)) (lf 9150395794262824747036))) (node (node (node (lf 1122313) (lf 125357748158536) (lf 1122313) (lf 1122313)) (node (lf 34638441930775) (lf 1117015861346893920) (lf 34638441930775) (lf 34638441930775)) (node (lf 1558297154224209946) (lf 7453313342881852227592) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260681) (lf 765702101975515172) (lf 3260681) (lf 3260681))) (node (node (lf 12282159251) (lf 9150503889449974857772) (lf 12282159251) (lf 12282159251)) (node (lf 1432213955031851066) (lf 1130496974890811412) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 15772442787) (lf 909804095912099852) (lf 15772442787) (lf 15772442787)) (node (lf 3424567) (lf 1044931877553176624) (lf 3424567) (lf 3424567))) (node (node (lf 1297089473536073756) (lf 1026920777310011446) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 15436792008) (lf 134701180977188) (lf 15436792008) (lf 15436792008)) (node (lf 9224444023324234498250) (lf 693636811356061718) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3342697)) (node (node (lf 103915728511147) (lf 119855223881792) (lf 103915728511147) (lf 103915728511147)) (node (lf 53331750395977) (lf 1130525565817438282) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224480056518695862450) (lf 738675006653104154) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1116978477548437532))) (node (node (node (lf 9887797121271134789642) (lf 123159664394326) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 7010591510958326464662) (lf 1130488177992351752) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305037) (lf 1071931485487497224) (lf 15101305037) (lf 15101305037)) (node (lf 3227925) (lf 7453277330577507614758) (lf 3227925) (lf 3227925))) (node (node (lf 101165808402580) (lf 6863008549512073887796) (lf 101165808402580) (lf 101165808402580)) (node (lf 5033730115) (lf 1130496975025029142) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041038983332) (lf 7453160227091591118868) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3547567) (lf 1044936275599687736) (lf 3547567) (lf 3547567))) (node (node (lf 12013887651) (lf 1053942376819408950) (lf 12013887651) (lf 12013887651)) (node (lf 15638012041) (lf 1130511270018580522) (lf 15638012041) (lf 15638012041)) (node (lf 1957999) (lf 7453232285785140805654) (lf 1957999) (lf 1957999)) (lf 3449251)) (node (node (lf 1450151) (lf 131949851967552) (lf 1450151) (lf 1450151)) (node (lf 14430150867) (lf 6051162634893771505672) (lf 14430150867) (lf 14430150867)) (node (lf 2039929) (lf 7231916395095520575514) (lf 2039929) (lf 2039929)) (lf 109962706092076)))) (node (node (node (node (lf 1335443) (lf 112162400469046) (lf 1335443) (lf 1335443)) (node (lf 3959857203) (lf 8855446078252865290324) (lf 3959857203) (lf 3959857203)) (node (lf 1098999269653250196) (lf 7453160220494521352200) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1126034063100707004) (lf 1071941381092147226) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 14161191059) (lf 131956831289446) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 1103503963624030216) (lf 32439015923739) (lf 32439015923739)) (node (lf 15034212566) (lf 7231799293808627335180) (lf 15034212566) (lf 15034212566)) (node (lf 3293473) (lf 882798991359115306) (lf 3293473) (lf 3293473))) (node (node (lf 119859250946194) (lf 8265096207105371308084) (lf 119859250946194) (lf 119859250946194)) (node (lf 55531042086981) (lf 1130507970409906202) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 7453250299084138692628) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375445) (lf 1044942872669454404) (lf 3375445) (lf 3375445))) (node (node (lf 56628540137507) (lf 8634058113476532584506) (lf 56628540137507) (lf 56628540137507)) (node (lf 1679437) (lf 1130534360165761072) (lf 1679437) (lf 1679437)) (node (lf 62129856913457) (lf 7453313350578433622038) (lf 62129856913457) (lf 62129856913457)) (lf 123155772080156))) (node (node (node (lf 10000343173) (lf 14362001472) (lf 10000343173) (lf 10000343173)) (node (lf 1387139475112869908) (lf 8855491117547673960538) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 53332287332425) (lf 6493992579054663139336) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 909815091028377632) (lf 3195139) (lf 3195139))) (node (node (lf 12147990677) (lf 1008900880973955116) (lf 12147990677) (lf 12147990677)) (node (lf 12685107373) (lf 1130514566540247052) (lf 12685107373) (lf 12685107373)) (node (lf 6913040483) (lf 7453250294686092181516) (lf 6913040483) (lf 6913040483)) (node (lf 3211569) (lf 8560145030894435418160) (lf 3211569) (lf 3211569))) (node (node (lf 103914386137229) (lf 7822257256844736544822) (lf 103914386137229) (lf 103914386137229)) (node (lf 125907840311429) (lf 137999447425056) (lf 125907840311429) (lf 125907840311429)) (node (lf 132506789388489) (lf 81369766690836) (lf 132506789388489) (lf 132506789388489)) (node (lf 3277151) (lf 1071984262045827152) (lf 3277151) (lf 3277151))) (node (node (lf 102815948431523) (lf 1117004865827602496) (lf 102815948431523) (lf 102815948431523)) (node (lf 1062970472097415308) (lf 1103503967247908926) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007251) (lf 82469278318614) (lf 2007251) (lf 2007251)) (lf 819740902544556060))) (node (node (node (lf 145140366778374) (lf 116561923440716) (lf 145140366778374) (lf 145140366778374)) (node (lf 34638307581975) (lf 9150639029324633423974) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066955) (lf 855758701897170952) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 7010591500505180471332) (lf 3195149) (lf 3195149))) (node (node (lf 117659959222418) (lf 9150539918246993887276) (lf 117659959222418) (lf 117659959222418)) (node (lf 12819316918) (lf 1130514567077117972) (lf 12819316918) (lf 12819316918)) (node (lf 1603338648727339076) (lf 8781559983183671934988) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3277113) (lf 8560289146082511536176) (lf 3277113) (lf 3277113))) (node (node (lf 1335331) (lf 1116992771199598646) (lf 1335331) (lf 1335331)) (node (lf 57729796874309) (lf 1130504672680280102) (lf 57729796874309) (lf 57729796874309)) (node (lf 9224444022773874507946) (lf 6789122477532624715798) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3260783)) (node (node (lf 130304007577765) (lf 1080987063388209216) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396644407632502292552) (lf 138003608223824) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2007221) (lf 6494001596149522546714) (lf 2007221) (lf 2007221)) (lf 9150539909450900865052))) (node (node (node (lf 112711552966797) (lf 14362329174) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653869361651826838) (lf 1130493675550572552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832738461) (lf 5903624713299868942348) (lf 14832738461) (lf 14832738461)) (node (lf 3277079) (lf 882796791798988838) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 819754096684089396) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 1103489670912180246) (lf 1614019) (lf 1614019)) (node (lf 61029808365607) (lf 8781325800401094754324) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490121) (lf 882809985938522174) (lf 3490121) (lf 3490121))) (node (node (lf 55528894275589) (lf 918836583665762362) (lf 55528894275589) (lf 55528894275589)) (node (lf 50033081294923) (lf 134701583630378) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826572574823) (lf 6494019608349008805910) (lf 69826572574823) (lf 69826572574823)) (lf 3383707)) (node (node (lf 1564843) (lf 8265096218100487585864) (lf 1564843) (lf 1564843)) (node (lf 14698602707) (lf 7453115184498247565320) (lf 14698602707) (lf 14698602707)) (node (lf 136905708437736) (lf 8560081968405024210970) (lf 136905708437736) (lf 136905708437736)) (lf 126455380754476))))))
set_option maxRecDepth 524288 in
private def p27293 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x842829c667011541468078bdea09f403c5634fdd8b723f743a2504d8afe15e4520504b808e02027fdcffb20794126034805502ca40dc823c1b3208b1a9c821c77b0d65406e80d86a8a083015481b4f7996ca3de481b503f8cce1de432e503d807a02027fdc6110c1e039c7fd503b8c22183c01e803f029523be2bd88ee8c9b022c3268670a0731a9481bc165034540d63058fb0a067014c80b50319ef62c8a817c05900060332816c071041e197c815c77b0d7d40a602980cca04f1dd433e50258c0e27dc4f7858513d5408e30685390b55408633e901b8eea19aa80bc0cd0c8b19f432286c58cd6022a325c64b0d89405603380691631400e09c8fc09fe71de433c4feb869600927f1c0591fc3022c7e3cfc70ca13f6e3b0868a9fa706cc320c6b30c8223c6334808a91db23c42bf88ec9f9f181c40088070b0a1ffa383c37700c509d613a90028c8f1aac323867f019909d613a87070c22183410581ff03d53ed602a860b011619ac32282df0d5209440d04fb184a20b7a13ac2031fc21c1c0ec8b870c1209d47e98b0f1fb62fb42108425202909d613a8aa516da3ec47f98b469f633f843838275154a07645c38b6d02ca182c16f8b6d00aa173c2e1825104fa068480d863d9fc61a9213acfe10e0e07645c38b6d02ca09d40908ff5165618f45da8fb100aa039c5878fb504b23faa7d8c27502423fd4595863d0b9e170c5a38fb1024609f40718aea8c7b03cc0788b4702462baa13acfe11f62094480b8aa500a21c1c0ec8b871f9e18f433c86a51fa22db413a8b0f1f6a03327e7cfb1202e2a940288fcf168e173c2e1865100b2406c0158aeb01de3fda80fc1331fe940760158058a0370144070901980b200ac57550178c160b7c7e78b4701e6080c2e785c301ce09f27e7cfe10e0e07745cf81d9170e18241018b6d00aa05947d8825120022ed41368b0f17da3ed406686790c7a1a5c0aa84a3094e3f3a80ac4a117dd3fce30582df1fc21c1c0ee8b9f03b22e1c0b28055039209440d08ff30d4a2c3c31e826d0d7a2ed4176820ea0271de43524fe18e0e07e47e14fd58ef61a1a7e1c6110c1a07fc0f7470783fe2e1c7e181f9173e3f540e68acb03962d64023808102662cac0908fd503fe2e1c7e181f9173e073456581cb16b2011c040813915d601a40488707161e014c7f080cd0cfa1914335808b201a2f6c808c3c117c51c1e7ea81ff170e3f0c0fc8b9f039a2b2c0e58b59008e02040428707201a2f6c2288bef201f10b430484a0a01b1824805c6071ef51c1e30486070e0e3ef2804c08b0d0e1dec3344707973e0734565813915d602441cf806917c60f0408486870d16190432386690e0e022c00583869fc33f845da825904062db2803c63d200b1a5c0aa4ff980d20bb47ff4fc3968e3fe40908ff51f862caa7fcc1ff170e3f847d88ff904ea2db40b28251168e2ed4800900383f22e7a800c05505da06840a986a50ef21a5a7ffc15301163ff67e386969ff7038c0a34ff99fc23ec42e785c31fef080c13e4ff58c16182408d4fef81263fb60b28fec9fc3182c16f81ff170e3f540fc8b9f03962d640e68acb04062db40b28fe104a209b47f78b0e9fe701540d086a50c7a19447f68ff1800601627f7c0470322007c7d98b2b01263fb602a8feb819a06847f4c67f0ec21aaa7f3c0cd00b23f9633c8fe38ef219427f0c2931f613f7e3bd86749fbb1dfc3b44fdb9fb63ed604680931f693f6e029860b05be094410180d516da3f66340816503423f5e32586ac9fab201c31687f49f9b1ab4045864b0cdd3f1630586091f99066e7e28be28327064c00d819a9fa7182c13682de9fa305940d04fcf893a2fba7e6c0a1023d3f2e1078fc981161af47e3c7790ccd3f163048607041e1af431e866701160f047de4fc38242048c0928aeb15963f0602280809f7f182430383c71f7b3dec5ed4fbb900a189c4034fb98086018a7dbc01d004606427dacb2b1f67182c304811e9f63182c16f46d98bba0cbc23d84188c9f193c36c4f9d9f3a1b827d7c5dd0c0105d60b981750bad3eb62ec853b0bfd3eae06d827c9f53041409546c98efa1b227d3c5df044609327d2cf6900493e8e16080bf1f451b4e3bf86d29f471764112829704993e862a185a89f3f17741fb847d0182106a7cec77f0d8d3e6e1f684108edb1db42dc47238eee1c8a7ccc45505463e5e39c87430dcd3e563bf87329f27176429b85fe9f2317642a185fe9f1f1a44365c7770d953e3600f802109b13e2e23d856f06760ed27c4c56508e20e4c1da4f878bb613c430c84189f0b0fac207416f82de05b47ba4f83856a3e060ff8f749eff10b421480aa9efb0c1c1ca4f7b860e0e727bcc2110d4a3dde3bc86bc8573182c15f82b89eeb182c15c4f73885a12627b8c7790dd53dbe21885d70a260d627b6c7610cfd3dae1a9850d8a0e14342eb4f6982de05c42eb4f678bfe17b42f783589ecb16a47b1c1fb0b613d8623b83ba9ebf17142e884309ebb17b43014f5b87820f8a39ec7790e793d6623b83be9eaf231c15f89909eab231415f898e9ea715cc30f46058bb218127a8c6070c1626c27a7c37900c53d3654a8451154106260c7818900493d2e23f861e8e8f1df43a34a3188ee187a50fc38108b1286e50d8a1f086e28c250dc43b0882286a1fec3fb07fa00927a4c48307e6114a413c289104d) (q (ReplayFast.packedGroup 6 0x168489b81f50b42019c028808b0cd61dd433e8977220f0144304900f15ea26ce88384a092ef0144045866b0eea19f433387790d7a0b2c30485cf0b86181c30584a10842403c140913d2262071c0e4820f042225dc2bc857b136544c633587750d52199c3bc865100a2008c0af816d0346068427c825f06a62bcc1ad9130a27b014485f80d315f144ee0028058a26f019c3048b5b201e44dc57b51398b4244d45ed9011170e07f45b680670c12403c58791378942024c12f842120b9075633387790ca22d640ea5135840a403c1008b5b226743dc57b4abf8c1212842108067201e08045ad8af70de3024c12f905c8b4318243038f7b157e1bc45f78bd7079216845e0913304062daa899c6f103fe2e0c0338fb48b432afc3788bef0b4207f41c28b82a25306e400881068b432afc3788bef0792019c028808b0cd21dec3598b6b0b422e0c2a6829d02ca06e22d0c6f1157e2fbc1e4806700a207d45ce85a10116199c3bc9128a26300b402e4bc584ea2f12378c6070c123dec378512f805201d2891c28101d209e24d9c08b0cde1d043b185a10b1d1bc655f84511f7e019c028808b0cda1d84378912316f626cc5dc820321ff3ed45b249b388a22f445ed860d0c160a7431290ff03ee26ca87fc45121fe2f6a891cfbf00ce2f44028808b0cce1de435e8bdb03fe07d45dc8b930b46448a4d9c5ad1726168c4d9512d97a2183c30584b7166e12a44d450ff853a189416d845116ca43fc12f8255166e44540748ba8957f18243038f7b157d449e83186b4957f2afc5eb806700a2181c5ef83c103f608141038201173a2dac5e09127170544968928666a2531af48914abf840e443c10281fb08a2019c3048607157e3dec8944fc79f8e022a895c71307c144a6028860717a22e4c5b283c3224f05940458fcd0cce13e4892c7790b321af42cd912385d2085255fc20108a2419a45acabf03de073445a51218006016a88fc1fd16f9447631c89d6a237001c02d511995fa2c0c00a838ca22f19b43b0873f16e62cc45c18b870c4a12442548b7ca1a7189486946718ce2022a1c2c29d0c0e182c1c2511596161144581511397de11447de5111961e0f245814fbd8c12181c7de510f8c12181c5e08f7b08a22ee2886d06708a22e0a885c051019d41ce845907316550e362a6838ca2130b340a947e18c12189422887e0a20f1084882c093019d26c68318716870b153431189b0802b0a740098015021e0e140dc50d58c12181c86a48b585ce0a7445a51039ef60f045eb50318c12181c1e39030a2030f1c5e850ff8c4a0a7417582d6a1fb15344cf50fb88620d6287cc4f91f9b3f340d150f784be3f9a862d0c5011543d62288840a1e71df43b5c76b0b7143c61d1881ea1df0b3c40c50ed8eea19f485350c98c12182c86482cd05a2268a875c6090c16254c4eb82d313052d660288b58a1d30a7416a50e7a0c61b02872cfe100bd438e1b58bbca1c30bfc1a850df80a2017a86ec42121b7128c24d4b59805a01620eacb8703aa2d6286cc66d0115435e31c8154a1ab3dec5eb50d38a9a2f5a56ac02900562adc83b8ad495a318243038ad0a1a32dcc12b8b70a19f0b9c10a50cd9772095c5d450cb9ef62ee27f3c051205e1d0435681a1002200147f3502f80a21964340902e8c8f191c7e84fbf87963efa80dd01b03494326304860b12de0b3c4a050c782420552862c66d21871d843784ffd9ffa0562860c3c7011542fe5c6825f15f142f60498069053a097c08390a72177409c34450b992ee262a85bc7410d7142d685a8b2a83ab05b40ea50b5853a2e1a858c06721611bf63ba86fca16705b40f750b185aa041c37987410d1940fe81f808aa15f2dbc14e8b8c83130c9c0c441d58c0e182c0ea81c6a15b41940a950ab82d60642854d0630cc1429e04980cc92670a740d848f380d206c2460c8f30c5a2302488c9330c5a2442371c77d0dc54296813869aa1471d8435b509b8c1e182484d50a18366427e038909d8d721d04332509b8976126a84cc1dd20951936326871ca12f0b3c7ce4fc79f8e016a84ac019007a053408e509382b612ea529c63914a5424681386b4a117181c84588a8a11f19bc045508d963e3f1457e508b8c5a2122390c77d0e41420e10f823e9ea3087c15149778c0e182c4bb90831ea13dde3588f77041d4216303860b210942262d189aea10f0594823d0471fa142164c589778c0e25dc16682d313e525de3038977059e256a841c2d1128d4206313828ea0ff087c11e507d8c0e182c0e3801f1f6541ee0af81c6a0f3026c08f50778c12182c04d8135023941d611082d3054541be33a877b0ca5200e10382750406201c401906ea0e72c642a68b22a0e301043834f4d9e9a29da837c62710092b461e39060955b2b448378aa902462ab2837c129024a2b3a568cad11622049c558506d849206427cec21f1f3941ae2bd8f7b1ef12d263bc86b0956b2d2455a8ab8a0d30f241e2900d17a1419e30486071ef62dea7dac1651f693f3e3ba86a89007181c2e585c3100e3f3c400851b0a6e15ec4014b4983a207345a450658d36418e3ba8654a03b015480e41578946055a830cf7b16c9417e1e28b66a0bb014c045902101a9416e0798a809f3b08f47ce82a28dc31dfc37050598b42085282bc0f3150540ae359902b04212ad60e58ab4a0ab1dec32f4fc99f92) (ReplayFast.packedGroup 6 0x542d18884802b075404a800704ea00540ff8b6e802b181c3048f7b172616842a68882800f075430680950b5a168403380510c12182c1c5800703fa0f74045866b0eea19f400a85a307b62684828829d20be128200ac095000e07f403380510b42075430685ad07160f7404586690ef61c0c35986870cce1de432880ff0c12182c00a4007812a0e2c0ea860d0b5a168403380510c0e182c0038bc516c20f742d1910709f23f247e68387839241ea003c09500ce014404586670ef21af41c581d50c1a16b42d086090c16001c2d18a4313420b3c10a4007812a019c028808b0cce1de4328838b1f7a2db4003805d06d62fb2003c06700a2022c334877b0e061a1c2d08027000e000c0028029070e04241ec8acb073e04840e4808887bb18243038bc516e6168c7bd910287b3019c028808b0cd61dd435485a11f96068412890c8802b3ef45c390b5002a3ed44d083d9070d0f6e30485a30c4a290a1c5c1d50c1a02542d685a100ce01443048607171a2e7c8808f7b03fa2e4c0458b5d0cd61dd433e83dd173a18941c583da87bb1824250842d084244f21edc06700a2022c33787410ec619b43b0873f0cd21dec38186670ef219442d086250922163c1ee83db22360e1a1c5ca410af2290a04ac207040a153c2d0806700a21824303809516c23dec1008bb916e6022c0b2866921f21dec2cc86870e06166c7e481c9039a072c55d8b4f008e0214040839f02420e2c0d7810a812b15dc0ea85a100ce0144304860d0c0e182c04586690ef61a1c3b585b10a3a1df414e899f1346043c04b80950a16267426185e116ef140487987528efb0754306876b0b62153c10091050a160d6c1b0835305fe2dda3b5c06700a2022c334877b0e061a1c33387790ca2168430486070c1616643b5829d1f6a043c4d0801300220f6487c838720c11dae2a786070b320804882850b06da2e122a7c57703aa168403380510c121834303860b1ef608045c9820516de42bc5ae8165133e268c87c808b0a9e16644ce86690b6217843bd851d0a021a1c3a9810f0efa025c04a876aa20f168c51e510580ce0144045866b0eea1aa4334877b0d0e199c3bc86bd0ca216843038b5b16e6451402e84f9000600142cc810f0342166c1668214a2072ee42a68a3e9f6b168403380511f69440630486070c1642bc5cf899f134643f62bd89a0947b18243038a43147e161451e50e3853a20ba0eac1f703a9434e304860b053a18944d1505f88420144216910515ed414630486070c162e0c5f78f7b053a43f45eb501ba14a05620eac1f903a92e0680d808a960f12a40ac41d583aa2eec0ea85a10c12173c2e18607160e2e040fd8f7b201e0a048888be320be097c4b7858912d52e0630486071ef644045ef4b0780ce01445c0808b0cd61dd433e91071702075430484a1084212043788b06970307540fd85a10c12181c3058f7b17c62e0414e899f21a6268a5c0c1f516f925de09287e083ab2e044bb81d500ce014430484a1084245025f3c77b0e0525de4bb8b81878a0f040fd8fbc92ef07542d0806700a2182430384a1084207ec04586690cd61dec3ba86870d661c0c33e9051220e3dec80786f1223207d489b41d58b42019c02886090c0e12540ea8f7b177207ec5e2808b0cce19a43bc877b0ca21c0c8a190e32235125630486070786440a0eac1fb0c0e18247bd806700a2022c334877b0e061684305897706d612540ea829d13462e045f641d58cda1d8439f86690ef61c0c2d0806717ce075224ac35b00ce0144045866d0ec21cfc334877b0d0e168417a801306a2043c210829d092a07524bbc6690ef61a1c33387790ca21684033805112ee0a747dad121021d2e061c68fb492ef19b43b0873f0b4207544bb8625092212940fa8b80a28b014404586670ef2194402e80051f99450e1c6903583ea2dca7dac62517ad2f9e4bb862509220f5c1c381f520cd25de0fa8b82892b2f9c31284948b43168410190348b4316844bb903500ce18243038b671ef62f441e48fb521cb07fc5be497792ee2f14103903592ee2eec2d0c9770b4208145e283c50406450a2d0c6090b42127425184a1084225dc8728bc5078a450c0fc900f03fe40d42d183c500ce014404586670cd61de43ba87130cfa0f94883836b1f6a2e0281ac06715f2024c81a905ca287168430484a1084225dc03380512283403c57e80932043022c81080cea1cb25dc3048607040e43947bd83c1177143964bb806700a22ef41b590e4a27f1824303839ca017227c4528585115926ce1e282051f7925de304900b0b4226cc4bb900f226244e61028bdb078a2f42898cb0321ee2d924bbc5a112ee26cc14e83c907820e0c898820517c544c616585cf0b86181c305900f050242e27adc05f20ca05624d9c9770b42019c0288609011619ac3ba867d1eb60e1480789b316053d6e0338051011619ac3ba867d0b421824250842120a208148838f5b0de2403c58150518c1212842108051220a44c27adc6090b42127425184a1084225dc0338051011619ac3ba867d0cd21dec35986670ef21c4c14e84810c0e441c0b281b907021bc489890f90b32166c7ad8b07a0a22c1a87cc05121f144c68078b0e8de3019c378511b80a2446a4bbd00d227225dc1e283c917a125de2d0806700a21824045866b0eea19f44bb81fd201e26cc57b4977a272))) (q (q (ReplayFast.packedGroup 6 0x181c305894712d6041488787bb094240ec21080d50cfe1d8435581a709fa018c1bb8bc2870b173c2e182810c12181c305829d070a2d945818bdb00aa0594049825f129a251c312858517ae069c25086ad08421d0434080d4870b173c2e182810efa1fcc12f8385161d1df614e86090c0e182c4a08947070611440ea854d16da1df45f7482f8a9a42e23f9c38516d9153e0fd90730b9e170c13a82810c122dcc5bd8b5b15ee2e1c12f83c90a9e1df625084210de1153e3048b83221a18944b743dd95ea095457d427584ea07ec83983dd01ce09d40fd9073201e153c5dc910f178a1534339cbc11666183c3048607096e2eec2548a368a9f403c839829d0ce60e142a790d48ce7403c889849597de183c24a45a18976127224ac4b7092a2f8a2c3cb6d04aa2ed22a7c62522591256304860b053a434c4cd84a9168d0f7600386090c0e182c5468a95154a0a742a6899f201e3d3213ac0071506039c5bd81fb170e0f245ad805516324054045900f170e0f245c18451222d02565b282551751001e80680070406001c0ff83dd012a001c84580510c16125413a87030792161c2be858920ce20dc0d78f78892b081c00343dd800e07fc1ee806900d62dea1eed08b000e0f740ff820704ea014404586670ef21944339854d21fd12461e08b2487bb001c0ff820707b902560fc80078c12181c04a90cb012a422c0038b61071707f45b9854d040a2f12003c095000e423458f86090c16047c04d8adb203a19443bc86790cce01ac04680510116033c1e3842109422f0204ac6090c0e3dec24a809503fa0f74304860b023e026c04680211f8a01441c58b0315be2dec0158069092244e4045449180a2199c33587790eea194433e84908717125404a81fd07ba1824305811f013602340108fc500a201ac1c583d901150e2e84581fd03aa0144333866b0ef21dd4328867d0716153456b802b0923016c067835b08420d421c5c6670ef219440289018812b124424a838b1f8a44c424a849107163f142e785c30502153c04a83d98792404204ad07d00d61824305811f011a3f14028808b0cce19ac3bc87750ca219f41ec80950b422b5402c45a180d60144045866b0eea1aa433387790d7a19740e4908b04223f2c2bc90c91f9a06941c0800502c2097c03a8af303b22aaa04ac05115f202545ae454f8c12182c08f808d1f8a153c2d0438b800e2cac1ee8b1b16462c5c03583c9000e422c02886070c16022c333866b0ef21dd432886a90efa2bb412f8b81034215e40af838a8efb001c3be8099203a2b3a3bec00700a22d6402c8b15004e00bc0b6802505fe2c823b5c2e702a507560ea8b0e8e072e4c5b7854d173d125610284910ed63f14304860b023e026c100808d00a21c0c25084210efa2d6c57a8b6500d2033c33c867f0ef21d84328866d092a022a3bec6090e061284210849d09221dac7e2860b023e080404680210032007c308860f0c1a181c3be8599105e0d4c2d884bb0a7e407c0f78195156a1fd43f982cf100d20be5c990bf15f201ac82e83c1172d1df6304870309421084248876b1f8a182c08f809b0402023402884f9226640dc03481650d5a43e43a086590d021254581825f01a912561e084948e0712443b5820100a21c0c5ad8ad516d601a45688fe28e0712443b58fc50c12182c08f8201004244cc417877d0e0520be2e185cd21f51df60b2806900a213e487c9037078e1ab4585874104be40ba3b5c0070c122c8c58b876b094210b487b8aec8ed7001c1008b1902ca01ac58d80510c0e2c9c818808b21f24492381d0f7160519ce304860b023e026c56b901d16b512565b3901d15c5124684586090c0e07ec2488bc5092a15348654495a06a12460fb86090c0e3dec0fd908b00a218242e785c30c1612447e28ff5023e0a040908021011a026c0fa8495094210842d087030a9a2d945818adf02ca097c0158bd501a219e433f87790ec219cc35580b5034e103427c84fd17920d4c1b98bd88e07153c5bd45a180a22c3c5c38b6d04be3f641ec449583ea1824305811f011a3f148458051092a153c83390d516ca2c0c0b2862504be253406681af0cfe22cc3b082170d5625e42bc81a68a9f1824305811f011a3f14845805100d60f242a68b5b15ee097c80b44958c12182c08f808d1f8a01445c38bef07b201a47df8644892307d41eec00720e50f660288b0f012a2db20eac54d15ed025612f80cc800f001c1038095000d005686490ea800f005400386090c0e2f8c1e48f7b17a100562d0801503aa0f6413a820307ba014430486070c1620bc44488830b0a06bc2a6906a87bb075400390e487b3081c0eac00717760f641ee800703aa168414e860b0c12268c303899f0c1a16b487e8be287b3001c88f83d887bb08141ecc00700ce014404586670cd21de43bd86510d0e0f645dd80670b420a74087800307b7014402c43d9800e2eec0038b67000e019c0288095002a07542d086090c1a181c5be85ad17c60f6427c904d14790f6604586670ef21af4303860b17023f34128815f2192071c0e4820e8717071c0e48fc8812b025400385a10c12182c8718bba812b001c1008b7c802b001c0ea8b96800f168430485cf0b86181c3058007078a0f0424a8fbd1366081c7bd900f17722d9489a828116060a7412f8940800f07542d086090c1a02542d6800704ea) (ReplayFast.packedGroup 6 0x262c1028bdb0af616144c68989116e16aa0cdc16b0329052604a849103fa05240cd88b3092a0a745ce8b4305ce146a320c01d06a512460fb809484eb19040dc4149840a02562e785c30c1a09d404a8b1f16462c6c0a486f1165616b42488279163a0b843c446f1964a2c5c02a806b127a001c53b866b0eea1aa40798b1700aa2c7c58e82551fa2080458c4491800e03cc53b4149812a2c8c13a8b1f16362c44173814909222cac58d8b1f0b9e170c30685ad164a168c3e2900f0501124658f8b17092201ac3e786f116491f3e02a808b0cce1de435e90ce8de3181c2cd85a50b32142c594414984ea025458f8b1716362c44591806b00aa2c9c818808b0cce1de434b82e7164e2c445838b24812b001c0338095151a2ee45b0805502922eec49e86730cd62e8c3ba867d01ce2bf40498259019919ce00380f31519052604a82751772066c0a445878082018a0cdc60f12ed05265998b8d178211443078609177612dc25482f313a5025603380070de205240cd8a9516ca2f6c5e88055078a022c33587750cfa039c0798b03012a429a0cdc6f104ea18340a485ad0b9e170c0cd85870ce609e417487898f8a168c3c48b668f8b182c4c689f705a625723c4d0850b4615ec5d6825512c119ce0a4800720b6019c13a86f1029218342d6819b0792161c4b580f3000e173c2e1860b1532168c074828114ea097c4a482cf12f1161e2e785c316ba1f3c13c8b8b04aa0b943c443878ce60b3c4b241b18c0e182c14e882e8337019c303860b173e2db45f180550782022c334866b0ef61dd434386b30d5206c43e28587176a0b840cd8387034106c60038aa500ce2e1c85a8165036207240e68acb207a400c090899315d525ae079800715022a6402a87f38116168c33387790d7a08523f0c0070c0e182c5418a99053a153484447cf800e03cc54347c5800e03cc55245a18c0e182c38190af2171146e30486070c16260c3f9898a829309d437880670c1205245b28b9317b62cdc02a82e70b422f5c24e851b0d3a1d8433690690115168659b8bdb00ce18243058fbf0c4a022c4eb89910cce04143bc869702a5052613a860f0c12266c2d081488f87168c7e447898c46258228dc4a302b1052613a86f102921e2401e85cb0b861f14383851a8f13001c3048aa514f63d3455082e70c4a275a0a4c6110c1e05243e187890c22183c0a487c3168e2d0c22887e112d603c4556478985ce1f3c3c48ac7024a188c3ec47cf8c122fbc5658451024a1f3a3e2c60f0c1a16b425b87c5168e2d0c59d8451220d1f1630685ad05ce1f143c490250b462f7a3e2c60917c61f145f747c3800e2a9453d87c31541266e003860f0c122a1c3c485a117391e262e785c30f1125de30485a092c718ac3ec46f184021bc245bc53900c51bc613a80070b9e170c30586f1152a2e4c5bd829d116e03cc13c8ba9012a2506170893a91770f0c04548b796f60a745c9860f0c122cdc17385a10c12182c4c189910c1e2f5c24384b5130922d65bd8b930c22183430588b48f77001c82b478988a225ac00a877d81d60a02378c27500ce1824305877d0de22d9c5ad8b5d07820a743dd88bb093a22dc4cd81c901e62d7c17087891f9522de5ae8b5b16ce1844307860d0c1607bc1dd8ab70746073445b48bb92ee2daa3ddc6f116b60a7413a8b5d0c1e18243058b2f05ce260c22885a116d51bc613a877d00ce182402a87bb128212743788963053a05944cd81c9117606c407986b30d721dec3a0866f0dda24f45d682e104aa43a24cdc15b207922ee0b2829d00aa019c0e481b101e61ad45c5877504aa22e63548fd08de31824250842109021844307860d0c0e182c0f783bb12c60a743788b971586073445d88b9070222da378c3c113361bc48278aaa93370f0414e860b07461bc445b81cd01ce2be24b1cb7d07822afa4a0c0551282258c14e816512ee2f7c1e08067011619a43bd86870d6606c40e4903d2006048457289938122041a4b1c97717052506308860f0c12183430581ef0776250414e899312c62e5c5ef81cd08a222e24c9cac712ef1144079896b8b9e170c13c801492c7182430583a3116e264c0e684511739250630485cf0b86182c55c8b8316fa11441d18993141a0b4c079827912c51eee13a877d0c1e18243dd85a100aa019c459829d02ca2504334877b0d0e1acc0d881c9207a3fec090810b020e024c88a4941927a43045ef493d8782022a459c60f096e18245b78b3117062df417387c588a212a44e947bb8c2209d430786090c1a0eec0a485a10c2218340f7860f0c12182c25b88b3053a1eec22887c51326266c4c188b900de054455848b38c1e12dc5b78ab916622e0c5be83a305ce12a44dd477d80ce001c5408a9915062a1c02a83c1053a059404586690ef61a1c35981b1039207340e58a6d14fe011c3be900314e202040488121020d1df614e860f0c1216843be488585fe0dd41a9488380aa42f23f9c54d22251f0e4bb8a6c892b114486984948f77182c5638b4317be04941d187c28efb183c25b80070c12182c7a68aa1153229ec254899a8ce71824303860b128e25041c0893c8a9f03c40a3427583ea09d21c2d03f00e909d6003860f0c12173c2e18275050207ec839854f070a2a345dc8b61178a2bf42a6877d04b22e8c07985a1221e19ca3bec09302ca01540038a8d0c12)) (q (ReplayFast.packedGroup 6 0xfcc22987331d0a3a0c3bf836b0d1e016c015812e8f1301443c4478d80d206e40da81630392412c72847898d6a1acc3ba877b0cfa19a43c480ce8d17024c14e80690d121a1c34587750ef61d8433b86990d6e06e40da815f000a058c0e48e51008e1e3471382e702a6048c8368d1a8f1b011c80180811a3604840598703846e0642378c051053a429c33c87790ca20144034902f0e821ae489d81b881ab1bc482e80d5091a1a042d082da8de3122c24490c505b5055e2d580550de206c412f8d551b22307c6c08067053a05940dc86b50d661ae43ba877b0e82195433486990d7e1a34381844f0f1a36e43e78d6305ce083c0e481cb1ae2011c040849d0242055a3e7c0ef203a33da3c6c8bb1b691c0e0338ff1021d1bc63c68c311fce35522d5c7030de206c42d58e771cea311c6f18cb900d20a7401481cd036a1ae43a0866500e204940938e270f8b03bc68d45ab84be16ac6aa46f18de21c0c033878d1cee39d46238d7719720a7402881cd036a43b435a478d80aa019c3c6829d02ca06e435a87bb8eea22e23c6c4911b011e26244808a8e0739ec75d8e0b1d36316c669805500ce059401481cd03661ad435987750ef6195433486bf00ba1bce045821107a63c0a378cde31bf232b46f7805500ca073484346738b7a06e232fc49d093e0ffc23445bda1461a2a2d5c06700aa097c60f8d8119420a740b2802903721ad43ba865500b116863a086f289233f9c627438580aa43a41c28fd087bb09647f3438b9d1e0b8474b4387853a3f4416d83858d521dd437741d585c20b8c71641b1836235dc12b8e788363097c12a8d9e812b1de434240158b9e170c04a8fc5070e06c413d801517722e4c5d48b03219a0b8440d4015a11600541c5801516c206c400a8ba3012a03fc84682590c12168480f85cf0b863f1413d908b0b5620841c0881e802b02547e283870362168480f8ff50262173c2e1827b211600541c1838107ba07f40ea85ab0922081412b90d10a9a2ed20eac1fd00d62bec57c8acd15562bdc1708031039a07541c243dd812a173c2e18fc5036209ec84585a1203e183c30683dd077612422d0c09503623ecc7e285a08b57183c30683ba8b43026c07b43d98eea1dec35186a90d7e060c0d1851f042106c61c38095000e06c40798a9500d63fd40988121203e3f140038a8714ea29b4538805300620f64038865f0ef619a449e8a9887b3001c0e481cd20fa2a0a0d8c1b1177a025407f908d16662ee402986731fe906c61c38095000e06c454a8b93166e03c41738bd51f8a2c0c56f808f00a62cdc7fa812102a61a6c3ba867d019e1084212909b17ad06c60d880950b42014c304860b023e02341ec85bd0de216ac06746f1967e1084212909b16850f6610283d88b7b02547fa81210b42014c03585bd05ce3ffa2dec38703fa0814381908a8b5719fc3b0866d0b7916860358387012a3f145778af905ce07542d08205222107560fe86070f1a08140ea41b1812a3f142d58bb91fea2ef459981b10ce704845dd806b127a12bc80386668b5702547e281b1070e001c2d58a9516ca2e4c59b8b0301e2097c1738adf0a9e19e45ea87790d2e05642578bd08b5702541c38fc50b9e170c140801521160e0c7e281b100d616842de8fc5036218243058ff5023e048404685aa8b7b01ac04545ab8cce19ac3bc87750d2e19f4066825f16ba1dac59745a19f8a2bbc57c82e70116199c3bc869702a604847fa454f811e03321c3c1f703ea02542d0901f01fe3f142e785c30502001c307860d070e42345468bb916c22aec0798ba304b22eec1dd90f0870f1824305811f011a407c8458fc5070e0f740fd81b10c1e18341dd85ab16f62f6c5818bd100d203341e286448923153c00a43dd89220f721c3c0f3002a001c307860d15022a5453a825f07020eec1c345a183ea02547e285cf0b860a040a481fb0b7a1bc4339860d0b521682339c707007e19ca2d0cfc50c2218342d082188de30524306804100c61bc41bb85a88de3182430590790de119ce308860f0c12182c84a45ab802a07541c085ab070d16f60a480f10c2216f42e785c30f12093c339803d05321c1c2ff46738c22183c3394789829203c430680410de21c1c2d446f18c22183c10c81dd0ce705347fa45ab84be2d6c2a68b6c8b4307c483b80f68a9f0e041c3449184ae097c5af4387870e253a0d8c05300aa2bd20a4d08b000e2a540fd8aa50a9a07d45414095812a07f40a4820520e505260d88095029207dc5c681fd16e62ee40038a8d0c22173c2e1860d0c0e1244073827b040a2f142a6854f169e07ac0e588008a9f2f145d18b8d000e2a342de85c30c0e01040b580630356408c5dd86010b4627bc4138a66892306c433981488363153c14e8491029202540fe85cf0b86182c2d580f301ce09ec10285a10f1206c43788b028f13182c5da8b0f05c2095c49d46f1975243344a045ab892202540fe8205000e2a1c54a860d154a16b43f0454f8292001c04a81fd150612445b785cf0b861eec5b882e101ce2bdc13d90d11035146e02990a6829305245dc809503fa2dcc2488205178a15345998b8d000e2a34308860f0c121834303860b0b5a2eec2d189ef135e28fc17681051746153c3f34495947618b44e94149892202540fe80070c1a181c3058149152a2e4c59b8b7b116a0b9c14e803d1322) (ReplayFast.packedGroup 6 0x1b6e0348cb91a3607340488127036a16f4083405f82ae017c354cdf91cee3a3c033829d02ca06e435a86b90eea1d04354868d12d63abc0748e2d0cce0394691466780ce0244091810680bf1eec0ab805f1bde39d462786671c520b9c3568d1f01ca25e235dc4af06d63d6a356c123215a4072333ce7500aa019c5bc80e901c23a5c1c58d1f04aa407432886550ef21dd433386a50d82022c0d081a5041e08540b084f90b0207242cd8e551d4a011c2cc8081010a04f409d86858aca187a16bc6cd0ece1aea02fc7bb02ae262c16b805500ba30c46e782e7133a34340728e151c0609544b586ad0d4a1d043bc86590d3e1b6c02f8159091b1114147405d82ca01a414e805d03721ad435987750ef61aa435f86ed12d61a14072848d1c691a1614e8d15091b0b9c4cf42d7988e378c713829d05ce014403489a10372004400280590ca219543bc87750cce1a14375869b0116043c16b8159089e1234251849d1d0d268617386b30ef61afc376899fa19e18a416b499d85ce0154034901d0ca219543bc87750cce1a6c360808b02b2433c1ea8e1280bb01a40b2829d03721ad43ba86a90caa190c02a80910ce6048c61c802b206e005c02e84f905ea0d6c1a9499b82461daa4c5c0690f76055c4c5816501d203844c987750d6a06e414e8c311a1a380c80e863d12d5264e32a86a912d6315c80e8d2892d701544b5498b80d21eec0ab8c471bc6014414e80e11a3600ac04880590ca21de434286b1020e04843c647e18ae6079451847bb82ae1eec6fc8e771d1e019c0b2829d03721acc3bd86ed01ce03ac757825503aa43a23ddc1570fc21eec073898a828b038c0a1c1450c3a050a4c5ce2905ce03ac4bcce9704aa206a4a4c5ef0bfd0f6602a86b507b21aca3ddc06902ca039c3dd8949195a373c0e6894183661acc3bd86bf128125260b28069053a06e407586b50eea1aa402a89491fa2073412a8ccc929f253c0928123191d253e65881271a291eee0b28055129e373c17380eb1c0609543dd49778d521dd445949658aca0ed24a7c16500d2015414e81b90d6a1dd4354894f0ce60244075896512d709547e8496581c634a24a7c121207a072407589498d661dec35f86b50eea1aa402a8fd104aa38d44a0c2e7041d19ce034829d0ce6041a3f0ce751bc601a414e80e71c4e191c65c81cd024a06d435c87410cca1a344a0464785ce0a7432381c9207a04843b5c1530d0f01a434e86990ec21dec35b86872251191e14e82e700d206d4359877b0d32038c0a981231a350f4684f81b482af055c1e88e7b1d76382c74d8da500ce05943238e3b0ed6334c0e6812503661ae43a0866500e200c469680f11dca0964800476b9c16191c71d81650126019c3f08ee504b24004417876a8fc3382c323809300ce1dac01e8bb70392072c81e80851cce11fc2c380f1028e186c16282990322064c2668541066213c23b5c16500aa06cc82486b50d6613e43ba877b0cfa1afc067821108420d5c1bb8f090b4a3c0a323c0930c8d19be0768d2c8c8f191c0798ee48c8f015412c864687a30f446fc8e771d1e22ec6c843d184261f843b58def1b0232fc033825f07a239543378e29127b0b9c09288b98de619e685281528cdf010412f86f30cf219fc3bc87610d7a1b6c35588b887a301540b081d10066068435686a50e821de433786650d7a022c03a821107a23a823b5c06902ca24f46aa8ca1053a07340dc86b50d721dd43a086a90cca1a343b580f31ac604944a0c0710006041a49ec25f02ca01a402a88bb195a073482348bb82ca01a414e81b90d6a1dd433e86f28fc339d46f18d77197201a414e8093039a06d435c87410d1a041c09281271c4e03b468d42138b561f846f78d8104be019c02a803d0de619e433f87790ec21a5c35e86db0cda1aac45c8e2905ce022c0a98159024240f40e4821307aa3a8245cc05501e63a5c1c5828d034208dc0af81611caa22d610781c903211f863f08d5504be059402a80cd1b9e0b9c3ddc7bb116701a434d86b502a606cc417c121039240f2413c0f11a1903360b2806900aa3f4435686a90e821dd434086b5019a06cc04781c90fcf400c68647e182ca01a414e81b90d6a1acc3ba877b0cfa1aa434c86f30ed603cc6b182e702a6048c0788cf68ed701540d88fd08de7015412f90a68b57378c6bb80531cea0a742d58121207a1e340e486b50d661dd43bd867d0d321afc85381b101e6389c17382130c6a05622d5cd770126014c14e8069020e1a2434387750ef619f434c90a7036203cc3b58e2682af16ac0ab8e7b1d76382c74d8c5b1b4a059403380550de61f846968055024204e471d87e7104319543ba869b103f0bcc0a947e780be3c0c1b58f048fc3024c0b2806700aa00ac80e86510ef218ec33c8017019e0bd421087ce8de71f840d986b50d661dd43bd86550cd21afc379805e8fc307240e5904b1ccd1f3e02a873306b2194427c877920711e26011802103323e2c064473380b2017c017835b21c23bf2345c0ef1a59055e2d581571cee39d46238de31aee01a414e805101261bc40d8868b021e041c22787331c4e0b9c0918d1b0f123a1c3e786b50d661dd43bd867d0d32442c86e81588f9f011403481b9036a057c0b181c920da39423c4c0691d0612ac7fe88ba8e670484028806900da053c3c686b50eea195433e8789019e)))) (q (q (ReplayFast.packedGroup 6 0x162c2cd81c91caa3a940238599004a02142b284d50ab909fe1288fe71b01084e2d581d500aa005402e8251042609fc62d8fe7134236947eb865901b61cca13fc16504a2268435386ab1fae410c34e86df0cb206e414e8c311b9e26741738fe71a1a355407290df02b2380c2468e1484270594128821318b626843538fd7208619640d981c920064074696421384a205944d086a71fae410c32c81b903660a740e48c312006407468641d58b56005402e825104fe084c75d8e2d1bf23a3c14e816503721adc7ed90c30cce0b5469181d501e23aba109c27f0b56005402e825104261b6c7148e9b1bde0b9c01e80eb01c63a5c68f8123012240040a9815f000a058434d869f1caa19dc32580b3046e22d236dc1650db6382c6e782e70de325dc4d046ed812219ca36dc16513421a9c82181b903660a740e48e3b207a048407590011dc9084e2d5801500ba09441098da51d363fbc705427f802a017407980e704ef09dc2e4827e8c8f17ec14745ab802a01741288de31cf639d473b829d0b5632e436d81cd036a1adc86190e905ce0b8471380ef1cf116ae6f18e7b1cea0a7473b801500ba09442d58c470de235dc3238e2705ce0b544cd86ef0dda346c36e9043008a02640dc81b502be00440b181c9004a42c4728812101121dd411b8249051a39e2323cde30de235dc14e80e901c239e468d82e100560b541ed90630ddd16ae6f18e7b1cea39dc2d5864701ce389a35dc0510d751dd600e87888ee70194816477180aa3f323b7c3071ed50e1e02a83868edb01a4499438d80d60e323b4c5d91ecd1d9e3058f828ecb01948974763809641b202dc05100b5041e0338106834301540d0407580ca01d203cc06500f106de03481b6836701a40d9410980ce0422087c067021d01c60328070871301ac1c4410b80ce042a0d3c055034d068e02a81a2834b01540d240cf80a6033a068c05301a1034e02980d280e70194039407780ca01da0dcc069037106d603481b4821b019c08647618bb225223a4c7770ed91b5e3bb86d68e871ddc3a446438eea190a396c7750e591b763ba86dc8d471dd435146778eea19da380c77920a518ee3bc863a8def1de438046e98dee1ba2368c6f70da11a5637b86948e731d0c39c47278e861c9a386c7430e191bfe3a186fe8d271d0c34942fd8ece0bf23aec7670eb91c2e3b3870a8e971d9c3a546498efe19223acc77f0eb11d463bf87508deb1bd43b247578dea1d5a398c6f50e611c7637a871c8e831d043b1473f8ec21cfa397c7610e5d1b7e3b086de8d3b1d8434e463f8ef618fa37dc77b0df51a863bd86a08b731dcc2dc47118ee216e237cc76f0b7119263b485b8879b1c441e642fd8df20bf200bc649002d190e32180168c7f18fc00b463b8c76005a02cc05100b1268e028802b024601624d0c0551fa1262e2f68fac928317bc7d747bb8bb23d72375c04f1e9d13ce2ed84f2849f177c12745598c0e156215ac60b056917fe2ec85fe8837177420d44678c12119a2aec6070ab911a6304846888cb182423244f18bb613c227bc5db09ed13d62ed84f4883f177420f441d8bba107220cc5dd0831156e303855a8abf181c2af45578c0e155a126c5df0499092e2ef824a8c07176430146018bb2180215dc60b05750ade30582b68567182c159446b8c1211aa359c5ed1f251ac618383508d5b001c54e467f800e2a6233ec007152919b60038a908cd3001c5434157800e2a0a045c00714d9017e02e8de301e639e40298e7500d2055c0e4903d024204f40ad86690116024c029867d00be033c01c84211cfa0dd487046699d0a378c04980531cea01a433480cf0cd719fc3b0866d0d6119a621084251d0e126410384690ba2157c424415781e639e401e80531cee01a4356866902421acc0d9800500be022e3ba82070cd63a2c0ab808a8d671ad435987750ef6017c35f8039042239f43548f4f1d1119a601e806916c640f4041815d0ae611dc33481b302c6394435cc1e50c3d19a602986b30ef619a4358c6a501151ab60298e7700d21a947e546a98b4a3a0a352c20707a33a2c0abc3c51d05017e04980530cee19f40598285214d01760ab805d1cf63aec7058e9b00ce059402f8e3b07a2334c0e6812503661ae43a0866500e200a40188c5b1a5a03c477282ed0ce90f4675d805f1c76382c02a83d118b6195469680e51dca3c1417686bb1e0519d67bb81b28cab0bcc35643d19d76017c71d8e0b1d360594033803d01d6038c7728d2d05da048c0a9869d0ec21adc0d981c9039640f40428e6708fe051c30d82c50326064442484cd0ab9017e74d81651c16019c75d80e11a5a017c66981cd0062049c850405f9c16038469680911d3605940338ebb00aa039c62d802b01d2407477286510ca619543bc877b0eea1a9435886750d823f440d981c90396399c0238081024202cc14282150b4e3c0a02ec1570f76017c35486eb00ba378c6568def1b9e01940e68165128101761e8805500ba313c65f8e2900520b9c0928059a15a01621e8c0671cea311c7138cb9053a049401481cd07a11bae070898b1a3e39d462780e9203a3a5c1c586510caa09543bc87750dd61b044cfc2d90c5208524c5c0e100d2262c6868de3186232b40b281cd0366264e35a87750caa40724c5c06901c20a7436d816503721ad43ba80e9132525e6605812717fd) (q (ReplayFast.packedGroup 6 0x7343c4867c8f8b33343308ca08f13059403486370ce908ee018807083db18dc33e41e983da186c0f4416780be059c11d8c3901e2038c71a86611ac508ee07680ef01c2315c3308c1e82cf017c0b2805d02ce30e401e823b0cfa07240e5903d010a38943bdc47f028e186c16286bf8b0e064c19883b48cfb40ac0d9423b807a08ec71286bf207a021423f81470c360b1433e820d10921dde0c881710ab919f60b2805500d219f235fc16500aa01a40e4867da09206cc21cd0b7211e1604177c2071c8508ee31b8774830305940e59049030206ca0b3c05f00ba059c33e8a93181610e462b823b1882011c0f282ef03920204042813d0d7e187c6368c0b03ce15942b58c61083e1034514473385fe0dcc1a246bf98d6168c11c46a98e260f7a177c16500d20bbc33a41e5808e079409d80808873302c048805500d21aa40e481cb1882011c0408085027604f41cf80e902b6307c63686bf18d619f421c83c30cbe31ba21cc70121b21c4c7b683e307c210e406746bf841a2a4c33e868510911aa60b2805500d241240d99043216e1afc108908f07b3160411cc20718e106060b286b51f9e06842f486a30cee42dc02a8069006e0f640c0416780be00f411c81c9039640f4042813b027a03cc07381670cc235c439987771b6e36ec2fd86a90aca15ac3028a668e6708343bd87331b751dee2d28db482cf072481e81cb007a021409d813d1cc2059c3bd47778dd61ddc1da477b974e2ea430f87778aca15ac4524167841a059c77987338dd6259442446a996062c0430f466184b23fba11cc05f02ca01a43354181806e005c0c08183016a131411c831709be0fbc7ee41678b4a3bba044c77b00b5017e02f8e2700ba059c623808919720734092802900e21ccc330408980a201a40448e7905da3a0c3c490df0ca2195c32c87010d3a192c0ac83d5042905a683190de81130b2c14186a91a3601140728d771d0a05a40e481cb1ca2092404483db21be00bc1b78e7d1d1206d627681928113072432d88210e3a0484044839f1d060dac25786bb041a0f9a0b4c77702d219443bd90de82d3024c7f98b49221606d40d985eb08460a7c0b482630c9e16e23c4c36b1d091dfe17f83448ee7058c01685aa8d53048c01586a585e601620b3c05f1c4e01740b38cb9024a1a94176877f1cf11a960e680690ee6001433a40338066058c148c07104b742740d941679c4e1dfc73c82ed0eea394435480ad01c63a146bb8167039240f409086a482cf024c176877500d2083c33a86c10d86059c0b490270dba1a7481480cf02b2096c211843b0c920a4436382408d53389c176803d1a36048c0a9869f0c96083c10a81c9207a021423f81470c361aa474486eb07691a9602986a51ff11dfe03480eb01e235dc68d8e8500a6048c35287010d2e05542578e828eeb01a40e581630ce9017e02f8cb9039a1dd468d812700621dcc038866120c61dfc1ed8c468eff32e468d8031024e01c433090270cee02440798e7901ce02cc6bb82850a351dd665c81cd01da311c01483db0cb2192c35cc2110c6e083a335c1b30cea410c35f863704210c163bf805a80bf017c128805d0eea39e43c48d1b04763944023809100d219ac623802b07b6194c7ef8e85060a04f4041847702b90c165b28b630d72048409d80b5081a39f40f3861e86070c1418185d683cf011c0f383b301091ae60238b6516c602040f386b88cd709440738d7700a619ac28d4789a00603b40e48c4701c235dc3bbd02f0a3642dc7b681b30cae00141ed477584a209b40778d771a3603cc62386ed80560f6c7f2851a80bf017c62386ed0db639443bb8d1b02721dd23bfce850ef70dac74147779ca2011c5b28b63012200ac1ed86530cb23f7c3258775024204ec09e80b51d0a103473e8777039202141d9861e8ef3168c1e283e08eef39e4177820e8eeb011c5b28b630ee91bb602f8c4700ba1b6c3e28e51008e0a0c5b28b63059603a46bb86ed02421dd604080830fc20572376c02b01220f6c32886531fe63f7c81480cf016608742f5823d04c61b4c36346db805a072c0b185ab8366124639986b480bf2d940768d1b01ce017c6bb42e985360b7a11dc1cb006e07560b1823b0366060435186b480bb005402e82510b56075475d8df91d1e0a740b281b90d6e430c16a862d05b5084e09386ec83ab07542d5801500ba0ba41098def1d3632fc71482e7024a124413b86db197e38a41738def024a038c0a1879a892332fc71482e71bde049424886db989e00a402c4491997e38a46f7893d01d63602174c01500ba16ac10981d50922039c74d8cbf189e0ba412886da8e67418c1ed46db80520f6c32886591ee2192c4cf449184ee360412880f30921084e2d5816503aa005402e8251042632b40e681b30d6a162e7e789a08427059410986b504ff3f3c0d04213837206cc14e81cd19a507562d5801500ba09440ea8ebb1bf23a3c14e816503721ad435b90271f9e3f6c4b58eaf042638b43338d230a3603946c8421384a23a3c0b28ebb1bf20a740dc86b51f9e25ac75780e91d1e0a740b281b90d6a409c28d8d9083ab07542d5801500ba084c6f78e9b189e09fc71482e7091b3a8c35d8ea087170484040427f9d36019c02a825104fe03a406b80e10716347c80e86510cb2404c7b887010c9606840d282d9042a083c0af816109f2) (ReplayFast.packedGroup 6 0x348c015812305de016c32b869d1d9a26ce25781549267142c1ac48218126019c36b802f1d86208445ac65105de437a410cff32026033c820842109f208ea36bc16500aa10e41ed43cd9bf2019c0778d2300560f3227dc0cf1fd2069a1e6c0551d960f3402d8651141a1c021e6cecb05df0dac76641418ef601740a08e75189e01541778ea0827f04fc30f42ef9bde019c44287010ca2437c1b58ea284731ad416f902704a2146a0a3c05500d20dbc86f86511fe6404c380910b2082109421184fd09f61d241e641419366059402a877b0506017416582ef028230c470986d71a1a011470a836b095e290c86f81c90cae020434e90c682830bbc4d98283047205040228047116905060a380e5036a07240408085024202fc0a089d3104224cc0c94821904229041b6836b1e6520867968f2910420dbc86f49d38db639b4737882112cb0dac86f41b582ca01540d9904914861ad427c8db520c6409c0498964828f053c0b28055050622d451e8a4303920204042847f028e186c1628777076a06d402a8165147a290c2d889d30caa34ea51ec6551a710bbe4d981650ef60a0c02e82cb002e30c46e786db01de03a46ea8d0d1aaa0bbc023802b203a023c0e486510ca602045a48fdf024228f236bc1650056407436d86510ca637548098b491fbe011c0d09041036606e42f481c91f3a088404082a302421b9405986d7011e0992521c069036619f435a904320c623c41e990de916b1b6c45a81231a2d290641090de947f176430f4a3d83723e740594a37894e10940aa90a5019d26ce02f8de28ef701743bd8e771bf23b2c02a8067141a03cc0788e2d1a4626cc7664a0d878a2832518c4fd141b081c769477b80ba1dec73a8def1d420154033888501e603c47148d1f1d4626ce09184af133f1c04802499d8e0244aa442c3c5040e3a923bdc03d110a378c709816500c603cc078899d007a07240e58081010a1dec6ea499d8cfa16941bb8e18910b015c11c46eb802e017c02e8165029e00f402a8069133a07240408085024211fc0a3861b0c220b0416283b50dd61dc427c88848dd701540b2899d0392053c4cf86eb0eee16c44d983c313a612ec32f8f3093a7053c25784bb149e08344ee49b39dde3cb417686051e5217ec4f8499f80aa05944ce81cb1cc23ec4800499d80d206cc33a904305da23c4694812300d206cc33a867d0d6e0bb434e8eef0d7f0f540aa425382de064211cc05d00be005c129804502ca01540788c6d18d601a411c84af211e1c0485b8697036605540e4838a84730f1411c42538d7e094c0b28c0b0122048c17485bc9337055434d86771f9e190c82084c511491afe0a78165007a03ac4cd81b3037207240e5829b0102021423f81470c360b1435f8d711f623fba4cdc05500d21ad435b9043204e3f6c34e88f11326048c04881550212113c24284a3040e266c1e284af1e69266e6da8f2b019e108424c49939a720f141038d3c84a709441368fef183d08ee17f8358802f017c0b2806904a6005c11d4949a03a0f6c0148c8e802f094c00b805f02ca252407080ef0f8a16ae0e680290b552526129801700be059402a806912920bbc0e68c8f0f8a0244015901d0ca2418c809863b2082335c03486c509f20bd41e18cdb12ef10b41ac494982ca015403480e905de07346478ca1012200ac80e84398ca23fcc809863b019e410417a893c85df05940d986b520c62522129c253002e017c02e8e410db638940238439039202141cf8e3f06d6437c32d871d0ef20bba21cc16500aa01a482481b3087219f24b5c42d01bd259686f80cf06b610841ab45bd820e16f40dc47e188f6187a129c01700be094c02e466ba0c6016a2d3c2ff06a5094e0b287e104a6400c07081c903661ad483190df0b4e19846db836b02cd169e778836b1ddd094e4b287e10cd6011c36d816500aa01a40d090410bd225ac12989490ca2194c32c865b16923f7c325871d0366072404080850242081c4bb8091005602cc31d80b5050a085426283ef0df2169c1f784c51e52103417e4977873e34f469d8d390ef30dac3bc496b82ca01540348d290122407401586510ca618ec5a48fdf098a06cc0dc81c9053e020409088a58166229405a47e18cd6011c14180ef0fc225967eb865912911f8636d816500aa01a40d090410bd22524328865316923f7c0d981b903920a7c0408121040e2594048802b016618ec05a907f098a1f824b2cd3d0e020f1469c4949a03a437c69d836b1a7119ae36d8165129239843308d7101c239bc3358d170392024480e802b0ca2194c32b865920263f7c397864b034209444b280190092037c7348421081a0d9405b82870895259604081210166081c14290591ce5252636d828301de03a445a866b1a2e35c409081c9012240740408651003a3fcc80980cf208224f621084f906b124ce2b784ed076922d60b2805500d219ac0e58d170122407401586510ca6404c5a4863b1fbe068482081b9098a02cc05a85e9053e229683f87e187de1e2632486c68cd705943b981b31326345a0f6c165039607b43ba41679dde19846da401780be05940348167002e08ee65881cd0cd5005e0b2805500d21e245ff81cd209206cc27c86b5216e409c332823b01c2307c04980cf08420d6417a82ff002e00d4630423b97fe25e411d8c0a8f1303cc0b280e70f8a))) (q (q (ReplayFast.packedGroup 6 0x174623801703be04e468d802b071619441ed43cd808e07740c8438b9bc6024473a809505e60c5614e810683b7005c02e8e751bc604840ed41df802e378c73a805d03b70bcc62390991ca200b414e84910f19075614e82e30ed505c62ad894680bf077c0ed855d0ba605c4264824d032d017600b8de31cea017c0ea8e2700ba0bce0fc8e7a836b0fdc36c405d9cf20a74171805d197204943b5405d9cf20b8c14e82f300ba346c0718d770362024c858405d807a0a740488667036a19cc3448e5102be001433b805c85e739e4171829d0242048c3c68d1b0d6e038c86181b121d1075600b81f903a90a462b5861e83ab017c73a8de31cf60a740ea8cb901da039c68d82770362049c40c879705820ada0eacde31cf639d414e805f1cf2005c07380ed1aee06c468d8093205206d433d8e511faa42640908106836b058c04880370ce620bc0ea405f802e07e400b8de301e6389c73a8e7b00be32e409281b5006639420dacde31c4e32e40928e751cf60a7400b804101e2346c0a182130f32057c15b82bb044a076c0c8405f853a00f40788d1b0122048c33385bd0d12057c00281630cee394402ec0b303ba1c0a00bc0171bf239dc02e805f18aa3b2c0338055141a1c0445a40998132037a0a0c3150521017e00b805f1d1e050402e8eaf1cee37e43308d911c5a019c0718d2302463b340b2805505e60e2c38087710d2e13e40aa81b5094e3b3a1c5ca0d1d950bce1bb8ecb1da228345188770828f05540398077a0aa1a6202fc0171d1e39dc0a08eaf1bf219840738d90802f017c0a080171d2e017403b8e29028e313c176848c828f38a46f78e9705da051c1778d8100ce01540718d1f0246054c1e6869685df096428d41478d023fcc3258697041e054c0e48121024a40f465f4077802e017c6f781411d2e01dc627814700b90a4617e86f8836b10b41ab414787ba3604033805501c2347c80e83cd0ca103367f481a480ef017402f8141002e37bc06680ed1a3e0244033805505de1b14813902900ed033674b825900ef039c6c0401780be059406681cd03661ad47e7906300da01a40a080171c0619d44d082ed04b2373c6aa80e11292039c618401780be059406681cd036642dc33286b70d3a01a402a8141002e04940aa908f02a601dc17683cf1ddd033602f8141028e380c656805d019a0bb40da8c311c261aec70a41b582ca01a417686750392015481e88b302423f3c7fc815320821a7c32582150b02081c70d40cd828e32b46e7805f0282017470180cd01da30c407083dd1aa90336686806900aa0334618901d0ca21c041038e1b078a384a066ce03019a059e0738d54819b0964066414780be050402e8017028e3334176816717fe336435d8cd682cf1f140a7816701c6253a0b3cccd05da01547fc81530d361a7c7e7864b208208542c0820719bd051e00b805f028201740a3816702ca01a40da829105da19d40e482ed008a015404081211ff2054c02c869b0d3e00bc8318fcf0c96437c820821506b613e41e985a71e2d0a460b280551dde011452181c901020484778836b095e437c8328154836b06d417689a31a721aec69d41b58caa34a20b3cc5705da1dd4620804702ca01a433a81c907160bb402a8ff902a61a6c34f8fcf0c9641041ec8214828f051c00b805f028201740718167052220bc0da416780d2015433082f3039240f4090816685e705940348055036619f4824904311e216041038ef48523059402a80e31b3e0bb47fc88b302a63f3c34f90410c9608542c082071b79059e0b387010d2e207a0b3c2071dea0f140b341b582ca01a433a82ed01c6367a0a3c6eb028305040a38e771bf23a3c661806705220bcc62a8029036a348c0728d9101261b5a11cc2390cad0bce0788cc31bf238b40928d231cee0244033805513a63fcc04a870102120bcc06780eb1b210bce2278421091212847674033839e00ca148ce8f1bf2330c0798c55036a03bc69141b585060606093809100520594033805507b619443299013169218ec7ef89a1208206cc0dc85e9098a073c14f88a4828f050402e805f0ef6051c6f78cad02ca07340d986b520c629046f78cad02ca209c09480310521051e0c08147197e00a409286a4828f05940a380291335051e0338655191e039465080930db632cc12486d7005e33540a384ed032607240da42618b3615120a3ccd91942024c7f3825d04c233740a382f30d7506060c08cbf024a015475180671d4212bc442899e84731a74410418182ca01540c08a6d04722ffc60f803101ca302a11cc0f10d7e00c411c4a6d830205944cd8bff047303ac650418182ca0604536809317fe073409281b30b7a0a6c11c4a6d81e205940a78055129e29b435f8031007232cc66a83750b0d1afe0a7894f00ce323c69c81cd036619f435b90430d3a1afc4784a6d839600cc01b8c8e830305944cd8bff01e206024cdc125052106067f7826104ba024c0b28067029e0154141894f0b7a0a4466b8c8f03023364257899a85230734148477b80be05043bd8def195a373c0b281cd03661ad483180f3148330c451ec02907b51dee02f814100ba005c65f8e2901e6313c01483db0ca2019c02a83cd8e020bbe4428ea080bf378c02f8e74828301743bd81411cee37e47478c55079a38b41778eca93a71a5c410d0d702a50bbe4108d9101ca) (ReplayFast.packedGroup 6 0x3a6c09c8e971bde313c01e806700aa07ec75281431caa161c0ee835b043202142cd839f03c63a820a1c1fb1d4a09540a0c06700aa05840d08fd7211e0f14750413f8ac2086209ccdef01e2347c07580f31b0238a43798ea302463fcc34b89b31d41001e00b81f9000d00ce1b98352800f00cc003801700ba04e47058cad0052059409f90f707b606e46aa86512026268412a82cd1c0603a46e780590252050a09cce0b0272373c0b281411c060b8c12a89a10d4e1aac7eb90430d3a19640d9815307b6072409080270101050687b8d5502ca05040aa86510cae404c5a4869d134244240dc415587b600ac0a1c0e51a1905060348055024242646ea877316b20724328808120261c0400e904109f2384c1e189771c2d04e670581650272380c12a89a10d4e3f5c821865903660f6c0e4802b0fcd04e670590f701d23552084c65b0e3a0f92003c01700ba00cc003816500d2015409c813f03720a7414f8cd300520f6c32886530cae404c38090551fbe1a744d090410bd2042469680e11c7604940398155079e3c0a084c095021104fe35a90631f9e0f6c86f9041005e00a41ad84f90b4e335209cc01700ba00cc09f80070272050471d81431dca059c696804501020484178815300b21a6c01790631f9e3bf486f904106b613e42d341678122268c015812307b6194432990131fbe268414280b2828704fc09c81411c76050c0728d2c828f15942ae4143934600ac09183db0cae1a7486b414182ca01a402a90031a5a024401583db0ca21c0431d82f503f61f3c785842d07963c1a09fc165053a06dc0dc81210d6a42648318fcf16b20f6c86f9041005e0d6c27c85a71cd1042604881270c76042403980b5098a0fd40a0400782ca001c6d2829d036e06e409086b520c62d641ed8d710052050a003cfe704be059c71d800719a600a4092823907b5001e0b38fe704be024c0a38e67176e001c84c81dd008e0864042847f0ad604fc02b80f482cf0f747f3825f1dca024c0a38e6702ce334c0c0868a82cf2edc00381e521320774023813d04320a44042414782ca01a402a802d08722d620a1d099194104e60e481dd0ee6399a019c01703f200ca085c4c909e100ce02e80331c1630c40858dcf027232b40a18d55028e03ac70182e304aa054c2c5869a828f04a40718d0c828704e4656810b1b9e015412f81431a1a04a42a78ff30d2e0bac0a9414384be042c6e780f11c06385417189a10d563db434e86df01a6056421d828e8273042c6e78165027235540758e0305c6095437841398216373c12f8165020234340788e0305c61bc2085c16704be04040768d0c8203023c7f6403380ba005c080810b027200cc62d8c39053a0bac3b54033806601b40b88e3b1cce161c020814701c603ac0a18f051a5a02440188ee50066399c3d2805f03623f7c34c82f102a506c605980b5046e10343bb819309de3bf20a3ce3b028e03c478281b11fe61a5c15b41479c7634b40188f0506ea3c0c77e84af074e051a0b8c1650426220c0ea413980da0594092894f187238ec14e81b90d6a409c37980e31ac5042e0b281390216316c109888303b5042e08580f31dca039c3308da4821705941098883021504e60368165024e04e462d8979053a06e435a90270de6038460f41398cde059414e81b90d6a409c379810b81ce03b467b410180ba0594034805502e2040409c8c5b18720a7444186870372307c0aa86b72086128c7ed88f10216113c2428f7318dd04e602e81650272017400b81e101c6077c13a81fb1e1509d60ef8d2d0122078471d803d02ca01a402a82ef03660724042839f00c608641ad827485df1adc8218fdb0d3a23c408481550796113c2518f731e0d07860ef8da502ca01540f042b782aa12bc78141e19c76024c7828a371e0e00f4031835b00d207ec78581e103660724042839f043209d62cd8f0303c70f144ce41e181261ad435b90271fb61a74067810902aa108422790da83bf05943398883012207560ef80eb01c634540ea8d2883bf358c67b81d501e2367a080c17100ba05940808c5b0ce6220c04881db983e0384605410182e201740b281010273334c3398883012232840718c8e8203005c0b8805d03f6040409c81db1e16077c03480550d8a0f1478141df81e6409c07381b083b7059433988830122039c67b41b19b4a0bbc77241718242017400b81fb020205c462d8bff053a06c40f081e3056e156c419417183f6059402a817103be335a0b8c1fb024205940348055207a07240f081e3042e06cc15b855b0d6a410c81388f103b605c41e28f0b053a26bc1ea89a483b73c0c71f86f3024636d40718d388363048481e8081187201140918c0a8203059402a815d002e07ec034810103be05c462d81db18e105c681e803d03c6018c041847706ea0ed2080c0171e0631ac66b8101053a039c07981e103c609dc0d882b702e1077e0348cd319be076e14e83c504e90406635903d19ad01766f1805d188e040465c8029002e0c1402880670ca21c040fd83d08203005c02e8c471bc639d40ed8e2702020bcc0dbc1b70ca20f6c00180050ce506de14e809516920c5400881b88203014403381210246426468d8e51008a058c016808101060f6c0e486510ca62d2435081b703060414080863b03c607845b28b630c3e11ec23883b110d20c5c73e41db83b6)) (q (ReplayFast.packedGroup 6 0x80c7d882a5055a09440868207027604f40fc8162827b125c0ae8473029504ee1188233054a0ab414d810d040e17042e78421027607e409983b3004e01240f68145027a187a0a2c053180e30a461a8c27185e3094047806902ca10340e588f30d6a19dc351872d0c8602d40c18121062605742518446827b108409e852f0946056c0a283db0ca2195c32d8b490e5e1c740f2816511e607240e580871bae376c6ec839f0ef107966828df31bda0d942068446828b37746f48de31ba2153436d413d83ce146c24b854b02ba04840a28d03011e04f20a2c2af028a07946f642af9a0a1b6c68041e587b6194c7ef808f028a07920f6c0531bd630ac6ef8d071bfa37dc0348165011e0d9402d8651169218ec0dc82f70a96146c6fc41e7875e3df20f2c0b5081a37ca09ec02b1bce37841b2840d027a016a0b1cca9195631f45fa8caf194e13bc0a2410d855e0b7a04ac08f012631f2048c0e901de0254048810c827b41bc05a413383ca011c2e085cf0baa17247b482df04660eca048c0e901e607e460d802b04a2081c6cd81ff1afe080c6ba821b05060b2c16f82af1a9e0244099413b896204f40ae413380d2059402a83db0ca2404c31d904105ea131427c85e909fa0d4c1328d990daa0dcc87982f91b1d04360fc8cf0812b09442ea85c901d210c410380ef01e6170410d85cf05060b2c10181ff012a33b463d8cef180a33fc099815d05be12c415282af021904ce1038cff0b82086c2e78283059604cc09d813d021b339c04b810d0c3d025e1ed80970ca50436016802f19d6079c67a409780d2059402a83db0ca2404c82084f90bd213fc27e826519fa1b5487980970c7e0bd417c835306e633d204ac251012a0b7a059c02b00a240740b286510ca62d248098fdf208217a413286d50c9e1b24371810d0db606e483f80b301220a8a086c0690a96130c7bd810d0a9a35742dc809105f618ea086cd551b6e16e4048840901690256103823104660abc15282ad053617242ea80e9086203bc079820308b60ecc01381631b1230646a68d73012207b480e815d093a1944090844f012a04320f6cd850946360c1b585a3078a042424441638baa172421883b302c607b21d9c5c10b9e0094183852f02b612c40408f53010507b6013804707661ad48318489182e07b460a4489a03a016c6bc836b1af50ece0dc843902ca35aa0b1c5c90baa10c42e085cf0a96146c297815b0962187c20d83b30106021c0138049008e07242a78c1f1ae235dc0b184888a9f01a42a943b380d20ecc2b9856b0102009c023854f0aa715346118d7d1aba36cc028901d02ca024417b863f0ca5153e6de8db71ae236d46d781cb0b46103446e452f82ba04f432f451b860e3dec1cb8025092e01ec0ae445b97e6329464e8c9b203a05943288b490372152c2a68ca11ef6116c24b814b02b914566428c9918fa324403480930a230f1427644ef8a9615347bd8cac89db014c8104491811e049c246c1072176033a244d01d224e23ca242c5a30ef208441cf83a3039a3df46f744599c4237cc2d181cd042110e60b181cb03650fd62d1821487bb191406942c584460b1412643d9852e09321eac47509750f4e25f84e087a30fac2198410879f11d420c43cd8be214f4301438b87fe119a1a3c09b022d0d061fc86d8862f0fe420c4315860e0d4a185c341003a0d1a182c6d104790bce24b84b285e30a5c30042ef88de0fe420d42e58e421d1c26f85b3081d0b6629f84f085af17d413d42b787ee107214fc3f708350a462648556851f11cc146c11308cd09fe19a8f8684eb1cd4391841084bb1334265802484930afc30f40c18182106a096c0b1025908e6370868e8427070c2ac41e38982154a0f0c78b0c5a1e420efc3ed08b1077603583c90e01054e238846880ef054c03b807083b7012404141d58492012c0cb41d380b60dac6ac41b785ce0b520d8c4cf0aad066601e80828303028408b417184ae40a20b3c0431e9d05562eb8f69004a132c0cc41458db6059402880690056407404786510ca618ec8098b491fbe268482081b90bd2096412e825f098a3e7415180b70dca0fbc3a4414382ca16aa0a0c2ff085a0d4209fc3690bf614ba09cc5110a2a175a091c30b0612175a080c4770769017e31e81a280bb097c08040598e6a114a00bd0910371001e00b81f900be001c6f7805d002e3a6c0918e9704aa0f740a18d811caa04fc68f804b00b232fc014813907b6194432986572026415436f81a100e2057c0e48191046e0b94146413f84aa00ac1ed86510cae3dc436f82e521020b6209cc12501c238a202cc255028639540ee90992006048471482e300b2054c002827f0d35048e003805d00be005c6f78e9b21ee36040918cbf00520f6c3299055028a01c409f83db0ca63f7c328809521ee3604141820b012205040598107059a050c09c4145824e04fa091ce9b1bde43dc6c08123027d050e0b08b590c7a0682091d0f71b02048c048802b07b61944329809520263f7c08380b3046e050416681a102be05841e68e54828303a44d18e28824703a47148123027f039468f405f802e07e402f4139a0fe0b5c0e9405f800e005c627805d0286001c65f8e9b00ba005c09c8e9704aa37bc0fd8ea50282395402f8e29024a0b8c45c879b028a360202fc04101ce03b413b882500be04fc2ad4143989e) (ReplayFast.packedGroup 6 0x1e4631a862b0c7227da3c6c29901ed1e2e510862714451dee3bd84a5095e2d023bdcb3d09522f923bcc43f088224723bbc9150eeb189c48b45b98c1616e205bc039016d04ce1e181328d33159c34c43bd88e20ef228ac5dd0a291236049848c84d315ac2d8417382e609a2044c47301111c8611287208523158c14842c5817e0b121ccc03d00c50a361cc839700460c3414681c68ee7186c30c876d8226119c2ea8f748ed71864259472d8b8e17fa390c2bd056502de20680b68e0b007c00c819684d309a40d5470382d606aa13ec5d504f91bde02090aa8de7026407e46f182ca069a375c04b01911b8e18f80788a5b11d420d45298a5214b236dc8570a5b14b444c46d7863e0c7442846bf88521282038c0a900e105c6049812502e11ade2eb830309a7134c01246798a160d4a0b8c2e30cf205c2352c56509aa0e442ab46a38f261e840be87948d3f1a7c4e2843713c11a7e219843b13911a660e181ea8d1b0124040468b87da103a343c1610ee119f60c884f48ceb11c41dd46738bea0a02337c161034119ae07784ba8ccf31ac1d28c0089cf05f42734665897e137a331c5710c3d19862f882950c01195687382108ca70af430f464588e6187a31fc37f210518f615f82b48c7705840d144618cd61c5a083c6fd0e0901c6230811e80170a740e68071020e000c008800a80e31a347ed90b70cc61db400280708b7b0b8410a45b9810202142d5c2c11e95162e228810e8b03024c0684553811e05c22a7c4631ef914d6035852f82ca1dc228dc75d0e6d14561fb85f50bad14462a285fe89df0c7426084de858b0a4c16243bd87260ef219cc4c709dd0c9e193833900490c16182874e8a0b17b429d860280bf017c02d44ff84ae393a277c53509e113b62768ca30742327a276c3a3074a36c2262c71109631c9c20744918ad2187a244c14f02550abe15786ce890b1d2c366445b843a08fa22cc475053d0ece26084e0875f08fc1bfc6d10e510bee29e85fe85f314142eb42e98e96137a157c72708210ab61ff8468854b42a43b2425b8bde18020bcc86d10be0c6c429417782ee05e42eb41d380d2423a0d7c05502c218ea0a2c2ff0065050e04984ec827b0e5c1ce8471071504ee03583c70e0104ce2528492824f3a7c0fa8ec6821b16bc059c0b3021a18a431689f4821b29ac31b89f8816718bc048c6270c6627da044c3ff051901e626084e480e70e8c1d08c8c80170734038909d11e5001e2e985c90baa094407980ef01d210c4103810d03fe0224036813303ce02440038c31180e30a461b80310a9a002c10181f9184e30ac0b281cd04b601d2005c3a31865001e07980ef01d217542e4843104a2081c086808900da04cc2e981ff03ce024400584210126033c33d8fd5055a001c018813b1815001e04980cf0cf6415403681ff040e02cc0398c0b189e25e42488079035e080c00340738126033c33d90550276049c039413b8126019460883c909d902ce0ff80b318160e8c60640b38126019409381f90166313c1bf84ec8167033c33d905500ca01c427681cd06fe315204bc1650365002e0ff8c1f180a308c60c8c130062049c61083c90a9a0e8c039865d0dee0e2400581dc8123174c2e485d501d20944218820703fe03bc086808900da04cc0f38029012204ec059809702860e8c09e805b06d607e46ca414383f2364209ec65b0e3a194c82a802900e60484093815d19f633fc251836b078a0f7a04bc0290ba6081c0f380971b0a36246c0836b078a168c1d1805b13620f8204bc20704360a0c1658203039a00a409e8cff012e33b209ec029024e04f424440b384a20224048813b0baa1724074843101de04340368133040e07fc07480ef04360a0c165820303f2364c67c8d831af2049c059413b8ba617242ea80e90862081c0ff80ef021a01b409981e7027603a42ea85c9086204346ac82071aba174c0ff80ef00da04cc0f38d550052074c1d1865b0e3a07e43bc8d4e8123022401485c90baa03a421881ff04a2043410380ef0122050c0a283a3078207e41ed86530cb2196c82a864b0e3a01cc090815d09460f7c1b584591bf9051604880290ba6081c0ff810d00da04cc0f38e1b1c2a0dac02d86590cb6192c38e81f9090a37e20a1c25101de17542e480e90862022404885d3040e07fc086806d0266079c09d413da15201c209dc2071c2637c470f854d040607e46f281431bf504ce24b813d05be0b040ae4091884200a404980cf1eda195c1ed4089840e03bc21080910276019c0498133011207b40a284ed079235120a2c0cf1eda195c80e814483db0f0427641458406081c27683c907823a32044c1330b9217540748251086207fc09d809101261084067867b1faa0ab422780ef01e604340a282df0ba6081c0ff81e70406024c0678f6d0cae019c152823304620ecc01384ed13264074742901d011104ce12885d50b9203a4218820703fe174c09d809101261084067867b1faa0ab422781e701de03cc086814503f2080c821902703da31546278c4702ca0b7c14d88f30266072c62042ad85d2043a0f6c06700a603cc362820707920f0463b41458126019c0a241e79ef63df40f2c5650ab105162108207040605120b1c36b00b505160678f6d0cae051460185111801051628a802b203a016c65e836b197504ee04885d50b9203a421880ef01e6))))) (q (q (q (ReplayFast.packedGroup 6 0x1e2277c22b057512f61f584b1863a13bc258874c851b15a414644b782fa1fd2208c6310c6610dc4e643cda23a28ea1d5c60b0b550c3e52e862d13c90abe0278344851b0c3c1ce41559ef60554146876b10bd0a360aa856b0ada0df414682af0fa615ac30c8911079a10441d58a150c5a26f2208c56914b218ac3b58a46879b15b446042af82aa15b42b5828d06fa0abc1e684b7097a05f418f86e308221d3438687270bee18b4315876b0fa117de2b5876b128e1f922f1c5430c090ebe1d78414897b05542b486190e1112de0aa84b70c5a18ac2b5876b137512de2b5876b142218e44e044118162283403c43d193b21d321e6c1550ada15ac14682af079a0f44313862d0ada1acc46243d182aa0abc2b6856b051a0f34463856d0c661acc47a43cd8ad215b41be83d1082212dc3d583cd0f5d12de2b6861906fa02c425b86270c5612f42f187450eb2292c25988e28bc70c7c260856d09be14742f1875b14961ffa2f1c6cb0e46104c2db8605050608fa25ec4b311c912de2b688c70ada186431c85f6882315ac2b688d90c561dac46843d18ad215b4475862b0ed623821e6ca4b0eb61d0c351428d8c320a343b942af82aa1dac4194243843a17a4324415582aa269423884b310bd08f610e823c83c712141214155934a078c0aa82af116606ec4e942af858211c4089876d08ce17540ff82b48483174c3b34155934a11c42598154837714f47b1870e82ab182c0dd89a508e227140f181550bb60e3c1be88331292207c30f80b10a7a0abc1e8862b04820ffc2f7838b0c060aa414185d7099a131c01289db067e292c27b875b02f6244a120c62b136e252429e8851079a0fac2f1843512aa104410e871f0e521924368824087a30abc4a4853d106602c43b089e3129214f442883cd07d60f444b087290e4e08742f586d10e22090612084bd02f613ca157c9490a7a20cc3b0862d0c72280c0588a35079a0fac21a82af10410f3614a83cc85f717bc17d4155866214fc27885d30bb60cc429f83bf09e213dc2e885c5008e05520f1c9a508e2078c25b84b309c313844b187d089c318b431c87e4896f182c1608113141d078e4d281e3096d12263498488896f11c4259881e83c706ec4d28a5308e20df40f184b709c217e440c817d096602c41be899b13be090410e89610c5625524cdc471133517e631686390bee05f425986390c5a1304058894910421b343a5875d00f2154418e85771f42280a270c4c101620df42fc881902fa266c2f88a710d9a1d2c3ae89f109c1277e26086cd0eba15442bb874b00f20c744ef862b1496276c52889b694e3090c141860093bf278c26086cd0d9e1d2c39384e107a214743b088509033182c14d88c5147e3d5c31584b3117d17e631686390966224a2fbc4b311cd12de238870883c702c41be86330c4e279c26081e3118e05f42fb85770aa212dc3ad45f7898202c42fb86cd0e96277c27045f7903220aa0f1c4c10c4e18cc2fb8471118e05f40f184b78d961d0c12185f909c1078e11584c106fa1a443ad81e30aa206b42bb8949096e16b40a781f9025603fc15d4a6d852a180a529c471096620ca528c5390b511fa610e828504790c160be84bf043a0a1418284e487570c7c03783aa8fa71fa431687d28edb11cc160876c91cb23d431588e48e1f14f42d44709896622121d5c0b107561c2438787230d2a104c09683e901fe119a187c023003a0c3a525c4c30b0a15424f8c9f10aa1283e23389f58b7e187a351c6a30dc5267610e8240925f283c3158a16924f24bc31589268cfb07d43ee430f861e0c0433e4825808e020a0ddc2bf133a20940dd89f4949302c4521c9d3116718cc4594a41944628de4578a318c5a2132511c6330c4e213a506c74d0e9e1b4439389f3048127d610b839703de007404149f38b6e104a4f8c57713bf14742d449d98e4e1052410c62d104225c24a3c6390c561f644e080b1063e27623e2c9470c621f124ecc415095a0ea24e9c7ed0c5a1f5a4dfc9bf0c5a285a298c4c70a6213ca4e2c405022a119a4d8c3d7075126be18f8f84934b0c1c1cb482588e6044c412499d857e182c238899c9347275c7a489d0933f081c2d642498c1609224cec61f0bb2266e25989489327264c316862713a9264e4eb863314891e564c9862d0f29264e4e58633145d1e2e3cb878a92f311dc25949499292253e31886330c4e278a4a4c9490c5a18e452b494993f218ac4f0494793e218e45284775928e18cc3ba4947927218b448a4937803a065a494c3310671244e365824291e70a1441548dd9d6238ac2548eb4917315ec2c28a4a916b009411984010bad22ce31387d8914b176405946f38de603ea442c8850c5a18e4524488593ce18ac4ec48838c5a18cc4da48698eee1e4e3c9862d1259217e42f862d0c72288a42fc9c50c56272a3d2c85f0c6e18e43d2485f90be18ac31489de90bf27dc31a89e290a3274431589cc90671e4c496862d121d20be31b86391251209e48786351225207e40f862d14a5207e40f89dc904b119c2df860904912086142845a903f18ac4f94819850e116a3f5c7eb016228b23f3c7e70c5218dc48b47e7926e18b448947dd840216b23e7c9a90c5a26123e2c63313b91e9652a862d13bd0f7602983dc8f3310fc22087dc82a3054409547978c72272c3cac62713911e4e31c862b122d) (q (ReplayFast.packedGroup 6 0x23062b188c084cf014c02a826691f70e4c0a948f58162116a479c0db01f523be32a805a87c30f041f048eb844e009405c824c91cb088c47048e3818a1072470c2930ef1236e7cb845491b315ac2b98218826b04d408c48d180a23f1a465c50f028923260b98359018e008c13881aa918f10943d748c5860e3dec0f384cf06b12306264855891730b347a848b388de1192446c213038617e2109c567042521460cb81950586088c149824c905311dc25d44d388e6134a060c47d01811a6615f8698877b15941de415788da055a0c3c571030d1f4e15e87d28773048c7b740d580a603521dbc3b90c320eda410c361005e016a2a8c6ab0cae0f6c00281a28287019c0a1404f8aa2013a40fc0b12105200e161861e89e713cc4b08287122d0a26144890d050e254a144c28b051223ea3acc5c70b9202aa351c97b13f20a1449c46698d463af41768e3c89e70a2414588fe899b174c2e2827a830f13340c384f287171d644fc4157892e0e2a045c66902ae022a2a8c60b058215423fdc7fb1d2233140e78e5c8ff71fec0e581d119811fee65b81cd1cb11fa60fa81fb0ab1055e0ff8803039a055a3e9c22504991f16067800d0e011ebe04780ce8f1344fc00a477981b61c3c10182d68eb326d4166897a8d171a2c3ac475d905620dc166884e8eb71d6c877881a845308b413c4227844e08a4012422d845a1d723b6cf451e2218947a0475d845e00923adc2d105a620b23acc98f05a6257a3a4c95b0b0a25622bac575101d17de40b85f7115d1d0e2fa8401045e175a39bc62b10851c3e2fa8faa8e1b036c13b470b888224fa371cee71d660b9c71b46a385c20b8c717469f93020b4c4a8468b85a20b3c4a5465f93aa121c4f0409f813a027c2eb45eb8ace181c30f45e58be229b22dbc81711e6213a29ec53d129115d63d788428a6314c43fd88148aa311e430f45318fa61de228dc51b088610dc465451b91b610f446444d3822611a2268c62d127113060be880486ab0bfc1aa44958a56149c42c4457863e115a241c36d14f911fe23c909288af0c744fe440f8aa2146c22b43cd89a2134a1d9c69f13990a3e2db845484a72754142896c83c708742f28748809f013c4a440bd8ad60efa044cf95103101ee290888c80f30dfc209405982fa201a027c04f110a013c129828f1f46016403d881f0f4a1254419828d0e1201e423e81e280f306243d2881f10be0c2c1f6831f070201e43a28f9508a612040aa831f0702064c73440599f460a3c12985d9009e0b04305805908fa187c2ba80bd103e062424a849b10660e040aa819301120ea63168892811327344f184b7091639c202ccfa3051e094c05e881f10be062424a83ed070219842608833092a022431689cd12aa122c02c40898112278a129c5d9009e0b04305862b0c720ea423e861f04a615d405e89d71382207c46383811f46245c0be83b303c7250414181e2876718ac31c88c7122e05f44eb88510936120c0aa81931ce1094e1d4847d0582182c12943a98c7218ac147885f017a3e8c4eb89c1122e207c3d288c707520c7c1c084c102fa26e4272828d0d461d12147c2c10c1611fc129c2530f4902f603d80bc80b30a3c02c40899476239c2608971146a24b40be821d07e617ac3c487e880f7022408984730c16197c16081130ece2694239811305820e3c03d876a85b322e42078a54851f08742f58748851b17bc7c841e38d6e0a7c18880ad03c5094e2b58a3e8297161447740bd82260b0405e85d50ecd02f624f828e80f702f403d814a84831fa424283b284630c742988818831f05f411e40c782460d62027c949018e0eac3ad82c10c16207c3d2885f0e8611cc24a83ed03120e040c78fa30f4a14f42b482c10482013a0c7c0ff143e1cdc3ae86b30e1a224a0c4c9bb0c5a2842063c75b10be031c1d58189129218e4315881f0f4a0f344e0828d07020ea44dc811110a2126c21984831e61031e3ad80c71f461e2a063c18f0c6a18c431583ab1f4624bc53586e3018e094a0c7c2c1044a044c3b341898582044c23987670baa269423441118a821d82063c53f05820894063876d0ad208c416c84f302220622063c0c7031e093a298c7350e461a2a193c32709e1013e387804f09e5103e2bc8a4c85b315a416c42318a7e15a43b3870f046208cc19343d78ad214c2129c3ed0c5618c43e28a07087e0c643ac870b081d013e027825287530fb41c0843f06320f5c20783a90e171c2c392481987da1152339c0db0ce51db626684cb0ed91de6404828910151116222891d125610fc490444590321de422289189033246c221891e8fff1f4c3fdc829050a21323e9c28b050e206a3d7c28b11211eae79c8e4709523d023b9c76b05650ad63b582b48edb0b043b5802502221d9a3b5c231046600920f6c06b03d912462ed84908eb711f416085db0c16187c2b487a48eb3285c503838113611d0e2b48a3e8e23131c1a9470f848213c235bc3f7083119262b789288757176c2b783aa88cf182c01282310d6d0e6e180839a855315b412441559ef626940aa864907f211bc23385dd0c1615ac30f82a9138a1c3c2f68419067a1ada387c15507f21b6418a431788de0c5a386c62d1496276a384c17d0ff51b8e51c862b14891a8e7ca89a28c9305544a4860388ea12ca2fcc5d3056517de145884e8b5718e43f141e383c6) (ReplayFast.packedGroup 6 0xa7408741339932168c1e284f908420d340998c7b00a6004464181fd0a2632140e987410b1a163c2a68625191e32544e881e68023014c12f800d0d8a41747e78011034d0036006800f09f504ce1a7813293a3273c210842d18f6118c0a18c7c939f261c64c4535879214d23e2c5a5192109ce2108c7f192603d4257842d192a0f0c249426b8e2e1c4c81387c484530ddc287835281fb01a436240c781b603f40638c9107820f0c1e28c8f192a326448881fb07ce321a07ecc9101d6036c1e083c5191e326418389110d6227342f9851700c208a2063c0fd04de320c5f880db04a2324c5548aa701fa09cc1358c9106d6437c063865109f2404c0d249cd878a27161038c9893730f1464c473181e63222226c731089926d62d283e49363072c10849ab86b61ac24d1c2f7191a0dd47dc452f80d214ba4cdc4631ef5261e1e28c90930b13f42dec98500d216f24c2c77102ca16f60ff8c8480bf286c45540018002003c02f43e78a16325c28b8c8309f2081c100859719163214034816520821dc43578fcf0e3a1b041f38c910b4a0f042de8c8f19121ac421680f30e7e2fc21f3c35b069a127c2518c910b4a0f041f38c8f073e26923afd0df17e11cfe87b8c7a8a130b9c6454133878a0d441a98421085a13e464a8c930c4a163c099873f0ebd042608490de85f3142417c497386e619e24abc97313ce0b344d54945928a255c1698986928b0b44167894482eb10a4215817487171a2c1c5470b8d162614167879905a21c2a4c2c69f088225564aa82d3130926664e589e3088227e24c7cb5516a20e9c55949698786023c43c49638b7e10c24adca8505ce2a2a371c9c90fae02c448a442f885e175a16bc22d05ad19a633486e280e701cc69a4943928634e41d28c9092870e9c1d08c8e88c311841f0488b8bb6177c0b58196886710cc439487b8ada16a243cc069206520361e2880c90df0114064471587420f842a6871517ce0e22436c1690e2d204e02680c887c30e841f0481186c22f72298c5d90bbe0a642988bae901b0dac23083e48f4f00dc2ec880d0f4e10dc448480d8bb21774219843b10e51f8e2ec85df053214c454445278092149a3edc45d023509d61f6827508a51e6616782d112850ea61d486390c56213a1d4c3a910851e5e4b38997059a272a3cac99912d20b344e844b7901612dc422478b8c5a2112399c1051f311c2638489b90c72280a384c62d0c5626da318ce1d1e1e3bdc6e18e4502e2338222fc3350d6d1116222845f17ee072c5fd445f839a073c61f444b88da11a2223c5ed0bfd002e092800a888b2fe461e81d1189509a630e861b066214fc1df84f7213209a2221c31507750de601180210469054e0108403022e054a15ac2bf02b606fe0df877282b7009408a82b4816b020c0f840438bb617642a4403788be00dc2ec85dd0f2900de021803702b6176452440438bbe17643ba4037815a00dc07e85d90bbe010c14c407b8e12222a021c0ad006e03d406d80430bb201ec2208639139d01ee056803701ea036c0218615097617642088a32808702b401b80f50bb203f429080430bba1e5a021c5d90bba177c4368a18806f00dc290878a806f02b430a8617081a110c03d8379006e18542ec85df097602d42ec85df00850de65a283791669010e1bc8043179502d65f08043895e15d201bc07b0c2a00dc2068043088a2ecc5e780eb161a12ec5f087af204e1a6c4d9812106ea02d2222c03706ee02b430a861708870e640a684bb016b17642ee85df088a02c43cc87e3088618c2021c5db0bba2d1459a80430e6500de03d86150bba184c01b8b4506ee0e645578167166a2ce41df835d074e27ea01bc521088e1e9c257803701d62eaa01bc7a7095e01ec01b837717c100de3d384af160a0e643d384af006e023c3d7867b1fbe02d40948ac0888f01ec3ed844b169a03ac578808f0f5e19ec3418fdf0e62111c1cc8ab3006204a405a444786b6111c2578b54889701ec2c3835b20e22ecc0758b0d0f5e1a0c398844a8fb72d148388b2c8f4f177443547a39fba137a3d0c36506d62f2a318c9ff01621f6a225c4470c62112a121c4bf04851e2e2ec85dd0f151e76021877e8a4f176c2ee877e8a43185425d445f8bb2252203dc51d0bb61764309807b10fa21e42938f6510f501ee22f87a70886110403d845f0bb6177c3ce87a1016220441a6852110251e862ed87a10a420d343d1479d901a02c43ce407b8c2a424c2ed885511160d3403d47a78a3a176c2ec87a70a3e184c7b247a78bb2117c2ef881501621e9c056834d10b610fc448815b0c2a185c2ec85df029a0e6407e80f510db036c14c485386162a3a22fc5db0bb2177443688730a561484429834d10dd103e1c0840e861b0c3422f839c92b3027c01242b9837e0ae2083c2f70712041c1904085807a02124a3c78906020052450c45908ea013420c42a185a6088415046b983a23f3c36086b8913f15bc27b41b18b2206c244ac01d00c5147e44a88991156147c45044c19132130440a4895913e225c2928894913f1484293889e9273024c067492f8c4e21fa496c69d02b124ae05280de923b006448e492984420a8a490c06900ce32a248ec021068522ee6458c7b18fa320c45d8c848607008c01082350605246e80d9028923335b412a8d6a922701040cb81910ae213c2488c30706b1))) (q (q (ReplayFast.packedGroup 6 0x1a9c8218165059e06e42c4852e819f00341c282d5019b31f414d811f089e118c64783c913460e32054c167191a04fc63f8c9106ee324c257835d019a12e442a40a783ee324c1b58aa9154e321c0538359084210b40ba8c7b21be19447f981ab04a2034a053cc9306d60bd417f8307191a323c1e081fd040a321464c85a30e29029626484f481430bfc4b94017814e02a42aa400d814231ec00680171906097c64580cf014a13e42de41398a5e321200bc0cf014a00340508c7b00a6145c28781f703fa326464b8c87190a080c2cf8c8b002e074c166864b0429043e64883c31929033e00680a118f632441e28c99021e320c12f86dc814b32440108359014202945f8835306b6108463d808d0ce2033a052c02106b2324c1a98421014231ec046813f06ee0dd463f8c9704d6033c64c868303f61c741ef8c86801b3244052800d192a03345f88021014a0d4464981a71eda0dac32b90de801b0084052835309f20d442008421014231ec0468aa9154e0f0c82e8067001a31f464180a70aa902961ad81391eda195c052875e821f0f1408740a582721a0c38e813f06ea31fc6488c9307be321c05281fb1371069e0508c7b011a10840684139814231ec0469028814b028463d8053011a00840fb81f51906321403480a50d89005e00b8c87027204f60fb8c828273028463d825f02ca005c643806900a6023401080a50d6a1bbc36281b905b6162406ac1fb1931005e0508c7b00d2014c046802101aa323c00b8c8304be029436283c11921005e5538aa9002e31f405380a90aaa03546478069034e0f2408740d5802e31f405480a700d2008400f8aa9154e0354641855506b20d4c0d3842106b604f40508c7b011a034433d86811eda410c2d0865705b606dc63f813f17e204e40dc800500b504e62c4810f840a326206ac01718fa028463d806900a60234010816504be029435a86ef0d8a06e416d854b1336268464a86ab091e3db406840a5a04e3f3c068893d0de1005e05082cb035a023407f80a5021e113c09c8017191e3dec2a588ba802f02340508c7b014a043c034844f0272320c12f80d5192a059401081cb06b2108482e85810706005a0e5c4f90a6a1bc464c86ab07ce430c0db8c7e827301a40508c7b00a606b407f813903a61d041028c99034e13e4289850f03ce325c647859f0a9a16320d3c0a118f60234010801f06b2108482e813d84a206aa09cc20519320f2c1e48c95191e23140f385d31efd02960508c7b00d2014c7ed90d9014a320c10289ce814b1a247e7816504be0682050c08d00422aa455380a10146029463e8067034e32641038201040a322c6428c83053a015409c8977192a04f4647858b078e402209cc1a7027232620d3c1a7190e07d40fb8c851906072c353868709f24102343c1a7190e07dc6418055014231f403381cb0dbe23c20e5c0a118fa069c64381f9191607d4642829d03ee320c0b2808d0042410c7ea81b9021e152c2a6844f073a323a0d3c0a50146008400f8aa9154e069c641855506b203740d541a7814231f40338021034e32541e586af17e21a1c27c84fd03960d4a343c13f18fe0154847864b0d0e14bc6408c8503fe322c867859f0396161a357c055014231f403386c520c6008406c90df06b60d420d3c98700aa028463e8067014a028c010908f0c96069c64586af17e204fc63f90cf0b463242357c0a118fa019c010842d06b20d4427c835b2289069e5548aa7034e10b464b850d06b110be3578bf082732a9c55480a3014a04e209ec359027a10ba36fc0a301420f2c1e48c95191e3dfc48845558a2614642eb413d8aaa04f2357c05107861aba361c3c50d891aee4b28c928c9b015464280691fc10f7e64684af0c9a0ddc1ef8bf1193200bc2d1880c8c9b0d6c2578c97136a0f1464c864d07bf0ddc1ef464d992e1b742d284af05ce433c284c92d0d850f7e5f882070a121aea066c0cd027e31fc1838c8f00d60bfc6468c91076e250c1e08c93095e0d741ef878f0c99033609f8c7f06a60d44210842d192631ec0668c830a2e143c64c8c97192209ae1e28053095e16741b4826b07c9033636f835309f20d44210842d18f603342de8c8a8dbf32441a8842d18f610841a984f9078a326406686dd840e322a066c25f01991abe362906310411a8612f866e8ce33f9486f464786da0f0c468458f906218e4416438980a23f8a0d3c1ff04063214641806902ca069c3b8422986da32420c1c3c105ee0e2209fc0e7027e080c6458183192e31ec64981f7190e163c0798c8904ae08a22c7c13f040a32640fb8c870406322c39886dd0d820b841fa8c9089f716941f0413f990613ec64c8183192e13f407380f3192631ec6448259034a1abc3ab813f192113ee64181fb190e324c1008c8502ca060c64b80e701e631ec644825903421aac10386df191608a6170864683070ddc0c18c83033b225411441838306322c0ce837702ce324c64680e701e631ec13b825f103a0d7464841cb86ee325a066c0cd01a5060e1bb8182827f167409f418383fe32142c38c8102c2059c03180e701e6323400e802718f632240fc8259190e07a40d081cb0d4e1fdc350835103060adc18e87f8834f13f44e2409583fa321403481f7190e081464c8053078a168c33888f10dea3f542c6858f0a9a18946478c950942113c2318c7d012a) (ReplayFast.packedGroup 6 0xa1c7aa44f3857e0b7c0a982c70236383c161828304b614ba107c509041d06060c084f30fb114d661d80eb1ac90b5e2fa8ff705ad14be13986270d1513ce16987b889c70fdc1e7428f86b6016a095c12b0d221a3c3658f95051e08fa247c6270f8d1186283814485e718fc7cd41538c3a0bcc0a98948885f1b8c841891486f307fc0f44189859a24a20c0c2cf059a1efa0a9c2c7057e054c2f783ff02ae125c0c041538c3a0afc16182c702a610bc2f7885f0f4a20cc270858f01620a34384848f04b60a0c84186cd0d9e1d2c393846106f2104c21f85b30bfe0bec0c4851d02662212230c7090632118431589c0891f18b431c8a11087202c43d285ef21061b342ff82fb0d661d2c28e888503ce2932230c9bb063226da22fc7cb087e1f42217c6b70ec210bc0f0834d0289054e3b082bf058e054a11ac0190469054e30e81530a6e0bcc3d2415388be054c1a9445f8c3a0bcc14687a4819b263406689c688bb0b9c6d144398506096a0c0c181086110be22f86b70ec20cb42998352882b25144ab4401859e3d421fac11708d10f9e05d80c30049054e1c7815283070e840c140c78ae6031a1efc0410335022e7e1808a820315ac080413f8ad63e82098c131027d042e2b1810a836315840d8406580ca24821e5c3f711410efe1e287c2877b132c38842898d620eea129c28904a624921cec3f71f3e22cc08c438d80963e920d5c1ab04a240ca1c3c04906020eb41a140a7813604dc053438588c60e7213ec5c704f90e0e36c85c71f210dee11d837a866f030c19b841c813311d4330892b0132106a124c57304910ba618f89af05d21c921bcc0b108290cc6058812a85b7291408287ec8297052c2bd857f041a27a20a5c14b11d90b5616a8a610b0a299a16ac57b0afe297a139c4f30d4509ae5328a6b0af229a2130c9cb01621f6212ac55d0402155a127c0691fa5048e1bc812284530a5c12d41e7897e04ca0f0c3f7053e106402682ff068507764e481d3852a096a0e5c193032e15b485941b98ec20a620dbce4d1cbe097c6b64091812222aa052c4c900aa15bc05283bd008e076404041a78662227a0d0cc63074631820bac4ed1b5d05a60b4817510c105e6091835082eb05e40b4831910ad05a636b8178827f026c08c413d808a020a09cc5df044e1e242eb41358586089c1274133863e137a08fc48509c5043e025804101f1041e2ce85a31dbd03562e385d504f5033e2ed8662819b02c431f8414818f182423880a98bbe200a04ac5670386157202ac393028d003e04d8134801b0edc2b98f7b08e20efa000cc91001a033404a8c8300aa2fc40638c850152323401783611042234400086510cb201ac00784f920261cf43258c8f122206840ff8c8b0402095412f8c99191231ec1fa80e905a209ca054c0c7190a324400680cd012a320c02a8bf100a20bfc05486c500d6323c0ff8c8b0402326406784f9026626ac00040cf812a320c0a281e109fa325a054c0c7190a324406680a906a607fc1a88c8b040204ca063cc91001a0254641805517e20144034852f0d8a13e48318821191a0bfc1a980a980aa2fc41ad8168801b324404a8c8300aa2fc4006873f139a322a006c00d018e037c216810e814f117408c4095812a32440fe8c85040a326402a8bf1014e232c2878c8d062a035464740a7812a081464c80cd1922168c105805517e2325c2d7836d10b102561028c99019a32442d183c503fa32140348203191601545f8800d06b6041c640816b019e325c0548c95014e13e41a681a901be025463d40a980aa2fc4028800d0c8e1c0401387130151033e02a8bf10a1e033c0538c94820f01a4028802d00b6194432c8b490c9610e44d8857d0e010336643813d020e321464380cd2082404c3288c9100aa1aec5f8410783ea321a069c02f06c21182066cc9103ea033464b81fb193213e40698315191e01545f88c8501aa051464640d58a9a0f24017836112860bdc083871509b60982069c35b019a325c0fd8c9906e632340fa805517e200bc64881f719060f14326805a819f0dcc6468055085d033609e80cd09fa0352066c05517e207dc64181f5190a4104809865121be01541148bf08153009417f8307191a323c1af83e080ab033464c81fb190e02a464b813f18fe0814100820719063214645816500aa13e40d18fcf0d821f148674055827e31fc0668c99040e322c1008c8500d207ec64380a9192e081464180551922169486786c10d7a3f3c38089a107820f0c12f8c8f192a31ec1838976819b02a464b800d019a13e427e8c8303fa321464883c50b3a034c640804102d6009417a82ff060e033c6468c8f06b61c52069c0a9192e033427c8c910b3a0f1427e8c8303fa321409f8c7f019e0d6c64984af07ca1c6c32581f71362321a067c64100c503360668c83019e07dc64340cf819a320c09f8c7f0406322c1738c91078a02a464b859f041615dc64885af0f0a1e0c3f940cd8152325c09f8c7f019a32540698c8b023e321c2cf80cf219d047e0668c95079607d409c40d3879602a44c28c96819b02a464b813f18fe0334643859f019e433c64589871309033e02a800d0d821af47e781dd034618ec647815f19020c1c0208024819b07d464281f91916033412a825f191203ac63d40cda0821aac86186a717ce003406780d3070e033416d40d3a082)) (q (ReplayFast.packedGroup 6 0x1f40a982c7058603342688285047e1b1c37082db12510336319803c80bb00f402e807d0c5a18cc4bd407d80ba00f40a982c705860afc30e80dd00fa253412d828312de1efc47f81050206420c06686cf091212d2081c0ad08b20602066c48111fe087c3df896f020a096c141908302561b1c37082eb054501f606e803d02a60b1c1618067102e088412d82830f52222408288b90dca1b2c11f881f015a116443a406781ba0afc41b405d83ae077406d81d300ba043c0a982c713260414521405d83ae186c116806700ba14747b240678c3a12ec0eb861b08b2138c0a285b103f203bc386405d8206075c30d82350b5a081c033861b03ae16c40a285ad0aee187425d80ad045a0afc0a982c70bea07a408d84810b36043c01e81c905021c340798239059e033403e82010202094c2068d531bda01746f04253945628745058a270986103a11cce0d1c1230b41178df4846b085c0eb41038c3a12ec11682bf02a60b1c0eb811b0392040c68981451a16085c687859b0c3616b4683822f180e03cc1038276845f1954410422d83ae186c10b821b840a16b20f4c61d096504be09784f083af074c059410f83a6075a06ec62d00790326010801d019103562e985d101ba02aa066c2c701b60afc0a9811b0c3606f406a8f7d0722043c2ac859700fa081c066407d9efa0c1c18a807d0459077630d82170b2a16b20ebc2bf110600f20c6c0db01ee23cc01f80c8807b086c0ee81d70c22187401e818d09c60f2c0f487fe8437184415f803d03ae077410d861d058e054c0c68459015a138c1e581c9047e1b1c37084f3046a1f5c11789d4846b08fc36786930c4e1f644eb8fa9029e12ea10dc21b043a087c28a893a845f27e40828f510d1607a628a82ff0459077601e861d031a02cc271861b08c2085c2d841d78586187401e8777031b1164335825a807b187401e84b2830f03a425a4163820a207c7c78330825f09740c684f6815f061c193403d8902054c16382c3057e187425d814f007a02bc0eb828304b609ca057c2bf007a187425d814f0902054c16382c30c36072431381dd04b60a0c07780e901e602bc3e08901130626040d480b107da1b1c3678f950d261c9c229812f08260df403683a51ec225fa057c1c905860b1c0a980670c3a12ec0a781dd04b60a0c15f82df023612042518421015e1e6a0a1c8db125102be0a1869f1386242c22481e9020a1cbc0578e0d185a195c0b14143845e23e44a980b1028508be11082d303d210240588733121907a66848d2f19e6302449c836b089a1a0a0eecf550fae24544ea89c912be0414198823920e906a649d88f5120100f630e84bb029e054c15f8481058e0b0c0e481d3007a0a0c0d4862703af1f644c8891713ae09840a141a99eaa1f5c48a89d50dc6050e082812a821f17442e984cf09ae02ac1a9802500fb01f41998f5881ab15742ad85d3019b0814339403d8c3a00f425d4067857e072406681d300ce13cc16381530c3a12ec06681d300ce0b0c0f480d505060a2c31381dd122a275437182f280cf03340e9861b00ce075c100810e80cf187425d80cd03a6019c15f8153058e07a408180d5028606a410b80b28353187425d80f30236036c12881a9040e08bc11a829d1a4236143768c50846b356461a8fe71bcd08be7078d311b521bb462f41a983a6186c08741438c3608140fb810f8b5a02ca06ac61d097603340f4803d8206036c01e80f880c30354101827c807b00f400e834900c500f606d8143021e018401e8353035209dc0fc837883d3036c1e5845909c603bc0f44067819a036c30e84bb00ce03bc08183cb09c607a617f8143845a0b5a081c0ef058e0b0c08181f903fe080c387822f10de1bac0f4410381de036c16382c30c2e1844266870d0e8607f443786eb03ee07a2033c0cd03a6054c15f861d09760b1c08d82c308b2019c11a848f0c4e2414058899480cf036c2108d1119f634fc0338939204e3db4081820702860f146a4410381b633ec0298d310206303c0798d2b0e1a0b840fb8d268207195c41086c31a6e35240508d4706da437a066c61d097612cc24082bf02a60b1c08d84210586185c30881c905be094c143876104b603bc07480f308b2033408182751a22303c67d8d3f00ce014449c90271eda1b0c32b8d491042142c0a28d3684eb18b411ac9070f9202c44cb41038842040c3168181059a383c7868da918be24e40158f6d0cae016c410835b1e0210a40a282ff0a663dac1a2801b0469060647f87bf0162259a081cd111a62060416782cd020a25ba066c11b02060a2c06687b911f2254c4a880b105e503361698e0f1e1a317c6d4862912723db432b88211e02051435987d5019a1f9a081c11b13021f0448089830162344467d8d3f04ea040c0f6428785be187425d84b30902046c143888309e73d543138990850f0a1c27982cd0c66383c16dc62d05b513ce143814f09e625bc47f87bf020a383c702812b01de02c422c879689e7189c16787bd12da04147074287850e2584313895e850f0a1c077845905160b4c31386e31a610a2e4eb89171396098417942879c0a3b9c0c082d3020a275a129c153058e0b0c15f81c90506096c12984f30a12041414587b90f660a1c3eb428b851618cc14287b685171ec414587bc8a13142429788f70516252a297c633050a2412284c93b1202) (ReplayFast.packedGroup 6 0xdd40b58041006206a200bc37502d6010409d801701c603ac01f81a902b2028c111824511d60d3c06f403f81d6038c0b580410e06035c428825d007d005e09d837502d608d400b81f70e0607f41018205015e179405580ed01e2133448982c5068e042c6e48dcd1b4235a40738d9a8217042c6d58d871ab605cc14e8989131a15fc4c8410b8a3e042c03e819b03ba36542fd8d8a8337083c33485fb1abd02ae09d80170e0605ac102820303ee08d41ba804110a2042c07b80f30526244c2e8841d03a6075c0b980ab19e233cc1738ce882e7359c6d582e71b3102ae02b8375027608d400b816b03ee1c0c02088510216080c07b82931226174420e820501e6074c0eb8173032215c409780ab0996172c13881fd1116077c2cf88710336103422e8d608337066c29a41df9b2a363c20683b91b260e142ce81e9145107762cf884a83af211c42585791091074e6e48db31ad236b46cd8cff05ce103441e41898c5e27ac53189ad212e24c207bc4cd007f0624489401782760dd40b580410352005c07980ed006305641a58226802f05ac1ba813b0352080c11681f700820d340eb81fd0e42145c11a888b00ae1464289834b002e089c3c481cd007e128407b84b9052e074c01881dd03be14d46ca82e7044108b62f9822c846b04ec118c20503ee16ba116c223052609ea110cdbf1b9236a46e38d950b4618944fb420f841e0b8c1738d8a841f36741768d8c83d335fc6cd854d1b21073630481cc83bf129438587970f2a10dc52b41dd9b8a36fc6ab8db11b0633e4312840d053a265a0ebc3fd11c507362eb8405039900c624c8dc71b82365c0188dca83a7369c6c68da9006236b20e6c403004906a60208197098e244a00bc34b0f120d2c00b802482eb13b40ba8ca1074e36d20acc159049a186c19c419d8b4a0b9c42540af82d6080c0fe80410e4202bc0c8419b85ce36a2035c06900d63a8a0c6c4b9089612820acc16b0336065c161824c81fb1eec2f2870281cf17ec176884c816f22ac402820d1099021676a8ed90bf601f203bceb71df63be4018c5a300bd004e02980fd1d510026101801301da002472540139e2a1bdc6a580b701e6392c14983df008207f40fb80630e063ab4771864905ce021467281290062073403b400982d61d8c77d8f1505c60f7c26d858706b60dd479f8f2702163d140fe84af1d5a0564034869b0d2e1bf40718dcd04ae246c001800900261c0419083c1073e269479b40b79e2a3bec0738e4b05c61bdc11b83df09b6352c2c3835b06ea3cfc7938f45007212bc20681590d3619dc37e80b700260c8a073cefb0dee08dc073858701da37346a58f45011e154c33d8fdf016e0dd479341899f4e186c27840af82d6010415f87210ee6065c01084cb0ae202bc03141878d6606220c0c46d07fe096c2f78497030e10c20b1c6eb102613d20a9c3b103b50546173820e829f0b645274115822a1014055413b86ee0672099c35f09f504b61e0813b0d5104ae72b8cb5039a396a081c5dd0fc1037612c84fe80df1db467187ab11ce1f940378a10819b033472284a50f5500fe01f8958819b129c3d5405980b2205a04ec2df0ed61d9a044c619212501f616a826a80eb11dc01e4071863e0f44099406780e20d1c3ed841a807b0eec34683b4806b0b1c01e80cd00ce00d42d5803d019a054c01a806700fa0b0c15f8075134e15d430e8089013a02b40c0409d9472041484186c70d9e1b843498f5105d63ea2044ca39020a02c440f86c70d9e1b84349815080eb18e4033403580ce18e40a9803d058e0afc161812b00ce01f40e488810c22185c30e803310621e7c435810508420fb40588439103e1b1c3678f950dc21a4c39381df08aa10040968413078e0e9401a807509261cf432e4067807a210c0a98841031a019c30886170c3a0afc161812b006600f442f406780fa033401e82c705860afc0e4808909c218740588f9b0e3e1ca47ca8695013a019c7aa409d820a3ea42558818811318d403e803d058e0afc21f809d0bde096c2ff828301ba02244be85431319037622f85430fa902260828163103e129c04486c6813b101c03e80cd007a054c16382c303923d543eb810501ba077440c87350e761b2c34a842f06620a0c0a7809c81bb03340e48f5500fa0b1c3eb8105080e0b0c37181d71ea200f415f868b1331019e0e984390f82019c0d4837f1f3501f601e82c300fa209c161807d007a20ba019c76103a617bc35b8303006501f601e815305860b1c15f807d0206037431c87b481bb0b0c16382bf02a601f4081803d01ba18e448140dd85860b1c15f815300fa040c01e810501b9062614682fb03d1040e48687b3020a240203ec03d02a60b0c03e880f0f26040c486407d80fa0a3401e8153058604ac15f861d05f607a44938221121e240c0c48922844318e44868909121610fc11841e98d6e078419483528313247c1f684550e761ba40c481d311f9077632f89f883af1b9437387230d261ce47cd8331094e2062095c12b031b00f44a441518802054452b4181853e2882095c03d021f1acc3d24103890e245a06ec6391245027606d80f7031a02743bc40cd807a253a03ec03d058621a2033c0ad0f822404058829f130101763e884410f9900f616382c3007a01f402e8633015a11643ba862d145e02c43f6405d80ba00f403382cd0442)))) (q (q (q (ReplayFast.packedGroup 6 0x1d6c3ae41a98c72213a098c46d035212e4098876683bf20e4316885c831b00640c641dd8e5a10720ebca230cc228da0e9ca23146217da0e6c8df01621eb204dc341013507160e281c7915a18b442541c58c5206ae31b884e802718e4009419587d610d4258408989aa0d4a040c4770356022448883b7032a020204ac38d0047008c49b4085865e042a03ec393012a02142e8807c82d700d41644031827a052a00bc017006100ce2ec803280ab181c02a4163890a139a085c31702d5026e08582ef062e0c0404d409f813e058a03cc0b100f223d20dbc2a5147903e606f80f8812f411404b4195803a0d62068c0d1112210cc43e4077832a01da0d5c911076906860d0879912a906a60538766834f10d43ef41a19352278c1668970833327b43168a64832b06540cc8a24833b288c187419b8f2e1a7c16782d1127d066618c831d1425065618d831d141106463038684815f138c17f80ae82e305c44534189832206241b7836306d2318a039c94300e634ca0c8c18903220d941ae8c748323319c1b58f1e831b00841a24189831206341af836118f1063663983671e7100561cd8015104a3f0a0c5c5610b5106267918f1b06da3192026c04d0689060e10a90e707b500a60158029000105ce6268c690a9a31820b8c8630702221a0b5c3cf02b71afc301415985be00520a8c43d0979053e29f81a6829707c40fa81f2828f07dc10d41338612106203dc60b00f5021615f8084802f150400b412f8c1622d2096cf1b1d8e168c792409b872e026a092c42304c90456119811481fb03f40f5410d81620eba085c09b05dd040e2b98102820f0f9c14f408b8116251a068c41101a103fe1fe83e70a59037606e801481fb20940f740f7804600740ca409b87f211bc1fa809b08d103b62ee85d70c1e106a06ec149011503563be827881a3219c21d886a819b184c2d840758ad601d205fc47b017e106c20c832907cd02fe23d83fb07fa0f9c19e841e8173186425d40b78a3a15ac7b240af87960d0c27140ab857e2232023c1ef1ed2011c0cb40a982ee071a052c3f30485028e05180a507460e8466540a59dd60e9c666406b80d6199c1d083a717fd028e6678eef074a3bb2046c47d212501be1f585e7097e131202ac5db00de171c02a406f872613240a381c511f601bc7c482ab067e0cac0ad406f91f60e4c2b082b100dd02160e185f9012901f603e82b111f501f62b2839300df081c2ad40558ac601ec264806f00aa029203dc2c10c89015602a833f038a0a9c0e640779402115c502406f88e21a12035c1a117f901a60db80dd123235ba032c5ff0b8e14b2030d0130ca2016a02fc9f3047d01762a285ed0c01014e2b680a8806315042ff40178b8a171c13f401380f6203a005c00b092a1b6c44b400b915614a442d40098082018c09d801301e203b400b80cb00a60dd41ad816b01fa01ac0fb870303fa080c10280af00c2133448980c5017202fc12388e1022e08c4488855f031a127c004903d0332062c1cf851f001600c43d580cd00be028c79e403180fa18bc0a7400b9e7e3cdc7258f47095204b2004c01301e201ac3818017019605ac03083750406133448980b9015e02fc08b824711c22444076818d093e11ac10281fd0abe08c4020802505ea03140fb80fd06b6019402e8009006202ac00580b70bf619a479a8f4321ea3882005cee919a23a64703800b1c7100c601880691d6223742ce814e80d301f404285fb078a16747668e910e2a3b1a004c017002603b407880fd00d605ac0fb8203040a0dd438180cb099a244c06280bf048e238405c80af022e08c40fe89110abe01840c6806500ba0edc24f80090c6201bc02f8107094a0b64447405d8196014c0e4818b0a3e0234318807d00ee0efc75f8edb1c6201a4171805c81573b047008eb91c6605c4664403180fa00c42cf81dd10e210dc334408d9e2a3bec7258e2302e23392035c041002605ac1ba81a901723faa034ce31198e04946ff403190fe052c805401380621c0c020816b10a2035c0094039857e0aca009c01300621c0c020816b10a2080c00b80cb06ea222c0854013802605ac018820503fa1c0c02088511182136c128820303ee005c065837506b605ec21088e5032207242b89071015e179407b8913025e08c414180f301aa3d7c04680ff1336034433d868117ce1bec325806b015600e40868e951da601a41e081aa80733c846a28f2f0072103417b8322821b169410840ab9e7e392c78a8ee3095e0542035c07d00d602ac80585a31e5a3a9c1e4887881cf1d4428140ab9d263b5c7688ec90a9a060a035c1890a4a402a009c0e7015600c4381804102d6214447281910ae2108410281fd118209440fb801701960dd48388913025e08c406a8f5f011a266c068806b204e004c0868ed5078a0f72009cf39078a004a086c59f201502ae0188703008205ac42888e5032215c4210820503fa230412881f7002e0dd476e8f251a921ebc341871d20e20d24489812f1e8a3cec05580d502660e1479a40e782d600c4381804110a2080c00b80cb06ea222c073810b81ee0a4c48985cb1191039e0b580310e06010442880d78a8214fc05940ab9e76352475589691e85028e2d781071dc239247a3819d1e2500c6018816b06ea04ec0d481f7040a0a5c086403f85a62632018c0410062141445b80b28063) (ReplayFast.packedGroup 6 0x35455e40f580b2176c02786150bba184c07a86b10a4e0ed40b48bca81eb01640ef836106d601642938bcc80ef01640ef807717c22b241cc8aa30a4e03d203bc05903be176c2ec85df144613045598b550732120a036c1f50c2a0164027861300da176c2ee807701ab0a24185407780da016402786150c26035414480590bb617642ee8a2300ed03565a881cf16e901660fb8058816718cc260405982060d6c02786150bb616ec2e085d90bba177c0fc80b303260164128827901aa0a0425d80e503b201860688060820703e40fc81f70b82185c2ec85df01fe0a645d081f5056608b207fc5bb0b82448a030cb6900c22d5a059c217114901662ef85d90532074c2ed8193169a12dc02c81f9008a0b445d0404f8bb2013c05940f98bb2177c0e940f586c22f3a027c0f5042e176c2ec85df03260a640e9804f169903d60fb85c103f219ca06cc4f90a89033e0d48892812f025c378409f8bb6027a023c0470711031602381ae816b011c32140a3808e1dc2034c8ad00d2201a01fc03f13ed027617880c50b8e172420d861d07b1026e18a829081070a5c30240478f0218b43c340338a863d92018c0f9106500963058158803f011c0f54015806a040c00a80cf03c100661e083e4802b0fdc19b81b51f3e020c00c86b70c32075c01a82b7062e3df405d88e3002a1774511801f0bde044404a8030803f074c14c80a2803306d41928019006611bc00f841707ee0cdc01280d901ea00cc23a8f9f02b9007e2b384d7003d00ce0a38018803f07040a740198032007c19283f7066e00d404d809d037e00ca04ec0c5026900ce04e811907ee0d347cf81b50136006419b8015006a17740bb80b50c3215b401980b2813b11647cf81b5003200d401883730ada088a04dc325020e00647cf80350c32054c0a54019803e0c9419a83f7066e3e7c01a85dd01361dcc15a816d013a0d3407f8019023317bc4a4409b802a007c192833507ee0cdc2ee809b1ed20d3426c8139032d026e7cf809b0232036405d811b0eb103d61ba80f4823317bc0da8f9f01360e6c0eb801f064a0fdc19b8025030a288c1c581d3053205c477240ed804a1dac15c409d8232009200fc0ed06ea06d41fb8337134a0c9400a81d7006a177409e801f03fa0e7404e413d87ee0cdc7cf80ff07ce009406c815d01e903b60da8f9f03f2076c1bc4015836a00d41fb86070c1a170c2e585cf0c12183c07686b707363e7c00a813d029207ca00ac6070c120e6c00a814986ea05220a7c3950ab9051e01a85dd0bd5046608c816e82830d441ac853b0ed104fe2cf81c6825f058c0c741158a16143c104411386aa0622073c5e901cd006600f80191f1a04ba063c0c7123903e684187ce80bb017430240c7803e02fc0c640938c6e071a044c629038d02062b381ee80fb133c044407b83ae16da03ac307227e1dba00ac609002901ae295815080c300b4030866e80d30834427405588ee092201ec1bb148100e602a84710c1200f401c856b00f6064c29e8f6480ab15ac01c803d00d21824238807b032601547db807500d60e140aa406b807200f42b580690c1211c403d8193092209a47db815706a101a6238860902260b04063403d88e200f41d5803900fa00f40a783d7062900f601e856b028d016640487f102fa208a01ec039007a1824238856b00f6013e25b862d008b016444d403d8ad63d942388045017a0dcc23886090ad601ec1198239007a0e3c0aa8385061a08d402784ef0cc208ac2a382f903f216b2027c04508e215ac05e806b0ad616b40fc856b08e2011405e8609046608e401e807b02aa0e3c1c282bb041e0ccc2e4856b0b5211c405e8141009e0a0c30081d2809f15ac02780691ba6398c7298e651ada024c1e28878809f0a6429b8442808b15ac2388609046608e401e807b02aa0e3c1c282350072013c02285b9003225aa027c03d0ad611c43048233047201ec0aa838f070a0b742774045807215ac1198239009e40f401e84710c1201ec0aa80451f8207ec08a80f5207a0e3c1c2815d02ae03e414c813f0d61011601c856b046608e4027903d007a0eb4238860900f605541c783850b5a081c10780450b2a03d40ae8157010108e62b583930b26156a027c113009e08d630b85c11ee908ce2b5867c818f187c2e0876680f7177c329403d88e200e42b580c700f600f2118c4c10c6612da0ecca6f0f4e2a6a063c5bf09a600e4238807d8ad600f201cc56b057e085c01c87dd03d500e603e856b08e20afc304861f0072076433a4039842e17042b5899f007101f603e82bf0ad611c430484630c3e0afc2e08f810c7901f603e84710c120afc2b589f508c901f603e80c702a90886110900a845b288c1c5422780921dfa111c7610165028e0518862844315fc2bd889c836f1034439417583a206da07ecae915ce187a043c7eb126901ce1858188805312cc014861900d707ec05085b0805312e4259847912f211b430e8619144600a410b80fc80533df41ad808703f616c42a1837703a626fc05180ef00e6074c03580a301d20a64014817504a219440478ff3205103f610080fc842b1084227849a839b073445842118c1640340ac415b82b6043a009c013096d056e1fc815a805300a402d420f8ed60aea0ddc5690375068e0b086b90345080e2f685330bfd07f621584291ed107be0de81f083d3)) (q (ReplayFast.packedGroup 6 0x2fac0278b99027e2fa2004c003004e00dc07880eb01e600242dd85c1040e0a040164037809600e451180030bb2177401b805706ee0dd40db8bce80af00dc01c800306ee2fa201bc04b0072288c001837500ae00dc28e804f0c2616c42ec85dd081a01645168b4b0b4a2d5201bc0370842147402786130b62288c2ec85dd0bbe2e3c5e585a501a211fc04340598bb617642ee840d09ba289202bc51d009e184c2d885db0bb22e645ab8bdd179a169426e8a5a809700e400183770072288c01380030c2a176c30b85d90c2603c456980fd113213741ba8adc8073000c02786170c26012c01c839903e5012e2c380028073000c1cc8003004e03c401c81df1446185430b85d90bba0534025805700b22cb45598b570252069c01b40599446176c2ec85df0981015e0278ad315b20744000404b83be000c2ed85d90bba177c47488df039a0c743ce8adc8073009c0798002805b000c01380eb0bb2177c3c6402781f2009a014c0030bb617743ce40278006176c2ee8bab0052077c013835f0f3a2e92013c029004e176c2ec8549176500a6001802906ee2eca014c04f17122eac2d280270bb20242013cbab009e03345d7800301420ddc5d2802186ba077a00cc04f0c2616b2001c8a5009e184c2d6820500062a6c54b804f0c2a17042ec85dd003229e425d84af0042256c3f186730765008602788a50c26267a00cc8a5009e184c2d6820701fe000c3f1400f809e0334452400380ae0d6c452859b009e184c06685ad06e6000c5e68b99005e003c5ab805b0cb2192c4d8820116fd003e0278b99114a015c1ad859b0bb6177c0c981c911dd000e00c842100ae013c45280cd06e6184c2d685db0c2e17742ef80370006003c013802f005a072c56e81930e0a00a4375400f80060064210803700ae013c45280cd06e6184c2d685db0c2e17742ef80390ca23fcc00781930e0a072402c80210dd600a402581ca805301fc2c989a4804322942cd804f15b208bc570400f914a013c30985ad0bb6185c2ec85df001e08040f58230801f000c00c8421006e015c02788a5019a0dcc01080290c2a2b4c57889391626153c231800f017900e614780568007006421088a5009e015c06683730042018402b835b00721c5c831800300b5018602788a50c26086a01cc057114a0d6c2cd85db0bbe00e40c981c900060164477805706b622942cd804f172a0f845c8405980ae0d6c452859b009e0162001c003005e2f2c5e381ed15fd01664778b8e807300b402c803900d6015c1ad805b0cb2192c3289013114a166c5808b5316c626c43508b7903fe2eda02cc05706b622942cd8bcb178e0f0425683e48033015c02788a5019a0dcc29c86130b5a00841ad85db0bb217742ef8933040a2444011802d00b6196c38e805901a2013c02b835b005a016c32d871d114a184c2d6859b094601840358019179501ae02b835b00b6196c38e88a50b36176c2ec85df00720f845aa88ef03060724059406196022d8c87b8207176d016602b835b114a166c5e68bdd07c22f4a010c02900ae0d6c452804f0bb617642ee86130bbe10b406685ad12660814011802101be09440308521040e03fa02bc8a503be015c02c804f0c2603342d680a10f41016602b81df114a013c30980cd0b5a2a5c1ae80a1151d015e54d804f0bb6177402b8b99179a0c2c29382ff073e2b14157817516ad015e40881de805300a402c80db00ae14c202cc5bb12c500e6452859b009e2e5454280d3172100a602b88a500b2013c066851d0bb21774035806d005221cc0cc84bf05d2218c2ec806b033222bc5f285e70bba176443983eb0bbe205402786130b5a15dc066851d09162ddc443821f007220d2014c04f019a177c2ed806b0c2616b42ec85470052253a036c5db0bb20672035c04f0c2616b4066851d0bb617642c8853903be06742ec85dd00d621cc0ca88a680d71774313887500d622a202cc5d9125e21f202bc6150b7617642ee85bf0966015c065843101a1015e02b861509662c1402c87a715c101662ec85df01ca074c5d540578c2a12cc02b8a9f00b21c6434e806c80af015c1b5807310da0162039cb090c2a12cc2e085d90bba177c0e98bb1053203a4136826f0ce61dec1d94057809e17642ef805717362c240e98bb1053203a41368b4105ce2efa036c5dd094a217c2ec85df0aea20cc5398a8901d2039453c8a6f016226ca02cc4a5078622942cd85db0bba0f941f1835b06d60d741cf885280af177c30a84b3094a17642ba804f00ae29cc54480e914f2256c13687e280af129445283c30b360dac084403b8c5a20f2016c02d151e00ec53e404f809e01b402c85db0bb2002c10b8fba809f015c02c804f00e60d4444a8aa280e7015c0368059009e176c2ec85dd0bbe152410b819300e629f4260851b153501ce02c804f00c600741a84057809e016435886150c26015c03b828880af035402c805703be176c2ee807281ab013c02c86b10c2a176c2ec85dd0c26177c2a48547042e06c40c980f505120c2c06a8231131d0356036805903be013c2ed85d90bba233446b88d311aa01ac467406d8bb6177c0e4819300d900b6017802d16a101de29383b480db01b40e4805903be01dc06a816707322af4560835d158903560e4806d01aa176c2ec85df046229f206ac05903be013c30a85db0bba184c07a8ac106c2) (ReplayFast.packedGroup 6 0x31dc06a8f3a80130b040148009026e36c40358215012502561de809e81270a6c09082c1091a00a409b8e1080bb0b7c02e8f1b1dfe066c06581a080bb0b7c02e8f0d01aa317202ec19b001e105200bc01700ba06e200fc045002d006600f801b0126025400c409380920222046c06700260d6411d8132803f007c000406b80d63c72041c203148102060ad8a4080f70774520406580ca290203bc28d148101ce3598a4080e33e4452040698bfa2902031c5ed148101262a18a40808314cc52040398a76290201ac5371481007e078802c803b17fc520401994821d841bd400d852a2902000ca41000200342a181c4801b29040e280010d6634fc0168019001a108424f8d4106f610940758cf8803329040e2800d08420004016898b06f603cc05c8f64801b2904000800d051a20fc008c62d003500360e38791008a21dc31480188003003400080691a86059c01c8c0c8003003400f8a4100d2350c2878d1d0a6614dc27c800d02ce303417f8345055e0c2c0248d19073e00040d1863b1a4a1a9c10c905503921d92006ca411a7e34d406a8c0d073200340dd86b3062a00dc1db8168801b34fc69a80d5181a018c0068d2500d2350c69f8d3501aa30341cc80010276347400e80410cf234646a281a3038e15fc00d400d948234d401680691a8634fc06a8c0d073204ec68e85870e0e03ac0fd801d19f235141a98537043207e4697835109f2108401a8081001a0e5c00883c91a7101a60348d350a3a0114870406981a234fa022c761148100e669f80d5028a34d2019c4471481009e52080a900e6106419280130281007e00990e0802b064c0228069043200540c9804500d2086472e401b819e006600f889b00362194042881708fe006200fca410106213a00dca41003e006c0d581c70d660c54080401f909e007c520884f0066024a00fc56b0125006e5208661010a0c4400d847f003d006e5208311010a205c330882b00f6004c013808d067621fc0638fb90f52226c01c812f100e002c41b82df03d201c4056801b08b501c652080130a5a037c1f48105016602640a18e0f084a354200dc027017e006c031810b14821b343a5884f062200e433288a30c6e1acc0e340398026147400b401994821ea411b807b0032027443a831f0162007c08685f10b6a17fc28e80708033290411b801910ea0c7c330801e8033290423a801310fe213c31b81c700321acc45186611482179c25f884f046e01ec415821d060a201c01c856d03d200cc03a84df0f4601dc3a2409d9482213c330882b0c6e071c00c86b311460c14403856d006600da04ac98b1481022e01d8874810b290414b802c810706ec049406f89d2027a035cf1708a23842016ca41005a178c0e2402d9482096c016860080bb020c52040539482020c52081d700a60a5c042405394820af411282971f46092c02984eb00d6290415e822507b2182c0988a3e80a7290415e822507b2022c0988a410c160af414b805d04b60894125805300dd022e52082bd044a0a5c1258fa300d5021611487d301c60384379406f81ee0502035c15d0b0e03ea033c06f00ce18647b240679482019c2a1806e80cf11d43d280579482004c3598356806f004c1ab402d8bda0d5a00bca410bfe17b404240139482004c3b082b706e6004c15b85a70026116408740159cb6033461f401383ae004c00b84750422005200bc3f70bde044404580bb01860fdc06085ef069e03f42188017014e019c01b86b6802f0fdc2f780fd0862005c04e801301160d3c1f380bb01860f3401a80f903ae03b416f878900ae00b403580bd012a02a44d286b70ae60e1c0f84095817a02a404a408b81f2005c2f785108027004c10c811308ea061a009c5ef0bfe022c0838012811702bc1fb85ef0211004e12d801701f20fdc06081870a8a1adc05780bb018617bc07281e108620d3c0098037075a045c04a4013802e03e404e83f7030e15141a780af0bde0f9c35b80a10a0e078428e819303ae022c01681e5002603fc08187fa815f03e400b825b015e03bc414411387ee17bc10c8111830e04264a080a901ca02f4218410781e2096a081c445019a04aa07fc7fd0fea1fc43f78241100103e6146876106e6138c3d240178406005c07c86b7065a0d4a07ec0e504b503e60dd806f88ea1e92030c061001e01ba07ac62d107d037e03980a90835036e1b881de81ab0d940ef40d38626077a068c36303bd03361b581de819710fc0ef40bd889e1272059c44f023900262398008815311bc0044095893e0ab424e40578e0a015a048c78b1135007e43a882b003e205a043c98903ce25fa042c11303bd01fe02d835280ef1b4c09240758a46077a039c3f9001101b62b384cf037a1fa42cb820880d7159c3f481ea80c310d40ef401f846e01ec3d4807907da0fac004818110fd000e001801e80b7000c0914059800601d202bc00301290156001850c809f000c0c8404b800602a2021c00302f100e600182a8806f000c233402d800605da014c0030c3d009e042802707061e92013c08512910066188810a801f0c740ef400b80060152004c8890c5a2102001c00900060ddc007400983be0064004804f0bb6176430985ad0052010c0058bcf06ba2f8200cc5db0bb2009c00c802d00162fa2016c019004e010a00cc0090031009e004804f0c2616b400183770012))) (q (q (ReplayFast.packedGroup 5 0xc44ee4039804616142bf8577006a21ec3fa4035859627bc46180ab007d004e25f801300ce20fc01a84e50622106420f83e9015a090c363899c806b1d143a780a50da2037c056899c8047007410e85e1004605f436686c70e961b4c1e984fd0c460022001c5610c0e084c15f81c30ba2171410b800280631a640fc80aa803b15fc3168845007a071a002c00500ce106c2e383730039005e00b8030805f005c03c402d802e116a015c017047900a600b805e804b06e40164023802e063a010c01704cd007e00b9082802b005c83f400d80d200b2005c017047d002600b8262800f005c1324001805a03bc0008067004900060168009006600e40798041006a13e4185850b0a1e003400a80070002002c10c81f903ea072403689a5003e31646268173012e097c0748c1c803f03347908e9d1e2e1534824400b98a6033476240079cfe03346224001805a0034019803901e60104004830b006a142c0008c6318d2168c0e3400581de00b2000c02d002a0034019803901e60104004830b0016018c27c80cd0002021401583db0aa219440748f6d202636c4463863b034a43dc78e8e6b1dfe00140118055000e0d4200ac0330072010400480350a16007c0168033006a00e4079800900820c2c285800d1e4a143c7408f1b18ca01441e2820b043207e409381c900da05944d28f190a9a093a006c033008200e4004816880171ab433f80210cd900260168033007203cc020802f001217342e786ad0cfe008402c866d044e0372004c085005a00ec00580330072018c00484770966003416f805b06a205ac214804f005223642b9804b0229002e004802d006600e402980f3008200d40058089002900ee019803508fe1e92017c02d00ce03bc012c0810835007e18581c702d204b200cc01f002643840168019003e003400986b1004a01a403384190baa010a00fc0190072023200cc02d00ce1e943358064802f0a0c01640058baa10a40214001800200b4042801901e219fc00b802f0076007c0348005019201bc026403b800200b407780b9075100be23f83a8802f00b400080ef00ce12ec1d4400980e61e92002c02d00020064078808500360024006847f0216005c0648353008201cc002400980360064042802d000203c400680e5003e01ac0028073006e00ec02e8009001e0242004c3150cfe00240648352800b00b40788545038e13e4285850f005e318c7908e7f0b06028c0028046805f071c01680f1005e312463b8583014600b40af816103aa310a017c0d5005e3cec2c1804680d7006c01680f1003e01a4072800d010a19fc01e8083006e0c5404a83bd00fe095400485990442) (ReplayFast.packedGroup 4 0x13e42bb874903162572001c0850c5a202c3168005003a136c2bf84f9004e151410e85e1003a12fc00590f30daa00842bf8005004e078c37282430d8e1be401184db046e09442c2857710921fd400185610eb620b400480070542005400f819f011e06b40d9817f0ab61ad41be80b501a60bf2005c005003a08741f48017107a019c20d8419015a0c44012874f0da2002a00bc005004600742c2857f0aee005a012c51d0cc9005e28e84bf043a178427c802501ce140c3a287550c9e002416582d3006a005c02483530d4a2122012c4bf004e003c1f783f10a3a00ac0bf80c50ca2137c3a6874f0dfe1c9c368802908120092013c049038d001631684f9008a00140098356800b18b400e800509fa009c2f0821d008a20fc39584bf04861b1c01680ad0f460c443108427081a01ec41e402b823e00aa013c62d000a13f400e85e1043a12fc87983e90d9200b40568027107a14b439b40278d9208742f084bf21e600b4205840905c900965ac80da800b18b400e821d04a20014013883d00c220fc11b8024804f001427c8036802f13e40f38087137a02ac45e4013907e0fcc1f5802710790016011801d097e08742c285e10aee00e400486d50d9243cc1f48005107a0fac022883e800b08dc03380130832106c0bd862b000a02b425d8017117e)) (q (ReplayFast.packedGroup 3 0x1e2a000c0010036000c31680068007006c0048005038a01dc001800b001a0fac07a400d805e18b43cd847f0e6d002e18f862d016e20ea001c4bf0016000c2f4821d16ed002e03b862d00250026004801b0016011407a400b80ea003c00d800b0e8e0092005c0030bd212fc3a985008013001410e8060800b0044405400181160004019808c8003003400080710031000602b80050a8a00041ea87a4800b00f400c400383ae0014001857f001215dc27c857f0b0a000c00281d70016036400a862d0e91005618a856100fa155a005c03d01ae026c4ba4009809218b44ae40058c5a0012003c1d7103500160eb80030afe) (ReplayFast.packedGroup 0 0x10a00440e28073108e00040e2801b007a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27293 : (runProg 6 (evenMask 217) (s27293,get4 s27293 0) p27293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h15 h20 h23 h64 h76 h84 h87 h96 h99 h104 h108 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27293 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5069 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5670,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u121 Z2125 121),(R Z6726 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3120 u108 108) u128 128),Z7352,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5165 u20 20) u84 84),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1393,Z5980,Z1393,Z1393⟩,⟨Z2401,Z6887,Z2401,Z2401⟩,⟨Z3428,(R Z7608 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z605,(R Z5327 u96 96),Z605,Z605⟩,⟨(R u65 Z1692 65),Z6210,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2634 u35 35),Z7054,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3661,(R Z7772 u108 108),Z3661,Z3661⟩⟩,⟨⟨(R Z885 u20 20),(R Z5511 u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1879,(R Z6480 u108 108),Z1879,Z1879⟩,⟨Z2831,Z7232,Z2831,Z2831⟩,(R (R (R Z4139 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5094 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1248 57),Z5772,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,(R Z6759 u104 104),Z2189,Z2189⟩,⟨(R u64 Z3219 64),(R Z7394 u108 108),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5185 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6020,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6911,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3489,(R Z7673 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z652,Z5380,Z652,Z652⟩,⟨Z1735,Z6264,Z1735,Z1735⟩,⟨Z2668,(R Z7114 u108 108),Z2668,Z2668⟩,⟨Z3708,(R Z7811 u104 104),Z3708,Z3708⟩⟩,⟨⟨(R (R Z938 u20 20) u23 23),Z5563,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1925,Z6534,Z1925,Z1925⟩,⟨(R u64 Z2887 64),Z7256,(R u64 Z2887 64),(R u64 Z2887 64)⟩,(R (R Z4915 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5119 u20 20) u84 84) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5834 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2254,Z6800,Z2254,Z2254⟩,⟨Z3320,(R Z7475 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z479 76),(R Z5243 u96 96),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u126 Z1536 126),(R Z6082 u104 104),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2512 57),(R Z6978 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3547,Z7704,Z3547,Z3547⟩⟩,⟨⟨Z696,Z5423,Z696,Z696⟩,⟨Z1759,Z6338,Z1759,Z1759⟩,⟨Z2706,(R Z7164 u104 104),Z2706,Z2706⟩,⟨Z3756,(R Z7849 u108 108),Z3756,Z3756⟩⟩,⟨⟨Z1056,(R (R Z5607 u96 96) u127 127),Z1056,Z1056⟩,⟨(R u7 Z1981 7),Z6592,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),(R Z7284 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4966 u96 96)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5142 u20 20) u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1361,Z5866,Z1361,Z1361⟩,⟨Z2334,Z6857,Z2334,Z2334⟩,⟨Z3375,Z7525,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z573 76),Z5292,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1611,(R Z6150 u104 104),Z1611,Z1611⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7029 u104 104),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3589,Z7731,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5442 u96 96) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,Z6416,Z1831,Z1831⟩,⟨(R u126 Z2800 126),Z7194,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3823⟩,⟨⟨Z1116,(R Z5636 u96 96),Z1116,Z1116⟩,⟨(R Z2053 u8 8),(R Z6682 u104 104),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u57 Z3029 57),Z7324,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z5035 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5073 u20 20) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z1177 87),Z5715,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2140,Z6739,Z2140,Z2140⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7362,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z5171 u20 20) u84 84) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1401,Z5990,Z1401,Z1401⟩,⟨Z2412,Z6891,Z2412,Z2412⟩,⟨Z3445,Z7621,Z3445,Z3445⟩⟩,⟨⟨(R Z621 u15 15),(R Z5340 u96 96),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6222,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2644,Z7059,Z2644,Z2644⟩,⟨Z3674,Z7785,Z3674,Z3674⟩⟩,⟨⟨Z899,(R Z5516 u96 96),Z899,Z899⟩,⟨Z1894,Z6494,Z1894,Z1894⟩,⟨Z2839,Z7237,Z2839,Z2839⟩,(R Z4369 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5100 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1271 121),Z5783,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u99 Z2226 99),Z6767,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7428,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5189 u20 20) u84 84) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1479,Z6032,Z1479,Z1479⟩,⟨Z2463,Z6920,Z2463,Z2463⟩,⟨Z3501,(R Z7683 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z663,Z5400,Z663,Z663⟩,⟨Z1743,Z6288,Z1743,Z1743⟩,⟨Z2678,Z7131,Z2678,Z2678⟩,⟨Z3715,(R (R Z7833 u104 104) u108 108),Z3715,Z3715⟩⟩,⟨⟨(R u87 Z961 87),(R Z5571 u127 127),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6548,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2925 u104 104) u128 128),(R Z7261 u108 108),(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩,(R (R (R Z4920 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5123 u20 20) u84 84) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1328,(R Z5842 u127 127),Z1328,Z1328⟩,⟨(R Z2265 u12 12),(R Z6813 u104 104),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3325,Z7487,Z3325,Z3325⟩⟩,⟨⟨Z491,Z5248,Z491,Z491⟩,⟨(R Z1547 u96 96),Z6094,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u121 Z2538 121),Z6991,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3564,Z7710,Z3564,Z3564⟩⟩,⟨⟨Z702,Z5428,Z702,Z702⟩,⟨(R u99 Z1793 99),Z6356,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R Z2718 u84 84),(R Z7169 u108 108),(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3778⟩,⟨⟨Z1076,(R Z5615 u96 96),Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z6608,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),(R Z7289 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4978 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5149 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1369,(R Z5871 u127 127),Z1369,Z1369⟩,⟨Z2346,Z6862,Z2346,Z2346⟩,⟨Z3384,Z7540,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z578 76),Z5301,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u64 Z1615 64),Z6164,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2589,Z7038,Z2589,Z2589⟩,⟨Z3596,Z7740,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z830 1),(R Z5480 u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1835,(R Z6434 u108 108),Z1835,Z1835⟩,⟨(R u126 Z2809 126),Z7201,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3833⟩,⟨⟨Z1123,(R Z5643 u96 96),Z1123,Z1123⟩,⟨Z2083,(R Z6694 u108 108),Z2083,Z2083⟩,⟨(R u57 Z3033 57),Z7331,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z5053 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5082 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R Z5737 u127 127),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6747,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3199 126),(R Z7372 u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5176 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1420 u12 12) u20 20),Z6000,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R Z2425 u15 15),(R Z6896 u104 104),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3454,(R Z7639 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z631,(R Z5348 u96 96),Z631,Z631⟩,⟨Z1712,Z6236,Z1712,Z1712⟩,⟨(R u99 Z2651 99),(R Z7064 u108 108),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3683,(R Z7792 u108 108),Z3683,Z3683⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z5520 u96 96) u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1903,Z6510,Z1903,Z1903⟩,⟨Z2852,Z7242,Z2852,Z2852⟩,(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5108 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1279 121),Z5799,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2238 u108 108),Z6773,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7442,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z459,Z5206,Z459,Z459⟩,⟨Z1487,Z6044,Z1487,Z1487⟩,⟨Z2484,Z6940,Z2484,Z2484⟩,⟨Z3517,(R Z7692 u104 104),Z3517,Z3517⟩⟩,⟨⟨Z679,Z5409,Z679,Z679⟩,⟨Z1750,Z6304,Z1750,Z1750⟩,⟨Z2693,(R Z7141 u108 108),Z2693,Z2693⟩,⟨Z3732,(R Z7837 u108 108),Z3732,Z3732⟩⟩,⟨⟨(R Z1044 u23 23),(R Z5583 u127 127),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1968,Z6558,Z1968,Z1968⟩,⟨(R (R Z2930 u104 104) u128 128),(R Z7267 u104 104),(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩,Z4937⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5127 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1341,Z5848,Z1341,Z1341⟩,⟨Z2310,(R Z6825 u108 108),Z2310,Z2310⟩,⟨Z3351,Z7495,Z3351,Z3351⟩⟩,⟨⟨(R Z517 u12 12),Z5261,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1560,Z6112,Z1560,Z1560⟩,⟨(R u121 Z2547 121),Z7000,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,Z7721,Z3570,Z3570⟩⟩,⟨⟨Z774,(R Z5433 u96 96),Z774,Z774⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u103 103),Z6370,(R (R u99 (R Z1813 u67 67) 99) u103 103),(R (R u99 (R Z1813 u67 67) 99) u103 103)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7179,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3784⟩,⟨⟨Z1088,(R (R Z5624 u96 96) u127 127),Z1088,Z1088⟩,⟨Z2033,(R Z6656 u104 104),Z2033,Z2033⟩,⟨(R u121 Z2961 121),Z7307,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4984 u96 96)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R Z5154 u20 20) u84 84),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1376,Z5960,Z1376,Z1376⟩,⟨(R u126 Z2382 126),Z6873,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3390,Z7554,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z586 76),Z5307,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u64 Z1625 64),Z6178,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2607,Z7042,Z2607,Z2607⟩,⟨Z3610,(R Z7755 u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z847 65),(R Z5493 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1842 u35 35),Z6456,(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨(R u126 Z2816 126),Z7209,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3840⟩,⟨⟨Z1127,(R Z5648 u96 96),Z1127,Z1127⟩,⟨(R u57 Z2093 57),Z6713,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3048 121),(R Z7338 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z5058 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5088 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),Z5754,(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨(R Z2183 u108 108),Z6752,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3207 126),Z7386,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5181 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z6012 u104 104),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6900,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3470,Z7651,Z3470,Z3470⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5353,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1723,Z6248,Z1723,Z1723⟩,⟨(R u99 Z2659 99),(R Z7090 u104 104),(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3692,(R Z7804 u108 108),Z3692,Z3692⟩⟩,⟨⟨Z915,(R Z5558 u127 127),Z915,Z915⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z6518 u108 108),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R (R Z2872 u103 103) u127 127),Z7246,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,(R (R Z4907 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5115 u20 20) u84 84) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1296,Z5821,Z1296,Z1296⟩,⟨Z2247,Z6787,Z2247,Z2247⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7452,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u76 Z469 76),Z5227,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1498,Z6056,Z1498,Z1498⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),Z6965,(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,⟨Z3524,Z7696,Z3524,Z3524⟩⟩,⟨⟨Z689,(R Z5417 u127 127),Z689,Z689⟩,⟨Z1754,(R Z6330 u104 104),Z1754,Z1754⟩,⟨Z2698,(R Z7158 u104 104),Z2698,Z2698⟩,⟨Z3739,(R (R Z7844 u104 104) u108 108),Z3739,Z3739⟩⟩,⟨⟨(R Z1049 u23 23),(R (R Z5597 u96 96) u127 127),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R Z1973 u104 104),Z6580,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7280,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4953 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R (R Z5135 u20 20) u84 84),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1349,(R Z5859 u127 127),Z1349,Z1349⟩,⟨(R (R Z2320 u46 46) u61 61),Z6848,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3357,(R Z7508 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z523 76),(R Z5267 u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1578 u15 15) u23 23),Z6126,(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,⟨Z2556,(R Z7023 u108 108),Z2556,Z2556⟩,⟨Z3579,(R Z7726 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),(R Z5438 u96 96),(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u103 103),Z6400,(R (R u99 (R Z1817 u67 67) 99) u103 103),(R (R u99 (R Z1817 u67 67) 99) u103 103)⟩,⟨Z2767,(R Z7184 u108 108),Z2767,Z2767⟩,Z3801⟩,⟨⟨Z1108,(R Z5632 u96 96),Z1108,Z1108⟩,⟨Z2042,Z6668,Z2042,Z2042⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7316 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4990 u96 96) u127 127)⟩⟩,⟨⟨⟨Z272,(R (R Z5159 u20 20) u84 84),Z272,Z272⟩,⟨Z1389,Z5970,Z1389,Z1389⟩,⟨(R u126 Z2390 126),(R Z6879 u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3422,Z7591,Z3422,Z3422⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z5314 u96 96),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u1 Z1668 1),Z6192,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2613,(R Z7048 u104 104),Z2613,Z2613⟩,⟨Z3627,(R Z7764 u108 108),Z3627,Z3627⟩⟩,⟨⟨(R u65 Z856 65),(R Z5507 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1860,Z6470,Z1860,Z1860⟩,⟨Z2826,(R Z7222 u104 104),Z2826,Z2826⟩,Z3866⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R (R Z5652 u96 96) u127 127),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u121 Z2115 121),Z6719,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 Z3089 64),Z7347,(R u64 Z3089 64),(R u64 Z3089 64)⟩,(R (R Z5063 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5070 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5692 u127 127),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u121 Z2126 121),Z6730,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3121 u108 108),Z7356,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5168 u20 20) u84 84),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1394,Z5984,Z1394,Z1394⟩,⟨Z2402,Z6888,Z2402,Z2402⟩,⟨Z3430,(R Z7618 u104 104),Z3430,Z3430⟩⟩,⟨⟨Z606,Z5333,Z606,Z606⟩,⟨(R u65 Z1694 65),Z6212,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2637 u35 35),Z7055,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3663,(R Z7782 u104 104),Z3663,Z3663⟩⟩,⟨⟨(R Z887 u20 20),(R Z5513 u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1885,Z6484,Z1885,Z1885⟩,⟨Z2833,(R Z7233 u104 104),Z2833,Z2833⟩,(R (R Z4177 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5096 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1265 121),(R Z5773 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2193,Z6763,Z2193,Z2193⟩,⟨(R u64 Z3220 64),Z7397,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6022,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2454,(R Z6912 u104 104),Z2454,Z2454⟩,⟨Z3491,(R Z7674 u108 108),Z3491,Z3491⟩⟩,⟨⟨Z653,Z5390,Z653,Z653⟩,⟨Z1736,Z6272,Z1736,Z1736⟩,⟨Z2669,Z7122,Z2669,Z2669⟩,⟨Z3710,(R Z7813 u108 108),Z3710,Z3710⟩⟩,⟨⟨(R (R Z940 u20 20) u23 23),(R Z5565 u127 127),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1928,Z6536,Z1928,Z1928⟩,⟨Z2888,Z7257,Z2888,Z2888⟩,(R (R Z4916 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5120 u20 20) u84 84) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5836 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2256,(R Z6801 u104 104),Z2256,Z2256⟩,⟨Z3321,Z7478,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z481 76),(R Z5244 u96 96),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u126 Z1544 126),(R Z6084 u104 104),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2518 57),Z6986,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3548,Z7706,Z3548,Z3548⟩⟩,⟨⟨Z699,Z5424,Z699,Z699⟩,⟨Z1761,Z6340,Z1761,Z1761⟩,⟨Z2709,(R Z7165 u104 104),Z2709,Z2709⟩,⟨Z3763,(R Z7850 u108 108),Z3763,Z3763⟩⟩,⟨⟨Z1058,(R Z5609 u96 96),Z1058,Z1058⟩,⟨(R u7 Z1986 7),Z6596,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2954 121),(R Z7285 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4968⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z5146 u20 20) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1363,(R Z5867 u127 127),Z1363,Z1363⟩,⟨Z2336,(R Z6858 u104 104),Z2336,Z2336⟩,⟨Z3376,(R Z7526 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z574 76),Z5293,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1612,(R Z6152 u104 104),Z1612,Z1612⟩,⟨(R Z2584 u58 58),(R Z7032 u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3591,Z7732,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z817 1),Z5456,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1832,Z6426,Z1832,Z1832⟩,⟨(R u126 Z2803 126),Z7196,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3824⟩,⟨⟨Z1118,(R (R Z5637 u96 96) u127 127),Z1118,Z1118⟩,⟨(R Z2054 u8 8),(R Z6688 u104 104),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u57 Z3030 57),Z7326,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z5040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z5075 u20 20) u84 84) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1182,(R Z5716 u127 127),Z1182,Z1182⟩,⟨Z2145,Z6742,Z2145,Z2145⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7364,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R (R (R u7 Z317 7) u8 8) u15 15) u23 23),(R (R Z5172 u20 20) u84 84),(R (R (R (R u7 Z317 7) u8 8) u15 15) u23 23),(R (R (R (R u7 Z317 7) u8 8) u15 15) u23 23)⟩,⟨Z1407,Z5994,Z1407,Z1407⟩,⟨Z2413,Z6892,Z2413,Z2413⟩,⟨Z3446,Z7622,Z3446,Z3446⟩⟩,⟨⟨(R Z623 u15 15),(R Z5342 u96 96),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6224,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u99 Z2645 99),Z7060,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3675,Z7786,Z3675,Z3675⟩⟩,⟨⟨Z908,(R Z5517 u96 96),Z908,Z908⟩,⟨Z1895,Z6496,Z1895,Z1895⟩,⟨Z2842,Z7238,Z2842,Z2842⟩,(R Z4451 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1274 121),(R Z5785 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u99 Z2232 99),Z6768,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7434,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z436,(R (R Z5190 u20 20) u84 84),Z436,Z436⟩,⟨Z1481,Z6036,Z1481,Z1481⟩,⟨(R u64 Z2464 64),Z6921,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3503,(R Z7684 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5401,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1744,Z6292,Z1744,Z1744⟩,⟨Z2680,(R Z7133 u108 108),Z2680,Z2680⟩,⟨Z3718,(R Z7834 u104 104),Z3718,Z3718⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5576 u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6550 u104 104),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2926 u128 128),Z7263,(R Z2926 u128 128),(R Z2926 u128 128)⟩,Z4932⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5124 u20 20) u84 84) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1336,Z5844,Z1336,Z1336⟩,⟨(R Z2266 u12 12),Z6818,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3326,Z7488,Z3326,Z3326⟩⟩,⟨⟨Z493,Z5249,Z493,Z493⟩,⟨Z1553,Z6100,Z1553,Z1553⟩,⟨(R u121 Z2541 121),Z6993,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,(R Z7718 u104 104),Z3566,Z3566⟩⟩,⟨⟨Z703,Z5429,Z703,Z703⟩,⟨(R u99 Z1794 99),Z6358,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2719,Z7172,Z2719,Z2719⟩,Z3780⟩,⟨⟨Z1077,(R (R Z5616 u96 96) u127 127),Z1077,Z1077⟩,⟨(R u7 Z1997 7),(R Z6610 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2958 121),Z7291,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4979 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5150 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1370,(R Z5872 u127 127),Z1370,Z1370⟩,⟨Z2347,(R Z6869 u104 104),Z2347,Z2347⟩,⟨Z3385,(R Z7541 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z580 76),(R Z5302 u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u64 Z1616 64),Z6168,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2599,Z7039,Z2599,Z2599⟩,⟨Z3606,Z7742,Z3606,Z3606⟩⟩,⟨⟨(R u65 Z840 65),Z5484,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1836,Z6440,Z1836,Z1836⟩,⟨(R u126 Z2812 126),Z7202,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3835⟩,⟨⟨Z1124,(R Z5644 u96 96),Z1124,Z1124⟩,⟨(R u57 Z2086 57),(R Z6698 u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),Z7332,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z5054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5083 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1206 u8 8) u23 23),Z5741,(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6748,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),(R Z7383 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5177 u20 20) u84 84) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u76 Z1423 76),Z6006,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2426 u15 15),(R Z6897 u108 108),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3456,Z7641,Z3456,Z3456⟩⟩,⟨⟨Z635,(R Z5349 u96 96),Z635,Z635⟩,⟨Z1715,Z6238,Z1715,Z1715⟩,⟨(R u99 Z2655 99),Z7066,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3689,Z7795,Z3689,Z3689⟩⟩,⟨⟨(R Z912 u84 84),Z5534,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1905,Z6512,Z1905,Z1905⟩,⟨(R u87 Z2855 87),(R Z7243 u104 104),(R u87 Z2855 87),(R u87 Z2855 87)⟩,(R (R Z4904 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5111 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1280 121),Z5800,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2243,(R Z6774 u104 104),Z2243,Z2243⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7443,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R Z461 u12 12),(R Z5221 u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1495,Z6046,Z1495,Z1495⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),Z6953,(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3519,(R Z7693 u108 108),Z3519,Z3519⟩⟩,⟨⟨Z680,(R Z5414 u127 127),Z680,Z680⟩,⟨Z1751,Z6316,Z1751,Z1751⟩,⟨Z2694,Z7146,Z2694,Z2694⟩,⟨Z3733,(R Z7838 u108 108),Z3733,Z3733⟩⟩,⟨⟨(R Z1046 u23 23),(R Z5585 u127 127),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1969,Z6562,Z1969,Z1969⟩,⟨(R u57 Z2945 57),Z7271,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4939 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5128 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1343,(R Z5849 u127 127),Z1343,Z1343⟩,⟨(R (R Z2316 u46 46) u61 61),Z6831,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3352,Z7502,Z3352,Z3352⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),Z5262,(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨Z1566,Z6114,Z1566,Z1566⟩,⟨(R u121 Z2548 121),Z7003,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3572,Z7722,Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R Z5435 u96 96),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u103 103),Z6378,(R (R u99 (R Z1814 u67 67) 99) u103 103),(R (R u99 (R Z1814 u67 67) 99) u103 103)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7180,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3786⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5625 u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2036,(R Z6658 u108 108),Z2036,Z2036⟩,⟨(R u121 Z2962 121),Z7310,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4987 u96 96)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R Z5155 u20 20) u84 84),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1377,Z5962,Z1377,Z1377⟩,⟨(R u126 Z2384 126),(R (R Z6874 u104 104) u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3412,Z7556,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z589 76),(R Z5309 u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u64 Z1626 64),Z6180,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2608,Z7044,Z2608,Z2608⟩,⟨Z3611,Z7757,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z851 65),(R Z5498 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1847 99),Z6460,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u126 Z2818 126),Z7215,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3841⟩,⟨⟨Z1128,(R (R Z5649 u96 96) u127 127),Z1128,Z1128⟩,⟨(R u57 Z2095 57),Z6714,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),(R Z7339 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z5059 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5089 u20 20) u84 84) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1235,Z5758,Z1235,Z1235⟩,⟨(R Z2185 u108 108),Z6753,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3208 126),Z7387,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,(R Z6014 u108 108),Z1447,Z1447⟩,⟨(R (R Z2450 u79 79) u127 127),Z6904,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3471,Z7654,Z3471,Z3471⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5356,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1724,Z6252,Z1724,Z1724⟩,⟨Z2661,Z7101,Z2661,Z2661⟩,⟨Z3694,(R (R Z7808 u104 104) u108 108),Z3694,Z3694⟩⟩,⟨⟨(R Z916 u84 84),Z5559,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R Z1922 u69 69),Z6522,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2878,Z7247,Z2878,Z2878⟩,(R (R (R Z4908 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5116 u20 20) u84 84) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1302,(R Z5822 u127 127),Z1302,Z1302⟩,⟨Z2248,(R Z6789 u108 108),Z2248,Z2248⟩,⟨Z3317,Z7455,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z470 76),Z5231,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1499,Z6068,Z1499,Z1499⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),(R Z6966 u104 104),(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,⟨Z3531,Z7699,Z3531,Z3531⟩⟩,⟨⟨Z692,(R Z5418 u96 96),Z692,Z692⟩,⟨Z1755,(R Z6332 u104 104),Z1755,Z1755⟩,⟨Z2700,(R Z7159 u108 108),Z2700,Z2700⟩,⟨Z3741,(R (R Z7845 u104 104) u108 108),Z3741,Z3741⟩⟩,⟨⟨(R u87 Z1051 87),(R Z5601 u96 96),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R Z1974 u104 104),(R Z6584 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2949 121),Z7281,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4962⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z5136 u20 20) u84 84),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1351,Z5860,Z1351,Z1351⟩,⟨Z2323,Z6850,Z2323,Z2323⟩,⟨Z3359,(R Z7517 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z529 76),Z5268,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1579 u15 15) u23 23),Z6136,(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨Z2560,Z7024,Z2560,Z2560⟩,⟨Z3581,(R Z7728 u108 108),Z3581,Z3581⟩⟩,⟨⟨(R u76 Z797 76),(R Z5439 u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1818,Z6404,Z1818,Z1818⟩,⟨Z2769,Z7186,Z2769,Z2769⟩,Z3805⟩,⟨⟨Z1113,(R Z5633 u96 96),Z1113,Z1113⟩,⟨Z2044,Z6672,Z2044,Z2044⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7319,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4995⟩⟩,⟨⟨⟨Z291,(R (R Z5162 u20 20) u84 84),Z291,Z291⟩,⟨Z1390,Z5972,Z1390,Z1390⟩,⟨(R u126 Z2391 126),Z6884,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3424,Z7599,Z3424,Z3424⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z5319,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R u1 Z1677 1),Z6196,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2617,(R Z7049 u108 108),Z2617,Z2617⟩,⟨Z3633,Z7768,Z3633,Z3633⟩⟩,⟨⟨Z864,(R Z5508 u127 127),Z864,Z864⟩,⟨(R (R Z1870 u104 104) u108 108),Z6472,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2827,(R Z7223 u108 108),Z2827,Z2827⟩,Z3868⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),Z5653,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u121 Z2117 121),Z6720,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3091,(R Z7348 u104 104),Z3091,Z3091⟩,(R (R Z5066 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5071 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5696,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u121 Z2128 121),Z6731,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3123 u108 108) u128 128),(R Z7358 u108 108),(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5169 u20 20) u84 84),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1395,Z5986,Z1395,Z1395⟩,⟨Z2403,Z6889,Z2403,Z2403⟩,⟨Z3441,(R Z7619 u108 108),Z3441,Z3441⟩⟩,⟨⟨Z609,Z5338,Z609,Z609⟩,⟨(R u65 Z1695 65),(R Z6214 u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2640,Z7056,Z2640,Z2640⟩,⟨Z3665,(R Z7783 u108 108),Z3665,Z3665⟩⟩,⟨⟨Z895,(R Z5514 u96 96),Z895,Z895⟩,⟨Z1888,Z6488,Z1888,Z1888⟩,⟨Z2836,(R Z7234 u108 108),Z2836,Z2836⟩,(R (R Z4179 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5098 u20 20) u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 Z1268 121),Z5777,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2196,Z6765,Z2196,Z2196⟩,⟨Z3231,Z7405,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5187 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1474,Z6028,Z1474,Z1474⟩,⟨Z2459,Z6916,Z2459,Z2459⟩,⟨Z3498,Z7677,Z3498,Z3498⟩⟩,⟨⟨Z654,Z5395,Z654,Z654⟩,⟨Z1740,(R Z6276 u104 104),Z1740,Z1740⟩,⟨Z2671,(R Z7123 u104 104),Z2671,Z2671⟩,⟨Z3712,(R Z7814 u108 108),Z3712,Z3712⟩⟩,⟨⟨(R (R Z942 u20 20) u23 23),Z5568,(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z1931,Z6538,Z1931,Z1931⟩,⟨Z2897,Z7259,Z2897,Z2897⟩,(R (R Z4917 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5121 u20 20) u84 84) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1319,(R Z5837 u127 127),Z1319,Z1319⟩,⟨Z2259,Z6810,Z2259,Z2259⟩,⟨Z3322,(R Z7481 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z482 76),(R Z5245 u96 96),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u126 Z1545 126),(R Z6086 u108 108),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2521 57),(R Z6988 u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3550,(R Z7707 u104 104),Z3550,Z3550⟩⟩,⟨⟨Z700,Z5425,Z700,Z700⟩,⟨Z1762,Z6342,Z1762,Z1762⟩,⟨(R Z2715 u84 84),(R Z7166 u104 104),(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3775,(R Z7851 u108 108),Z3775,Z3775⟩⟩,⟨⟨Z1067,(R Z5610 u96 96),Z1067,Z1067⟩,⟨(R u7 Z1987 7),Z6600,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),(R Z7286 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4971⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1364,(R Z5868 u127 127),Z1364,Z1364⟩,⟨Z2342,(R Z6859 u108 108),Z2342,Z2342⟩,⟨Z3378,Z7530,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z575 76),Z5296,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u64 Z1613 64),Z6160,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7036,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3593,Z7735,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z823 1),(R Z5463 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1833,Z6428,Z1833,Z1833⟩,⟨(R u126 Z2806 126),(R Z7198 u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3825⟩,⟨⟨Z1119,(R Z5641 u96 96),Z1119,Z1119⟩,⟨(R Z2055 u8 8),(R Z6690 u108 108),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u57 Z3031 57),(R Z7327 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z5041 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5076 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1197,(R Z5731 u127 127),Z1197,Z1197⟩,⟨Z2151,(R Z6743 u104 104),Z2151,Z2151⟩,⟨(R u126 Z3197 126),(R Z7365 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z387,(R (R Z5173 u20 20) u84 84),Z387,Z387⟩,⟨(R (R Z1415 u12 12) u20 20),Z5996,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2415,Z6893,Z2415,Z2415⟩,⟨Z3447,(R Z7626 u104 104),Z3447,Z3447⟩⟩,⟨⟨Z624,(R Z5344 u96 96),Z624,Z624⟩,⟨(R u65 Z1703 65),Z6226,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u99 Z2647 99),Z7062,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3677,(R (R Z7787 u104 104) u108 108),Z3677,Z3677⟩⟩,⟨⟨Z909,(R Z5518 u96 96),Z909,Z909⟩,⟨Z1897,Z6500,Z1897,Z1897⟩,⟨(R Z2848 u23 23),Z7239,(R Z2848 u23 23),(R Z2848 u23 23)⟩,(R Z4453 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5102 u20 20) u84 84) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1276 121),Z5786,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u99 Z2233 99),Z6770,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7438,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z440,(R (R (R Z5191 u20 20) u84 84) u127 127),Z440,Z440⟩,⟨Z1484,Z6040,Z1484,Z1484⟩,⟨(R u64 Z2471 64),Z6926,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3505,Z7687,Z3505,Z3505⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5402 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1746,Z6294,Z1746,Z1746⟩,⟨Z2683,Z7139,Z2683,Z2683⟩,⟨Z3727,(R Z7835 u104 104),Z3727,Z3727⟩⟩,⟨⟨Z1023,Z5578,Z1023,Z1023⟩,⟨Z1957,(R Z6552 u104 104),Z1957,Z1957⟩,⟨(R (R Z2928 u104 104) u128 128),Z7264,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,Z4935⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5125 u20 20) u84 84) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1337,(R Z5846 u127 127),Z1337,Z1337⟩,⟨(R Z2267 u12 12),Z6821,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3328,Z7491,Z3328,Z3328⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),Z5258,(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1554,Z6104,Z1554,Z1554⟩,⟨(R u121 Z2542 121),Z6995,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,(R Z7719 u108 108),Z3568,Z3568⟩⟩,⟨⟨Z704,(R Z5430 u127 127),Z704,Z704⟩,⟨(R u99 Z1799 99),Z6362,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2735,Z7176,Z2735,Z2735⟩,Z3782⟩,⟨⟨Z1079,(R Z5618 u96 96),Z1079,Z1079⟩,⟨(R Z1998 u35 35),(R Z6614 u108 108),(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R u121 Z2959 121),Z7292,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4981 u96 96)⟩⟩,⟨⟨⟨Z247,(R (R Z5151 u20 20) u84 84),Z247,Z247⟩,⟨Z1373,Z5956,Z1373,Z1373⟩,⟨(R u126 Z2377 126),(R Z6870 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3386,(R Z7552 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z583 76),Z5303,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1623,Z6172,Z1623,Z1623⟩,⟨Z2602,Z7040,Z2602,Z2602⟩,⟨Z3608,(R Z7743 u104 104),Z3608,Z3608⟩⟩,⟨⟨(R u65 Z843 65),Z5486,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1837,Z6448,Z1837,Z1837⟩,⟨(R u126 Z2813 126),Z7205,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3837⟩,⟨⟨Z1125,(R Z5645 u96 96),Z1125,Z1125⟩,⟨(R u57 Z2089 57),(R Z6700 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),Z7335,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z5056 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5086 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R Z5749 u127 127),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6750,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),(R Z7384 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z5178 u20 20) u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u76 Z1430 76),Z6008,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2427 u15 15),Z6898,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3458,Z7642,Z3458,Z3458⟩⟩,⟨⟨Z644,(R Z5350 u96 96),Z644,Z644⟩,⟨Z1717,Z6240,Z1717,Z1717⟩,⟨(R u99 Z2656 99),Z7076,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3690,Z7796,Z3690,Z3690⟩⟩,⟨⟨(R Z913 u84 84),Z5549,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z6514 u104 104),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u87 Z2858 87),(R Z7244 u108 108),(R u87 Z2858 87),(R u87 Z2858 87)⟩,(R (R Z4905 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5113 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1282,(R Z5801 u127 127),Z1282,Z1282⟩,⟨Z2244,(R Z6775 u108 108),Z2244,Z2244⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7447,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R Z462 u12 12),(R Z5222 u96 96),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1496,Z6048,Z1496,Z1496⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6954 u104 104),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3521,Z7694,Z3521,Z3521⟩⟩,⟨⟨Z683,Z5415,Z683,Z683⟩,⟨Z1752,Z6318,Z1752,Z1752⟩,⟨Z2695,(R Z7147 u104 104),Z2695,Z2695⟩,⟨Z3737,(R Z7839 u108 108),Z3737,Z3737⟩⟩,⟨⟨(R Z1047 u23 23),(R Z5586 u127 127),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R Z1971 u104 104),Z6568,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2946 57),(R Z7278 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4945⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5131 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1346,(R Z5851 u127 127),Z1346,Z1346⟩,⟨(R (R Z2318 u46 46) u61 61),Z6833,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3353,Z7506,Z3353,Z3353⟩⟩,⟨⟨(R Z519 u15 15),Z5264,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R (R Z1574 u15 15) u23 23),Z6120,(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨(R u121 Z2550 121),Z7010,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3574,(R (R Z7723 u104 104) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),(R Z5436 u96 96),(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z6382 u104 104),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2757,Z7182,Z2757,Z2757⟩,Z3792⟩,⟨⟨Z1103,(R Z5630 u96 96),Z1103,Z1103⟩,⟨Z2038,(R Z6660 u108 108),Z2038,Z2038⟩,⟨(R u121 Z2963 121),Z7314,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4988 u96 96)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R (R Z5156 u20 20) u84 84) u127 127),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1384,Z5964,Z1384,Z1384⟩,⟨(R u126 Z2386 126),(R Z6876 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3413,Z7572,Z3413,Z3413⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z5312 u127 127),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1659,Z6184,Z1659,Z1659⟩,⟨Z2611,Z7045,Z2611,Z2611⟩,⟨Z3613,Z7758,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z853 65),Z5503,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1848 99),Z6462,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2821,Z7216,Z2821,Z2821⟩,Z3854⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R Z5650 u96 96),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u57 Z2100 57),Z6715,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3060 121),Z7344,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R (R Z5060 u20 20) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5090 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1239 57),(R Z5767 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2186 u108 108),Z6756,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3209 126),(R Z7390 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5183 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1461,(R Z6016 u108 108),Z1461,Z1461⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6905,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3472,(R Z7662 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R Z650 u69 69),Z5361,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1726,Z6256,Z1726,Z1726⟩,⟨Z2666,(R Z7102 u104 104),Z2666,Z2666⟩,⟨Z3696,(R Z7809 u104 104),Z3696,Z3696⟩⟩,⟨⟨Z917,Z5561,Z917,Z917⟩,⟨(R (R Z1923 u69 69) u103 103),Z6524,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2884,Z7248,Z2884,Z2884⟩,(R (R Z4909 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5117 u20 20) u84 84) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5829,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2250,Z6794,Z2250,Z2250⟩,⟨Z3318,(R Z7457 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z477 76),(R Z5236 u96 96),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u126 Z1533 126),Z6070,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2507,(R Z6967 u108 108),Z2507,Z2507⟩,⟨Z3545,(R Z7701 u108 108),Z3545,Z3545⟩⟩,⟨⟨Z693,Z5420,Z693,Z693⟩,⟨Z1756,(R Z6334 u108 108),Z1756,Z1756⟩,⟨Z2703,Z7162,Z2703,Z2703⟩,⟨Z3750,(R Z7846 u104 104),Z3750,Z3750⟩⟩,⟨⟨(R u87 Z1053 87),(R Z5604 u96 96),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z1975,(R Z6588 u108 108),Z1975,Z1975⟩,⟨(R u121 Z2950 121),Z7282,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4964⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R (R Z5137 u20 20) u84 84) u127 127),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1355,(R Z5862 u127 127),Z1355,Z1355⟩,⟨Z2325,(R Z6851 u104 104),Z2325,Z2325⟩,⟨Z3372,(R Z7518 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z535,Z5274,Z535,Z535⟩,⟨(R u87 Z1590 87),Z6138,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2576,Z7025,Z2576,Z2576⟩,⟨Z3583,(R Z7729 u108 108),Z3583,Z3583⟩⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R Z5440 u96 96),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨Z1829,Z6408,Z1829,Z1829⟩,⟨Z2770,Z7187,Z2770,Z2770⟩,Z3806⟩,⟨⟨Z1114,(R Z5634 u96 96),Z1114,Z1114⟩,⟨Z2047,(R (R Z6674 u104 104) u108 108),Z2047,Z2047⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7320,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z5000⟩⟩,⟨⟨⟨Z292,(R (R Z5163 u20 20) u84 84),Z292,Z292⟩,⟨Z1391,Z5974,Z1391,Z1391⟩,⟨(R u126 Z2393 126),Z6885,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3425,Z7606,Z3425,Z3425⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z5320,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R Z1680 u35 35),Z6200,(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨Z2620,Z7051,Z2620,Z2620⟩,⟨Z3635,Z7770,Z3635,Z3635⟩⟩,⟨⟨Z882,(R Z5509 u96 96),Z882,Z882⟩,⟨Z1871,(R Z6476 u104 104),Z1871,Z1871⟩,⟨Z2828,Z7226,Z2828,Z2828⟩,Z3875⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),Z5661,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u121 Z2119 121),Z6723,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3106,(R Z7349 u108 108),Z3106,Z3106⟩,(R (R Z5067 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R Z5707 u127 127),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2136,Z6732,Z2136,Z2136⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7361,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5170 u20 20) u84 84),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1398,Z5988,Z1398,Z1398⟩,⟨Z2404,Z6890,Z2404,Z2404⟩,⟨Z3443,Z7620,Z3443,Z3443⟩⟩,⟨⟨(R Z620 u15 15),(R Z5339 u127 127),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z6216 u104 104),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u99 Z2642 99),Z7057,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3666,Z7784,Z3666,Z3666⟩⟩,⟨⟨Z897,(R Z5515 u96 96),Z897,Z897⟩,⟨Z1893,Z6492,Z1893,Z1893⟩,⟨Z2837,Z7236,Z2837,Z2837⟩,(R (R (R Z4187 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨Z35,(R (R Z5099 u20 20) u84 84),Z35,Z35⟩,⟨(R u121 Z1270 121),(R Z5782 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2210 u35 35),Z6766,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7417,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5188 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1478,Z6030,Z1478,Z1478⟩,⟨Z2461,Z6919,Z2461,Z2461⟩,⟨Z3500,(R Z7680 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z657,Z5397,Z657,Z657⟩,⟨Z1741,Z6284,Z1741,Z1741⟩,⟨Z2677,(R Z7124 u108 108),Z2677,Z2677⟩,⟨Z3713,Z7817,Z3713,Z3713⟩⟩,⟨⟨(R Z943 u23 23),Z5570,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1937,Z6546,Z1937,Z1937⟩,⟨(R u64 Z2898 64),(R Z7260 u104 104),(R u64 Z2898 64),(R u64 Z2898 64)⟩,(R (R Z4919 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5122 u20 20) u84 84) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1322,Z5839,Z1322,Z1322⟩,⟨(R Z2264 u12 12),Z6812,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3324,(R Z7484 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z483,(R (R Z5246 u96 96) u127 127),Z483,Z483⟩,⟨(R u126 Z1546 126),Z6092,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2535 121),Z6990,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,(R Z7708 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z701,Z5427,Z701,Z701⟩,⟨Z1764,Z6348,Z1764,Z1764⟩,⟨(R Z2716 u84 84),(R Z7168 u108 108),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3776,Z7852,Z3776,Z3776⟩⟩,⟨⟨(R Z1074 u69 69),(R Z5614 u96 96),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1992 7),Z6606,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),(R Z7287 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4977⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5148 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1365,Z5869,Z1365,Z1365⟩,⟨Z2344,Z6861,Z2344,Z2344⟩,⟨Z3382,Z7533,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z577 76),(R Z5297 u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1614,Z6162,Z1614,Z1614⟩,⟨(R (R Z2586 u54 54) u58 58),Z7037,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3595,(R Z7737 u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z828 1),(R Z5472 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1834,(R Z6432 u104 104),Z1834,Z1834⟩,⟨(R u126 Z2807 126),Z7200,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3830⟩,⟨⟨Z1121,(R (R Z5642 u96 96) u127 127),Z1121,Z1121⟩,⟨(R Z2056 u8 8),(R Z6692 u108 108),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u57 Z3032 57),(R Z7328 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z5051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5081 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),Z5736,(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6744 u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3198 126),(R Z7366 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5174 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1419 u12 12) u20 20),Z5998,(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨Z2418,Z6895,Z2418,Z2418⟩,⟨Z3451,Z7637,Z3451,Z3451⟩⟩,⟨⟨(R Z625 u15 15),(R Z5345 u96 96),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u65 Z1704 65),Z6232,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u99 Z2649 99),(R Z7063 u104 104),(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3679,(R Z7789 u104 104),Z3679,Z3679⟩⟩,⟨⟨Z910,(R Z5519 u96 96),Z910,Z910⟩,⟨Z1902,Z6502,Z1902,Z1902⟩,⟨(R Z2850 u23 23),Z7240,(R Z2850 u23 23),(R Z2850 u23 23)⟩,Z4469⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5107 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1277 121),(R Z5788 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u99 Z2235 99),Z6771,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7440 u108 108),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z457,(R (R (R Z5192 u20 20) u84 84) u127 127),Z457,Z457⟩,⟨Z1485,Z6042,Z1485,Z1485⟩,⟨Z2472,Z6931,Z2472,Z2472⟩,⟨Z3506,Z7691,Z3506,Z3506⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5407 u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1749,Z6300,Z1749,Z1749⟩,⟨(R Z2691 u20 20),(R Z7140 u104 104),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3729,(R Z7836 u104 104),Z3729,Z3729⟩⟩,⟨⟨Z1032,Z5581,Z1032,Z1032⟩,⟨Z1960,(R Z6554 u108 108),Z1960,Z1960⟩,⟨(R (R Z2929 u104 104) u128 128),Z7266,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩,(R Z4936 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5126 u20 20) u84 84) u96 96) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1339,Z5847,Z1339,Z1339⟩,⟨Z2295,Z6823,Z2295,Z2295⟩,⟨Z3339,Z7492,Z3339,Z3339⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z5259,(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1557,Z6108,Z1557,Z1557⟩,⟨(R u121 Z2544 121),(R Z6996 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3569,Z7720,Z3569,Z3569⟩⟩,⟨⟨Z758,(R Z5432 u96 96),Z758,Z758⟩,⟨(R u99 Z1805 99),Z6368,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2738,Z7177,Z2738,Z2738⟩,Z3783⟩,⟨⟨Z1082,(R Z5623 u96 96),Z1082,Z1082⟩,⟨Z2032,Z6622,Z2032,Z2032⟩,⟨(R u121 Z2960 121),Z7301,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4983 u96 96)⟩⟩,⟨⟨⟨Z267,(R (R Z5152 u20 20) u84 84),Z267,Z267⟩,⟨Z1375,Z5958,Z1375,Z1375⟩,⟨(R u126 Z2380 126),Z6871,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3388,(R Z7553 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z584 76),Z5304,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u64 Z1624 64),Z6176,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2605,Z7041,Z2605,Z2605⟩,⟨Z3609,(R Z7754 u104 104),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z845 65),(R Z5487 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1838,Z6452,Z1838,Z1838⟩,⟨(R u126 Z2815 126),Z7206,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3839⟩,⟨⟨Z1126,(R Z5647 u96 96),Z1126,Z1126⟩,⟨(R u57 Z2091 57),Z6708,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3047 121),Z7337,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z5057 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5087 u20 20) u84 84) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1212 87),(R Z5752 u127 127),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2180,Z6751,Z2180,Z2180⟩,⟨(R u126 Z3206 126),Z7385,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5180 u20 20) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u76 Z1436 76),(R Z6010 u104 104),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2428,Z6899,Z2428,Z2428⟩,⟨Z3469,Z7646,Z3469,Z3469⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5351 u96 96) u127 127),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1720,Z6244,Z1720,Z1720⟩,⟨(R u99 Z2658 99),Z7089,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3691,(R Z7803 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R Z914 u84 84),(R Z5550 u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z6516 u104 104),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u87 Z2864 87),Z7245,(R u87 Z2864 87),(R u87 Z2864 87)⟩,(R (R Z4906 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5114 u20 20) u84 84) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1288,Z5819,Z1288,Z1288⟩,⟨Z2245,Z6778,Z2245,Z2245⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7449 u108 108),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R Z464 u12 12),Z5224,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1497,Z6052,Z1497,Z1497⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6955 u108 108),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3522,Z7695,Z3522,Z3522⟩⟩,⟨⟨Z685,(R Z5416 u127 127),Z685,Z685⟩,⟨Z1753,Z6328,Z1753,Z1753⟩,⟨Z2697,(R Z7148 u108 108),Z2697,Z2697⟩,⟨Z3738,Z7842,Z3738,Z3738⟩⟩,⟨⟨Z1048,(R Z5591 u96 96),Z1048,Z1048⟩,⟨(R Z1972 u104 104),Z6578,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2947 57),(R Z7279 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4950⟩⟩,⟨⟨⟨Z141,(R (R Z5132 u20 20) u84 84),Z141,Z141⟩,⟨Z1347,(R Z5852 u127 127),Z1347,Z1347⟩,⟨(R (R Z2319 u46 46) u61 61),Z6842,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3355,(R Z7507 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z522 76),Z5266,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1577 u15 15) u23 23),Z6124,(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,⟨(R u121 Z2551 121),(R Z7022 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3575,(R Z7725 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),(R Z5437 u96 96),(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u103 103),(R Z6386 u108 108),(R (R u99 (R Z1816 u67 67) 99) u103 103),(R (R u99 (R Z1816 u67 67) 99) u103 103)⟩,⟨Z2766,(R Z7183 u104 104),Z2766,Z2766⟩,Z3800⟩,⟨⟨Z1104,(R (R Z5631 u96 96) u127 127),Z1104,Z1104⟩,⟨Z2041,Z6664,Z2041,Z2041⟩,⟨(R u121 Z2964 121),(R Z7315 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4989 u96 96)⟩⟩,⟨⟨⟨(R Z271 u8 8),(R (R Z5158 u20 20) u84 84),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1388,Z5968,Z1388,Z1388⟩,⟨(R u126 Z2388 126),(R Z6877 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3415,Z7582,Z3415,Z3415⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z5313,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u1 Z1666 1),Z6188,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2612,Z7047,Z2612,Z2612⟩,⟨Z3620,(R Z7761 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z854 65),(R Z5505 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1854 99),Z6464,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2825,Z7221,Z2825,Z2825⟩,Z3861⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R (R Z5651 u96 96) u127 127),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u121 Z2112 121),Z6717,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3071,Z7345,Z3071,Z3071⟩,(R (R Z5061 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5091 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1242 57),Z5771,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2188 u108 108),Z6758,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7391 u104 104),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5184 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1464,Z6018,Z1464,Z1464⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6909,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3473,(R Z7663 u108 108),Z3473,Z3473⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5375,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1729,Z6260,Z1729,Z1729⟩,⟨Z2667,Z7112,Z2667,Z2667⟩,⟨Z3707,(R Z7810 u104 104),Z3707,Z3707⟩⟩,⟨⟨Z932,Z5562,Z932,Z932⟩,⟨Z1924,Z6532,Z1924,Z1924⟩,⟨Z2885,Z7251,Z2885,Z2885⟩,(R (R Z4914 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5118 u20 20) u84 84) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5832,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2253,Z6795,Z2253,Z2253⟩,⟨Z3319,(R Z7474 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z478 76),(R Z5240 u96 96),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u126 Z1535 126),Z6080,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2509 57),Z6976,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3546,Z7703,Z3546,Z3546⟩⟩,⟨⟨Z695,Z5421,Z695,Z695⟩,⟨Z1757,(R Z6336 u108 108),Z1757,Z1757⟩,⟨Z2704,(R (R Z7163 u104 104) u108 108),Z2704,Z2704⟩,⟨Z3754,(R Z7848 u104 104),Z3754,Z3754⟩⟩,⟨⟨Z1054,(R Z5606 u96 96),Z1054,Z1054⟩,⟨(R Z1976 u104 104),Z6590,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2952 121),(R (R Z7283 u104 104) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4965 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R (R Z5138 u20 20) u84 84),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1358,Z5864,Z1358,Z1358⟩,⟨Z2332,(R Z6852 u108 108),Z2332,Z2332⟩,⟨Z3373,Z7522,Z3373,Z3373⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5275,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z6148,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7026,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3585,Z7730,Z3585,Z3585⟩⟩,⟨⟨Z811,(R Z5441 u96 96),Z811,Z811⟩,⟨Z1830,Z6412,Z1830,Z1830⟩,⟨Z2771,Z7192,Z2771,Z2771⟩,Z3822⟩,⟨⟨Z1115,(R Z5635 u96 96),Z1115,Z1115⟩,⟨(R Z2052 u8 8),(R Z6680 u104 104),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7321,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z5019⟩⟩,⟨⟨⟨Z293,(R (R (R Z5164 u20 20) u84 84) u127 127),Z293,Z293⟩,⟨Z1392,Z5976,Z1392,Z1392⟩,⟨(R u126 Z2394 126),Z6886,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3427,(R Z7607 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z599,(R Z5326 u127 127),Z599,Z599⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6202,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2626,Z7052,Z2626,Z2626⟩,⟨Z3658,(R Z7771 u104 104),Z3658,Z3658⟩⟩,⟨⟨Z884,(R Z5510 u96 96),Z884,Z884⟩,⟨Z1873,(R Z6478 u108 108),Z1873,Z1873⟩,⟨Z2830,Z7227,Z2830,Z2830⟩,Z3881⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),Z5665,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u121 Z2121 121),Z6725,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3118 u108 108) u128 128),Z7351,(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩,(R (R Z5068 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27293 ok27293)
