import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s38219 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277145) (lf 8560289139485441769508) (lf 57349)) (node (lf 1026915284114751620) (lf 7527109337371195686940) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630151028807) (lf 981901273039798344) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214782563847118798886) (lf 6272640657369000624136) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 352267) (lf 864776899422322716) (lf 891813886658396216) (lf 352267)) (node (lf 1351106279510409228) (lf 7527136367765052981292) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 120960038027460) (lf 9150639019429028773972) (lf 120960038027460) (lf 120960038027460)) (node (lf 7584211025) (lf 6051225687487578062860) (lf 7584211025) (lf 7584211025))) (node (node (lf 1812111379) (lf 1053944576715079738) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 9150449851752004452406) (lf 12550824099) (lf 12550824099)) (node (lf 48934106587159) (lf 1103472078591655956) (lf 48934106587159) (lf 48934106587159)) (node (lf 991345) (lf 792714903646765076) (lf 991345) (lf 991345))) (node (node (lf 8043618171440365453450) (lf 1080980468130512980) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953542815) (lf 963872581684478010) (lf 12953542815) (lf 12953542815)) (node (lf 14832853149) (lf 1103509466550960216) (lf 14832853149) (lf 14832853149)) (node (lf 3244331) (lf 882790194729222170) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597573) (lf 3424613) (lf 8560118003799113007142) (lf 1597573)) (node (lf 3825524773) (lf 9150449837458353291292) (lf 3825524773) (lf 3825524773)) (node (lf 57729796874311) (lf 1117012562409111624) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258185) (lf 6789194527430081380360) (lf 7047258185) (lf 7047258185))) (node (node (lf 95118293049477) (lf 1080949679992307723) (lf 909834882237677636) (lf 95118293049477)) (node (lf 1433647) (lf 1080958476085690412) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 8634103167064992415834) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 6125057699778824273932) (lf 679987) (lf 679987))) (node (node (lf 5704491029) (lf 1026926274868150283) (lf 5704491029) (lf 5704491029)) (node (lf 12416639143) (lf 954863183406465078) (lf 12416639143) (lf 12416639143)) (node (lf 122609976631447) (lf 134700509823002) (lf 122609976631447) (lf 122609976631447)) (node (lf 3211529) (lf 8560199058696801173524) (lf 3211529) (lf 3211529))) (node (node (lf 990895282651873420) (lf 1117012562409111563) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362477601) (lf 1053947873035092032) (lf 4362477601) (lf 4362477601)) (node (lf 1827023) (lf 8559919828922833928200) (lf 1827023) (lf 1827023)) (node (lf 3359031) (lf 96762392346656) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 6789194546121779052586) (lf 4630585349)) (node (lf 7046897713) (lf 8634031075386093895708) (lf 7046897713) (lf 7046897713)) (node (lf 99135754527523827993837576) (lf 8855392030659290234956) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1630363545428901930) (lf 8560172030501967134728) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1187979) (lf 1026915279751708683) (lf 999907975236288582) (lf 1187979)) (node (lf 1958063) (lf 8412679162496524402732) (lf 1958063) (lf 1958063)) (node (lf 6107619411) (lf 1103463281693196296) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 7969876222341210996748) (lf 2023543) (lf 2023543))) (node (node (lf 14429905047) (lf 116553870278667) (lf 14429905047) (lf 14429905047)) (node (lf 4362543159) (lf 9150611981338590085174) (lf 4362543159) (lf 4362543159)) (node (lf 1549287205854937160) (lf 1103500666968145956) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3195157) (lf 7231952421693516349462) (lf 3195157) (lf 3195157))) (node (node (lf 35736342749213) (lf 1080992562758418538) (lf 35736342749213) (lf 35736342749213)) (node (lf 15235342531) (lf 8855392024062220468288) (lf 15235342531) (lf 15235342531)) (node (lf 15772459235) (lf 6124994647185017716744) (lf 15772459235) (lf 15772459235)) (node (lf 3211591) (lf 7453232293481722200100) (lf 3211591) (lf 3211591)))) (node (node (node (lf 73735) (lf 3473785) (lf 7969876242132420296752) (lf 73735)) (node (lf 129205167022243) (lf 9150638988642703196188) (lf 129205167022243) (lf 129205167022243)) (node (lf 8634058124478226456714) (lf 8412679184486756958292) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 61030076833871) (lf 5682263784414951669772) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1140957193) (lf 1026920777309929483) (lf 1140957193) (lf 1140957193)) (node (lf 132503030833297) (lf 837769591081353270) (lf 132503030833297) (lf 132503030833297)) (node (lf 48933972254741) (lf 1103464381473275916) (lf 48933972254741) (lf 48933972254741)) (node (lf 13872496543862660726840) (lf 8559982885914686996500) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 118759605043336) (lf 136348770959432) (lf 118759605043336) (lf 118759605043336)) (node (lf 12685107371) (lf 963872580610621498) (lf 12685107371) (lf 12685107371)) (node (lf 1558297154224209946) (lf 1103492971728814136) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3490077) (lf 972862187813208090) (lf 3490077) (lf 3490077))) (node (node (lf 12013854883) (lf 8855211860285916020764) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 9150611986836148224064) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108474425509) (lf 792708304429383688) (lf 128108474425509) (lf 128108474425509)) (node (lf 3260753) (lf 828752496758816804) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548869) (lf 3473755) (lf 7305676356389798494246) (lf 548869)) (node (lf 1368103) (lf 8633913981795782049820) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 1080980466318344264) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755045) (lf 7305658325498614562824) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1400971) (lf 85771235688476) (lf 909828285167910968) (lf 1400971)) (node (lf 103915460059301) (lf 8412580083304722071596) (lf 103915460059301) (lf 103915460059301)) (node (lf 120960037978252) (lf 8855419057754612645974) (lf 120960037978252) (lf 120960037978252)) (node (lf 7583965233) (lf 6789095450437302304780) (lf 7583965233) (lf 7583965233))) (node (node (lf 10134659219) (lf 1116994971498381370) (lf 10134659219) (lf 10134659219)) (node (lf 169328549183524) (lf 981884780365283382) (lf 169328549183524) (lf 169328549183524)) (node (lf 47834326425623) (lf 1103489670777962516) (lf 47834326425623) (lf 47834326425623)) (node (lf 3187075) (lf 7453313349478921994260) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236557) (lf 117656804704342) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581231) (lf 8855464078357723643962) (lf 1581231) (lf 1581231)) (node (lf 14832804045) (lf 5682227753418909384712) (lf 14832804045) (lf 14832804045)) (node (lf 3375405) (lf 891797393983979546) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597575) (lf 3359079) (lf 882796791798988838) (lf 1597575)) (node (lf 3288653833) (lf 981870486714122268) (lf 3288653833) (lf 3288653833)) (node (lf 57729259986953) (lf 1117018059967332424) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032777) (lf 792708306576998408) (lf 8121032777) (lf 8121032777))) (node (node (lf 6346382602072256233604) (lf 1116978477548142603) (lf 999906875724660804) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 918828888829296684) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 1080983764853375066) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 6789149493632830849036) (lf 2007251) (lf 2007251))) (node (node (lf 14295408787) (lf 1053947874981527616) (lf 14295408787) (lf 14295408787)) (node (lf 135802102669479) (lf 8043744286519220420662) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 134702522892320) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178765) (lf 8560289130689348747284) (lf 3178765) (lf 3178765))) (node (node (lf 2214846491) (lf 1080989264223535204) (lf 2214846491) (lf 2214846491)) (node (lf 106115557171377) (lf 7896125303430559924288) (lf 106115557171377) (lf 106115557171377)) (node (lf 14967038159) (lf 666607513789169672) (lf 14967038159) (lf 14967038159)) (node (lf 3391803) (lf 107757508788256) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 7453367404769078444074) (lf 4630683653)) (node (lf 10920940896786177097736) (lf 8412679153700431380508) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 99739700883462732043010058) (lf 963882477289128012) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411962027) (lf 7969885227341442498568) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695889) (lf 1080958476085461003) (lf 8781695123058330501190) (lf 1695889)) (node (lf 62126769446959) (lf 8412697176895033917484) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430150867) (lf 1103472077786349576) (lf 14430150867) (lf 14430150867)) (node (lf 7986798679) (lf 7969903243938975268876) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563860629) (lf 117657073008712) (lf 14563860629) (lf 14563860629)) (node (lf 991289) (lf 8855491097756464660534) (lf 991289) (lf 991289)) (node (lf 14564384981) (lf 1103475378334548006) (lf 14564384981) (lf 14564384981)) (node (lf 3227927) (lf 7969876227838769135638) (lf 3227927) (lf 3227927))) (node (node (lf 10625612834976808796176) (lf 1117021359777448042) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1613893) (lf 963875880219361344) (lf 1613893) (lf 1613893)) (node (lf 15772442787) (lf 7305586267904576503816) (lf 15772442787) (lf 15772442787)) (node (lf 3342663) (lf 8560036937906308562980) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122439) (lf 3219847) (lf 8560181059691454447664) (lf 1122439)) (node (lf 8633913990596238000266) (lf 7822239236948668891180) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388921925) (lf 981901273845153876) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503521126143398363182) (lf 6272559594774731063308) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 2214731785) (lf 1080963975456096310) (lf 2214731785) (lf 2214731785)) (node (lf 1080961229026328720) (lf 8633913996089433210934) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1531270608053633044) (lf 1103473177566429196) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1121531563521933496) (lf 882786895388737556) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 50031738740763) (lf 1080976070084001868) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550758555) (lf 1053944574500208698) (lf 12550758555) (lf 12550758555)) (node (lf 122610245066955) (lf 1103509464403476536) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244321) (lf 8560027925209495666714) (lf 3244321) (lf 3244321))) (node (node (lf 8338730055520019054755) (lf 819740898920677404) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289221) (lf 8855491103254022799424) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099005867797004452) (lf 74772159660040) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3391829) (lf 7305793448880598712356) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286731) (lf 3211615) (lf 8191147093527231856678) (lf 286731)) (node (lf 30239724199971) (lf 7527136358968959959068) (lf 30239724199971) (lf 30239724199971)) (node (lf 117661100425350) (lf 117654589980744) (lf 117661100425350) (lf 117661100425350)) (node (lf 7584161895) (lf 8191102041038283653128) (lf 7584161895) (lf 7584161895))) (node (node (lf 80999653353768227677749252) (lf 963856091224653852) (lf 8560289150480558047288) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 9150449846254446313516) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 8855464093750886432854) (lf 6376005711) (lf 6376005711)) (node (lf 132507124957360) (lf 7969687071156861091852) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 10403111059) (lf 918839886428602432) (lf 10403111059) (lf 10403111059)) (node (lf 169328549068820) (lf 1080963973643829302) (lf 169328549068820) (lf 169328549068820)) (node (lf 103367511432038939215151126) (lf 1103473178237517846) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3318163) (lf 7453367392674450538516) (lf 3318163) (lf 3318163))) (node (node (lf 1279039888305586188) (lf 1117010363385823243) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1532079) (lf 9150639005135377612858) (lf 1532079) (lf 1532079)) (node (lf 12913148743045081579550) (lf 6272523563778688778248) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522861) (lf 90165322481696) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335443) (lf 3539303) (lf 891803991053746214) (lf 1335443)) (node (lf 7046750217) (lf 1116978477548503068) (lf 7046750217) (lf 7046750217)) (node (lf 57730333745221) (lf 1080992560946430024) (lf 57730333745221) (lf 57730333745221)) (node (lf 16108036324) (lf 7453313342881852227592) (lf 16108036324) (lf 16108036324))) (node (node (lf 7527046286980775231620) (lf 837764098019508268) (lf 8781623064364780814404) (lf 7527046286980775231620)) (node (lf 11879702695) (lf 7896161321232462676012) (lf 11879702695) (lf 11879702695)) (node (lf 12396576851988690042896) (lf 1080989262411513956) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023603) (lf 7453250294686092181516) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 1080969473014235200) (lf 1237015) (lf 1237015)) (node (lf 16577388711) (lf 9150548930943806783542) (lf 16577388711) (lf 16577388711)) (node (lf 9076770979996205891734) (lf 134704670638112) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293453) (lf 6125057705276382412822) (lf 3293453) (lf 3293453))) (node (node (lf 6375596059) (lf 128649974824971) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 8633995066380284166208) (lf 5033730115) (lf 5033730115)) (node (lf 1818844) (lf 7231790284410349322248) (lf 1818844) (lf 1818844)) (node (lf 3522875) (lf 1044943972181000224) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221568645) (lf 3473779) (lf 8781541985277836836906) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 981870487519576092) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 113813212455107) (lf 1026932872072429644) (lf 113813212455107) (lf 113813212455107)) (node (lf 130857656139946) (lf 909801896888844296) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1302663) (lf 837769595577647158) (lf 1302663) (lf 1302663)) (node (lf 62126769446957) (lf 9150566939844758159404) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698602707) (lf 1103483072902791176) (lf 14698602707) (lf 14698602707)) (node (lf 16712130775) (lf 6051225691885624573972) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416360585) (lf 9060532296) (lf 12416360585) (lf 12416360585)) (node (lf 16711688377) (lf 7527136375461634375738) (lf 16711688377) (lf 16711688377)) (node (lf 16711885013) (lf 134701315129382) (lf 16711885013) (lf 16711885013)) (node (lf 3195163) (lf 8560181045397803286550) (lf 3195163) (lf 3195163))) (node (node (lf 2617548835) (lf 7084324429206577840156) (lf 2617548835) (lf 2617548835)) (node (lf 46734412161093) (lf 8412697187890150195264) (lf 46734412161093) (lf 46734412161093)) (node (lf 55531981545509) (lf 6125012661583527231496) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244363) (lf 6789194542823244169252) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 105562176487435) (lf 972874282441506864) (lf 1122313)) (node (lf 26941055131661) (lf 8855256905078282829868) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495239061920104516) (lf 1026937270118940756) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507192090799) (lf 7305577262904345001996) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5436088337) (lf 864793392365174842) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 7527136373262611120182) (lf 1466419) (lf 1466419)) (node (lf 121510599237829) (lf 1103490769752735756) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007229) (lf 7305649324896429572116) (lf 2007229) (lf 2007229))) (node (node (lf 87421711769747) (lf 963886877550231636) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685107373) (lf 9150503897146556252218) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253867210) (lf 1103500669115629636) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227943) (lf 6789167515727921758234) (lf 3227943) (lf 3227943))) (node (node (lf 368677) (lf 8043600157037493141532) (lf 368677) (lf 368677)) (node (lf 954875284410613892) (lf 963882476215304264) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029942616135) (lf 6272631650169745866760) (lf 61029942616135) (lf 61029942616135)) (node (lf 3539285) (lf 7453376408669798318116) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1106053) (lf 3342687) (lf 7453313359374526644262) (lf 1106053)) (node (lf 100066766635142) (lf 8412580074508629049372) (lf 100066766635142) (lf 100066766635142)) (node (lf 48933166964805) (lf 1026940568519524424) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129454227529) (lf 6789167505832317108232) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 95117487743109) (lf 1026906483658555403) (lf 7969885260326791331908) (lf 95117487743109)) (node (lf 792728653582860428) (lf 981879282807144492) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 8855491115348650704982) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 882782497342226444) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 963875882702389312) (lf 14161240211) (lf 14161240211)) (node (lf 11437512781245968695318) (lf 9150503894947532996662) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 122610110881943) (lf 1103472078994309146) (lf 122610110881943) (lf 122610110881943)) (node (lf 3514795) (lf 7969885233938512265236) (lf 3514795) (lf 3514795))) (node (node (lf 103914386137229) (lf 119853613269003) (lf 103914386137229) (lf 103914386137229)) (node (lf 864793395251757214) (lf 963875879145504832) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 14967070935) (lf 7305541231908302716936) (lf 14967070935) (lf 14967070935)) (node (lf 3424565) (lf 91264834125856) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1089541) (lf 3457387) (lf 8781541983078813581350) (lf 1089541)) (node (lf 3825508361) (lf 7896161312436369653788) (lf 3825508361) (lf 3825508361)) (node (lf 48933703852041) (lf 8043735291414593568844) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925227) (lf 7305793433487435923464) (lf 1925227) (lf 1925227))) (node (node (lf 385055) (lf 918828891312324652) (lf 8191264204709729747014) (lf 385055)) (node (lf 1433771) (lf 8634031084182186917932) (lf 1433771) (lf 1433771)) (node (lf 12396716465226405969936) (lf 1117021358502264934) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1108019663920054450) (lf 7453313345080875483148) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 84023517546408279781031942) (lf 112155286896647) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1515577) (lf 8855419040162426601526) (lf 1515577) (lf 1515577)) (node (lf 48934106603593) (lf 1103489671851704356) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244303) (lf 6789149499130388987926) (lf 3244303) (lf 3244303))) (node (node (lf 14966579355) (lf 136347495743495) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 8043735284817523802176) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 8191020976244990836744) (lf 6913040483) (lf 6913040483)) (node (lf 3195205) (lf 6494001601647080685604) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 3375481) (lf 8560118009296671146032) (lf 11074183301)) (node (lf 129204361732267) (lf 9150611967044938924060) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314784459) (lf 8855491109851092566092) (lf 129207314784459) (lf 129207314784459)) (node (lf 1957999) (lf 1071931485487497224) (lf 1957999) (lf 1957999))) (node (node (lf 1695903) (lf 918834388870463542) (lf 1695903) (lf 1695903)) (node (lf 132503030849709) (lf 1116987273641771052) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569875) (lf 134699301863432) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 7231817312605183361044) (lf 16577650871) (lf 16577650871))) (node (node (lf 101165137297544) (lf 131950455947336) (lf 101165137297544) (lf 101165137297544)) (node (lf 172627285393450) (lf 8855301948771138011194) (lf 172627285393450) (lf 172627285393450)) (node (lf 1794139) (lf 1103489672657010736) (lf 1794139) (lf 1794139)) (node (lf 3375389) (lf 828746997589868570) (lf 3375389) (lf 3375389))) (node (node (lf 11476967587) (lf 7895981168451274506268) (lf 11476967587) (lf 11476967587)) (node (lf 55530505150469) (lf 9150566950839874437184) (lf 55530505150469) (lf 55530505150469)) (node (lf 13134550210374361710628) (lf 7453178234893030866952) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3490125) (lf 7969786163542802956324) (lf 3490125) (lf 3490125)))) (node (node (node (lf 79174032212100) (lf 774704907143184412) (lf 7453367412465659838520) (lf 79174032212100)) (node (lf 1351106279510458404) (lf 8412553061706957799468) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 121509793849541) (lf 1053958868151615572) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943791) (lf 8191020978444014092300) (lf 16040943791) (lf 16040943791))) (node (node (lf 11879456905) (lf 954865384912748602) (lf 11879456905) (lf 11879456905)) (node (lf 3959873587) (lf 8412580088802280210486) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406036) (lf 1103509461450686476) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023663) (lf 7305658332095684329492) (lf 2023663) (lf 2023663))) (node (node (lf 120409073868947) (lf 116557293076564) (lf 120409073868947) (lf 120409073868947)) (node (lf 12684992669) (lf 8634031091878768312378) (lf 12684992669) (lf 12684992669)) (node (lf 999919527894007962) (lf 1103512763877933126) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424553) (lf 7453313352777456877594) (lf 3424553) (lf 3424553))) (node (node (lf 125905692565667) (lf 8855256896282189807644) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276964839556) (lf 1053954470104891464) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61029808365607) (lf 7453223270889304653832) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490135) (lf 8560181053094384680996) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 6494019617145101828134) (lf 90117)) (node (lf 125355399856260) (lf 8043618171436002656284) (lf 125355399856260) (lf 125355399856260)) (node (lf 56630687899719) (lf 1026937269984591944) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214755541699262988326) (lf 6494001586253917896712) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 614411) (lf 864776894657298443) (lf 7969885253729721565240) (lf 614411)) (node (lf 97318390292645) (lf 7822284272944942678060) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713499443340) (lf 9150666041026793046100) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584210993) (lf 6125012663782550487052) (lf 7584210993) (lf 7584210993))) (node (node (lf 3422724115) (lf 1080966172666970123) (lf 3422724115) (lf 3422724115)) (node (lf 12550824083) (lf 918834384642572342) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 1103473178103300116) (lf 52232775721031) (lf 52232775721031)) (node (lf 991297) (lf 8560081965106489327636) (lf 991297) (lf 991297))) (node (node (lf 8043618172539877081226) (lf 1117009263874179083) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1581243) (lf 8855401027962940342330) (lf 1581243) (lf 1581243)) (node (lf 1810645) (lf 1103509466953613406) (lf 1810645) (lf 1810645)) (node (lf 3260715) (lf 7969876230037792391194) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1138823) (lf 3457381) (lf 8781478932684030279718) (lf 1138823)) (node (lf 2617548809) (lf 918820090991411228) (lf 2617548809) (lf 2617548809)) (node (lf 44535120453641) (lf 125351171489864) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642313) (lf 7231916385199915925512) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112710479093893) (lf 1080949681804935196) (lf 7969903274725300846660) (lf 112710479093893)) (node (lf 3288719403) (lf 1116987273641525292) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 8855464095949909688410) (lf 16040714443) (lf 16040714443)) (node (lf 1666396739890462770) (lf 6493992581253686394892) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5704425477) (lf 1026926277485690944) (lf 5704425477) (lf 5704425477)) (node (lf 12416639127) (lf 8634031089679745056822) (lf 12416639127) (lf 12416639127)) (node (lf 135804653068487) (lf 1103509462390210586) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227913) (lf 972858889278717972) (lf 3227913) (lf 3227913))) (node (node (lf 8117414155484147122316) (lf 1117012563684425818) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559225) (lf 1080969471201968192) (lf 12953559225) (lf 12953559225)) (node (lf 1826975) (lf 8781280757807751200776) (lf 1826975) (lf 1826975)) (node (lf 3408183) (lf 891813885987192864) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409392645) (lf 3309935) (lf 7305739408983605051434) (lf 1409392645)) (node (lf 7046832137) (lf 8855392004271011168284) (lf 7046832137) (lf 7046832137)) (node (lf 1663051) (lf 9150539935839179931724) (lf 1663051) (lf 1663051)) (node (lf 1630361895557480490) (lf 8781532959386884407304) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1187975) (lf 94564845453323) (lf 1044943972181082182) (lf 1187975)) (node (lf 1450033) (lf 8634040091381441675308) (lf 1450033) (lf 1450033)) (node (lf 5839151171) (lf 1103464381204840456) (lf 5839151171) (lf 5839151171)) (node (lf 8121147495) (lf 891789697402585100) (lf 8121147495) (lf 8121147495))) (node (node (lf 118209782145171) (lf 116557561364552) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120639543) (lf 1053942375477198902) (lf 8120639543) (lf 8120639543)) (node (lf 1549304248486494280) (lf 1103503965503078436) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3227925) (lf 8560117995003019984918) (lf 3227925) (lf 3227925))) (node (node (lf 10625612834976808796176) (lf 1117021358502264839) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161633475) (lf 9150539929242110165056) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 6493929528659879837704) (lf 15369789635) (lf 15369789635)) (node (lf 3227975) (lf 747687703466000420) (lf 3227975) (lf 3227975)))) (node (node (node (lf 188423) (lf 3506553) (lf 7453376415266868084784) (lf 188423)) (node (lf 6862972516324592599178) (lf 9150666010240467468316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634058123378647646346) (lf 8634040113371674230868) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 61030076833839) (lf 666609712812425228) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 2214731789) (lf 1053942377423388726) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607889) (lf 7822257256844736544822) (lf 132504104607889) (lf 132504104607889)) (node (lf 1531272257522516036) (lf 1103466580496564236) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905775456441) (lf 738671705165398036) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269787) (lf 981896878281670732) (lf 1269787) (lf 1269787)) (node (lf 12685107355) (lf 981886979388538938) (lf 12685107355) (lf 12685107355)) (node (lf 1558295504352788506) (lf 134702523088952) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522845) (lf 6272631660065350516762) (lf 3522845) (lf 3522845))) (node (node (lf 15235080355) (lf 9150359765465805717532) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311491) (lf 1053947873035337792) (lf 125907840311491) (lf 125907840311491)) (node (lf 125909316706469) (lf 828737101985218568) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293521) (lf 7969822192339821985828) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 155655) (lf 3490139) (lf 6789194543922755797030) (lf 155655)) (node (lf 3691307043) (lf 8855274910680699322396) (lf 3691307043) (lf 3691307043)) (node (lf 98531217821735768159698950) (lf 1117009263874179144) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273498697) (lf 7453232278088559411208) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1663115) (lf 918820095219302428) (lf 8560199078488010473528) (lf 1663115)) (node (lf 95119232770189) (lf 864785693300752428) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 9150566962934502342742) (lf 1695823) (lf 1695823)) (node (lf 13577312605488242360368) (lf 7231817308207136849932) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10403094675) (lf 105562176553024) (lf 10403094675) (lf 10403094675)) (node (lf 169328549183508) (lf 1026920777310076982) (lf 169328549183508) (lf 169328549183508)) (node (lf 52232641372183) (lf 134700107169812) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 828743700665794580) (lf 3195139) (lf 3195139))) (node (node (lf 15944730714125) (lf 117654589980683) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581215) (lf 9150611983537613340730) (lf 1581215) (lf 1581215)) (node (lf 14832803997) (lf 630578716770140168) (lf 14832803997) (lf 14832803997)) (node (lf 3440941) (lf 8560181047596826542106) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1204363) (lf 3408231) (lf 7969876236634862157862) (lf 1204363)) (node (lf 7046832167) (lf 1026906483658915868) (lf 7046832167) (lf 7046832167)) (node (lf 48933703852101) (lf 128649974825032) (lf 48933703852101) (lf 48933703852101)) (node (lf 136905372803301) (lf 8560081958509419560968) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7526974222789667537028) (lf 1116978478823964700) (lf 1044942872669454404) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 8633995055385167888428) (lf 7449468971) (lf 7449468971)) (node (lf 1071978770998051014) (lf 1117012562409209946) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007219) (lf 7305658327697637818380) (lf 2007219) (lf 2007219))) (node (node (lf 14295474325) (lf 1053947873035026443) (lf 14295474325) (lf 14295474325)) (node (lf 12282388631) (lf 8412679167994082541622) (lf 12282388631) (lf 12282388631)) (node (lf 9076798002144061571270) (lf 134703328296992) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195149) (lf 8781695095570539806740) (lf 3195149) (lf 3195149))) (node (node (lf 2214846487) (lf 1117018059967332359) (lf 2214846487) (lf 2214846487)) (node (lf 106115490054320) (lf 8043699256020504772672) (lf 106115490054320) (lf 106115490054320)) (node (lf 14967087321) (lf 6124985639985762959368) (lf 14967087321) (lf 14967087321)) (node (lf 3440955) (lf 909835981346619424) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9463472261) (lf 3359091) (lf 8560172049193664806954) (lf 9463472261)) (node (lf 10920940896786848186376) (lf 963856089010061340) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 99740291179273090748661770) (lf 9150548943038434689100) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411765419) (lf 8191246156226359771144) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1302667) (lf 1116987274648551468) (lf 999910174259544138) (lf 1302667)) (node (lf 4362477613) (lf 981879283612598316) (lf 4362477613) (lf 4362477613)) (node (lf 14698586323) (lf 1103473177297993736) (lf 14698586323) (lf 14698586323)) (node (lf 7986798647) (lf 8560199054298754662412) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416376969) (lf 119856096297032) (lf 12416376969) (lf 12416376969)) (node (lf 12953526455) (lf 9150639002936354357302) (lf 12953526455) (lf 12953526455)) (node (lf 16711885015) (lf 1103478676869480486) (lf 16711885015) (lf 16711885015)) (node (lf 3277079) (lf 8560172038198548529174) (lf 3277079) (lf 3277079))) (node (node (lf 1297071879269629968) (lf 1117024657037197323) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 42336097181763) (lf 8634040102376557953088) (lf 42336097181763) (lf 42336097181763)) (node (lf 1053967672365564066) (lf 675614716265152520) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 3408201) (lf 6494019616045590200356) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1237127) (lf 3416479) (lf 8781541988576371720240) (lf 1237127)) (node (lf 8633913991695749628042) (lf 7896026213243641315372) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388921869) (lf 8634058127770183745620) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503516619794991923246) (lf 6493920523659648335884) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3288473609) (lf 1116992772206690358) (lf 3288473609) (lf 3288473609)) (node (lf 8855301943827497320592) (lf 8855274924974350483510) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1531272257522401300) (lf 1103475376589717516) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1121531563521802424) (lf 891794094777696276) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 85231410240267290920763402) (lf 1117004865827602439) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 102816351084699) (lf 1080966172667084858) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066907) (lf 1103512762938409016) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277089) (lf 6789149501329412243482) (lf 3277089) (lf 3277089))) (node (node (lf 1351717) (lf 7527091322972686172188) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 9150639008433912496192) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099004218327990436) (lf 999873890375434248) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424597) (lf 882795692287361060) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548875) (lf 3244383) (lf 8560081975002093977638) (lf 548875)) (node (lf 88859811120685952352403462) (lf 7822284264148849655836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117661570228358) (lf 1053959967663112264) (lf 117661570228358) (lf 117661570228358)) (node (lf 66527500755017) (lf 8560036922513145774088) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81000833945388945089052676) (lf 963856087935844363) (lf 8781695115361749106744) (lf 81000833945388945089052676)) (node (lf 103915728511117) (lf 918828887084433452) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449747535) (lf 9150611998930776129622) (lf 7449747535) (lf 7449747535)) (node (lf 16175186096) (lf 738667307118886924) (lf 16175186096) (lf 16175186096))) (node (node (lf 12013723795) (lf 954868683179196480) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 1116992771199664182) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 1103483073842315286) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326211) (lf 882786896194338836) (lf 3326211) (lf 3326211))) (node (node (lf 86322065875085) (lf 1117010364661170262) (lf 86322065875085) (lf 86322065875085)) (node (lf 1532063) (lf 9150666026733141884986) (lf 1532063) (lf 1532063)) (node (lf 1576312102422429726) (lf 6493884492663606050824) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3309873) (lf 1044925280483049504) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597587) (lf 3359083) (lf 7969885243834116915238) (lf 1597587)) (node (lf 3825606693) (lf 7822338307344378200092) (lf 3825606693) (lf 3825606693)) (node (lf 48933166948361) (lf 1117021358502264904) (lf 48933166948361) (lf 48933166948361)) (node (lf 16644907236) (lf 828737103596027912) (lf 16644907236) (lf 16644907236))) (node (node (lf 253969) (lf 864785690750451723) (lf 8560289157077627813956) (lf 253969)) (node (lf 1450159) (lf 8043735273822407524396) (lf 1450159) (lf 1450159)) (node (lf 101553901283135817486237712) (lf 1117018059967348836) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859795) (lf 792710505600253964) (lf 1859795) (lf 1859795))) (node (node (lf 10256632915856606773254) (lf 1116998269764829248) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16577388695) (lf 8412697182392592056374) (lf 16577388695) (lf 16577388695)) (node (lf 9076798002144061472918) (lf 1103473179177041956) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326221) (lf 6789140491931134230550) (lf 3326221) (lf 3326221))) (node (node (lf 6375596055) (lf 128652189450342) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 8855355995265201438784) (lf 5033746499) (lf 5033746499)) (node (lf 1818840) (lf 7305577260705321746440) (lf 1818840) (lf 1818840)) (node (lf 3350935) (lf 1071965570347876384) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3506547) (lf 7231952435987167510576) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 8855419025868775440412) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416455883) (lf 9150611993433217990732) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857655943338) (lf 972852292208951304) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1433735) (lf 864791193073483830) (lf 1433735) (lf 1433735)) (node (lf 7583834161) (lf 1026915279886385196) (lf 7583834161) (lf 7583834161)) (node (lf 14430134467) (lf 1103489669972656136) (lf 14430134467) (lf 14430134467)) (node (lf 16712130743) (lf 6125012668180596998164) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563844233) (lf 6845693963) (lf 14563844233) (lf 14563844233)) (node (lf 136352328261814) (lf 7822284280641524072506) (lf 136352328261814) (lf 136352328261814)) (node (lf 1777877) (lf 1103509463195516966) (lf 1777877) (lf 1777877)) (node (lf 3244315) (lf 1044917583902015510) (lf 3244315) (lf 3244315))) (node (node (lf 2885984291) (lf 774704902646890524) (lf 2885984291) (lf 2885984291)) (node (lf 55530505183301) (lf 981890278728876096) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139018789) (lf 6789095448238279049224) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342667) (lf 7305703376888051138596) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4899086345) (lf 112159246352395) (lf 1044931877553176624) (lf 4899086345)) (node (lf 24741897609229) (lf 9150404810258172526636) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920104460) (lf 8634103163766457532500) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175194319) (lf 7453151215494289850380) (lf 16175194319) (lf 16175194319))) (node (node (lf 5436219409) (lf 102263910105146) (lf 5436219409) (lf 5436219409)) (node (lf 450611) (lf 7822284278442500816950) (lf 450611) (lf 450611)) (node (lf 119311307415701) (lf 1103492968776024076) (lf 119311307415701) (lf 119311307415701)) (node (lf 1810621) (lf 738671708118220820) (lf 1810621) (lf 1810621))) (node (node (lf 102815008792731) (lf 963886874261880843) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107357) (lf 7896161328929044070458) (lf 12685107357) (lf 12685107357)) (node (lf 999920078253867162) (lf 1103509465208782916) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260711) (lf 7305703371390492999706) (lf 3260711) (lf 3260711))) (node (node (lf 6778363941) (lf 8412535038512355262492) (lf 6778363941) (lf 6778363941)) (node (lf 1026932878448541828) (lf 981896874993221704) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029942616103) (lf 6493992579054663139336) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359063) (lf 891802891542118436) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 828753596270444582) (lf 1138821)) (node (lf 100067236438150) (lf 864776897207730204) (lf 100067236438150) (lf 100067236438150)) (node (lf 57729259987013) (lf 119853613269064) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161893) (lf 7231889363602151653384) (lf 7584161893) (lf 7584161893))) (node (node (lf 95118293082253) (lf 85770967498780) (lf 8191246189211708604484) (lf 95118293082253)) (node (lf 846773498580123788) (lf 1026915279751938092) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6375989319) (lf 9150639020528540401750) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 891789696731185164) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 981890277923356683) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104703966975552176150) (lf 7896161326730020814902) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804250415303) (lf 1103473178505953306) (lf 135804250415303) (lf 135804250415303)) (node (lf 3547567) (lf 8560181044298291658772) (lf 3547567) (lf 3547567))) (node (node (lf 846763051944411276) (lf 1053962168901124186) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581121) (lf 981890277923422272) (lf 1581121) (lf 1581121)) (node (lf 14967070927) (lf 7453115184498247565320) (lf 14967070927) (lf 14967070927)) (node (lf 3473717) (lf 891806189405683744) (lf 3473717) (lf 3473717)))) (node (node (node (lf 872488965) (lf 3506539) (lf 972868784883367974) (lf 872488965)) (node (lf 7046897701) (lf 8043735265026314502172) (lf 7046897701) (lf 7046897701)) (node (lf 57729796874249) (lf 8412670172889455689804) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076604459) (lf 882780299124572168) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647199) (lf 954857688331354156) (lf 8560199086184591867974) (lf 647199)) (node (lf 16040452267) (lf 8855392013067104190508) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1117024657037197414) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 828739302619283468) (lf 2040053) (lf 2040053))) (node (node (lf 10671546515) (lf 112159514787912) (lf 10671546515) (lf 10671546515)) (node (lf 4362543159) (lf 9150566945342316298294) (lf 4362543159) (lf 4362543159)) (node (lf 66526426882133) (lf 1103490771363348516) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260687) (lf 7305658333195195957270) (lf 3260687) (lf 3260687))) (node (node (lf 1302679) (lf 136348502524006) (lf 1302679) (lf 1302679)) (node (lf 15235326147) (lf 8412670166292385923136) (lf 15235326147) (lf 15235326147)) (node (lf 7181475939) (lf 8559955857719852957704) (lf 7181475939) (lf 7181475939)) (node (lf 3227973) (lf 6789149506826970382372) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 3408249) (lf 7305793455477668479024) (lf 13221666949)) (node (lf 129204227498147) (lf 1080949679992913948) (lf 129204227498147) (lf 129204227498147)) (node (lf 129207314768067) (lf 9150639015030982262860) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856929895) (lf 8560262102494514708488) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695919) (lf 954863182198259723) (lf 1695919) (lf 1695919)) (node (lf 132504104607919) (lf 9150638997438796218412) (lf 132504104607919) (lf 132504104607919)) (node (lf 8043744303020015894674) (lf 1103509461182251016) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2039929) (lf 7305604288900155785236) (lf 2039929) (lf 2039929))) (node (node (lf 118757323341960) (lf 131950724382792) (lf 118757323341960) (lf 118757323341960)) (node (lf 172627285393434) (lf 9150449853951027707962) (lf 172627285393434) (lf 172627285393434)) (node (lf 52232909840411) (lf 1103509463866605616) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391773) (lf 882790193923620890) (lf 3391773) (lf 3391773))) (node (node (lf 12013838499) (lf 8412490002516081475612) (lf 12013838499) (lf 12013838499)) (node (lf 97926090784102505085681668) (lf 1026926275002662976) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1603336999258325028) (lf 693629114774667272) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178833) (lf 8560081973902582349860) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1138699) (lf 819740897712504843) (lf 882806687403638840) (lf 1138699)) (node (lf 11068262641749675245580) (lf 8855274919476792344620) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 112713566560397) (lf 1080980466318491732) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080995317913600174) (lf 8559955859918876213260) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 96766755176584) (lf 1026922976333217803) (lf 96766755176584) (lf 96766755176584)) (node (lf 12550856883) (lf 864791190858891318) (lf 12550856883) (lf 12550856883)) (node (lf 9003002017000365523092) (lf 1103512759985618956) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023647) (lf 747678907372978196) (lf 2023647) (lf 2023647))) (node (node (lf 6862900449933387776138) (lf 116555078336523) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 864795044787617948) (lf 8855392020763685584954) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1810651) (lf 1103509465611436106) (lf 1810651) (lf 1810651)) (node (lf 3457321) (lf 828746999200677914) (lf 3457321) (lf 3457321))) (node (node (lf 125905692565637) (lf 9150404801462079504412) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 1080976068271767624) (lf 1630279) (lf 1630279)) (node (lf 65428391780423) (lf 738665111048454152) (lf 65428391780423) (lf 65428391780423)) (node (lf 3178841) (lf 8781541981979301953572) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 6789167522324991524902) (lf 155653)) (node (lf 1026915284114751620) (lf 8412553052910864777244) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98530627489893313900199942) (lf 116555078336584) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 6789149491433807593480) (lf 1908841) (lf 1908841))) (node (node (lf 1155211) (lf 864776899690758172) (lf 8560181064089500958776) (lf 1155211)) (node (lf 103915728511147) (lf 7896071249239915102252) (lf 103915728511147) (lf 103915728511147)) (node (lf 120960038027404) (lf 8412697199984778100822) (lf 120960038027404) (lf 120960038027404)) (node (lf 62129856716849) (lf 6272586616372495335436) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5570207763) (lf 1080966174479351866) (lf 5570207763) (lf 5570207763)) (node (lf 837769598262853778) (lf 954863182198407222) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52232775720983) (lf 1103475377126588436) (lf 52232775720983) (lf 52232775720983)) (node (lf 925761) (lf 7231952420594004721684) (lf 925761) (lf 925761))) (node (node (lf 1286173) (lf 1117009265149542484) (lf 1286173) (lf 1286173)) (node (lf 12953510047) (lf 9150548933142830039098) (lf 12953510047) (lf 12953510047)) (node (lf 1810637) (lf 1103512766159634536) (lf 1810637) (lf 1810637)) (node (lf 3309867) (lf 8560172040397571784730) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204359) (lf 3506533) (lf 7305793449980110340134) (lf 1204359)) (node (lf 7046750245) (lf 954848888547246108) (lf 7046750245) (lf 7046750245)) (node (lf 57730333745223) (lf 1053967664244621384) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121098345) (lf 7305703361494888349704) (lf 8121098345) (lf 8121098345))) (node (node (lf 112711552835717) (lf 1116978477548142599) (lf 8560199085085080240196) (lf 112711552835717)) (node (lf 3288719399) (lf 7822338316140471222316) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 9150612001129799385178) (lf 14966972615) (lf 14966972615)) (node (lf 2023669) (lf 7453223273088327909388) (lf 2023669) (lf 2023669))) (node (node (lf 10182981046450943836164) (lf 105559961894923) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16577405111) (lf 8855392018564662329398) (lf 16577405111) (lf 16577405111)) (node (lf 122609976533143) (lf 134701180551200) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260681) (lf 1044916484390387732) (lf 3260681) (lf 3260681))) (node (node (lf 990895282651824268) (lf 125353654534244) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953559217) (lf 1116998268757803072) (lf 12953559217) (lf 12953559217)) (node (lf 14967070935) (lf 5534689829625983565832) (lf 14967070935) (lf 14967070935)) (node (lf 3522871) (lf 1044936275599491104) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483134469) (lf 3342703) (lf 7453313361573549899818) (lf 2483134469)) (node (lf 7046897673) (lf 9150539909450900865052) (lf 7046897673) (lf 7046897673)) (node (lf 50033081294923) (lf 8043744298613848326220) (lf 50033081294923) (lf 50033081294923)) (node (lf 13355938164155175485482) (lf 7453376393276635529224) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1302673) (lf 94567328956460) (lf 1071965570347958342) (lf 1302673)) (node (lf 3288719405) (lf 8855401020266358947884) (lf 3288719405) (lf 3288719405)) (node (lf 5839151123) (lf 1103466580228128776) (lf 5839151123) (lf 5839151123)) (node (lf 8121147479) (lf 7969885229540465754124) (lf 8121147479) (lf 8121147479))) (node (node (lf 7896026205551422750854) (lf 117653516124167) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 532537) (lf 1080963973644075062) (lf 532537) (lf 532537)) (node (lf 14564384981) (lf 1103509463061299236) (lf 14564384981) (lf 14564384981)) (node (lf 3162391) (lf 7305793441184017317910) (lf 3162391) (lf 3162391))) (node (node (lf 1297054836638056464) (lf 1117021359509012586) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 15235375299) (lf 8043744292016778559552) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 6789077433839769534472) (lf 15369789603) (lf 15369789603)) (node (lf 3260743) (lf 7969741127546529169444) (lf 3260743) (lf 3260743)))) (node (node (node (lf 319495) (lf 3539321) (lf 891809488611885104) (lf 319495)) (node (lf 8633859947400709554314) (lf 7084369473998944649260) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058124478159274122) (lf 8855401042256591503444) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110620845065368920025317422) (lf 6051198665889813790732) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3288473613) (lf 1053942377691824182) (lf 3288473613) (lf 3288473613)) (node (lf 864788446912544912) (lf 8043618185729653817398) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531272257522515988) (lf 134699569905676) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 136904835801273) (lf 747678904554356756) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 32437673631771) (lf 112157031759883) (lf 32437673631771) (lf 32437673631771)) (node (lf 12550824107) (lf 1026922976333332538) (lf 12550824107) (lf 12550824107)) (node (lf 122610379350219) (lf 1103500668310323256) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178785) (lf 6493992588950267789338) (lf 3178785) (lf 3178785))) (node (node (lf 12013887651) (lf 6863008536317934354460) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182403) (lf 1080969471202213952) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474179749) (lf 882780298318970888) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342673) (lf 8560118002699601379364) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548871) (lf 3539291) (lf 7305703377987562766374) (lf 548871)) (node (lf 3691372583) (lf 9150422815860589019164) (lf 3691372583) (lf 3691372583)) (node (lf 963883583311200390) (lf 981902372551442504) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047274597) (lf 747672310303211528) (lf 7047274597) (lf 7047274597))) (node (node (lf 1155085) (lf 954848891969896476) (lf 1044936275599687736) (lf 1155085)) (node (lf 103915460059277) (lf 8633941012189639344172) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465227) (lf 1026938369630568534) (lf 5436465227) (lf 5436465227)) (node (lf 132507192074417) (lf 7305604284502109274124) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013707411) (lf 105562444988480) (lf 12013707411) (lf 12013707411)) (node (lf 1387139474911428628) (lf 100062403821622) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 65426780905495) (lf 1103509461987557396) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227907) (lf 8560117993903508357140) (lf 3227907) (lf 3227907))) (node (node (lf 18143888187405) (lf 117657073139798) (lf 18143888187405) (lf 18143888187405)) (node (lf 12550856879) (lf 1116994970223165498) (lf 12550856879) (lf 12550856879)) (node (lf 14832738461) (lf 6051162634893771505672) (lf 14832738461) (lf 14832738461)) (node (lf 3457325) (lf 909811792493494298) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335435) (lf 3424615) (lf 8560172046994641551398) (lf 1335435)) (node (lf 3825524745) (lf 85768752660508) (lf 3825524745) (lf 3825524745)) (node (lf 57729796874309) (lf 131948912361544) (lf 57729796874309) (lf 57729796874309)) (node (lf 136355549880548) (lf 7231952413996934955016) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 7527046280383705464964) (lf 819749693805658123) (lf 1071964470836330564) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 8855355984270085161004) (lf 7449468967) (lf 7449468967)) (node (lf 62127843418185) (lf 9150639022727563657306) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023651) (lf 6789167508031340363788) (lf 2023651) (lf 2023651))) (node (node (lf 14295408773) (lf 1053947875249963072) (lf 14295408773) (lf 14295408773)) (node (lf 100617327796375) (lf 963870382661222454) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191327264458147414166) (lf 134703462531104) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244301) (lf 891795194289324054) (lf 3244301) (lf 3244301))) (node (node (lf 6375612447) (lf 1117018059967332363) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 8412634137495366893632) (lf 1597507) (lf 1597507)) (node (lf 14899970264) (lf 6493920521460625080328) (lf 14899970264) (lf 14899970264)) (node (lf 3473723) (lf 108857020432416) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000343173) (lf 3391859) (lf 891806190077001770) (lf 10000343173)) (node (lf 1400875) (lf 8855401011470265925660) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385855918090) (lf 981896875798642764) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 129207851638955) (lf 8560181037701221892104) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1433739) (lf 1116987273641295883) (lf 1044953867785797712) (lf 1433739)) (node (lf 3288702993) (lf 8634058105779951190060) (lf 3288702993) (lf 3288702993)) (node (lf 14295916739) (lf 1103475376321282056) (lf 14295916739) (lf 14295916739)) (node (lf 7986667575) (lf 7305586274501646270484) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563860617) (lf 125353386082376) (lf 14563860617) (lf 14563860617)) (node (lf 136902151184567) (lf 9150666024534118629430) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777879) (lf 1103483074916057126) (lf 1777879) (lf 1777879)) (node (lf 3326231) (lf 891795194960723990) (lf 3326231) (lf 3326231))) (node (node (lf 1297071879269613584) (lf 1117024658312331376) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 46734143692867) (lf 8855401031261475225664) (lf 46734143692867) (lf 46734143692867)) (node (lf 1876069) (lf 8559964864919107715080) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 6789167521225479897124) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1368199) (lf 3383707) (lf 8191264192615101841456) (lf 1368199)) (node (lf 1417261) (lf 8043600165833586163756) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 8855419056655101018196) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194347) (lf 6789068428839538032652) (lf 16175194347) (lf 16175194347))) (node (node (lf 5435957257) (lf 1116992772475125814) (lf 5435957257) (lf 5435957257)) (node (lf 1080969475564880016) (lf 9150422830154240180278) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 119311307530437) (lf 1103483073171226636) (lf 119311307530437) (lf 119311307530437)) (node (lf 1121530463204868280) (lf 81369229426708) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 85232590831888008332066826) (lf 1117004865827602443) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 846779546229620890) (lf 1116994970222919738) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245001371) (lf 1103490773510832196) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293473) (lf 7305658335394219212826) (lf 3293473) (lf 3293473))) (node (node (lf 6778298403) (lf 7822239228152575868956) (lf 6778298403) (lf 6778298403)) (node (lf 125908377182341) (lf 9150666030031676768320) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099005867796758692) (lf 1044909887320227848) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3473749) (lf 7969876235535350530084) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548883) (lf 3277151) (lf 7231952430489609371686) (lf 548883)) (node (lf 819750800901554310) (lf 7896071240443822080028) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 963883583311200390) (lf 1080981565829988424) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121032807) (lf 8781397851398063046664) (lf 8121032807) (lf 8121032807))) (node (node (lf 81000834017446539126980612) (lf 981870486713761803) (lf 7453376426261984362564) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 954857684640268332) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 1080981565830119510) (lf 5302214727) (lf 5302214727)) (node (lf 16175136944) (lf 747674506507845644) (lf 16175136944) (lf 16175136944))) (node (node (lf 14161207443) (lf 954868679756480523) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 8633995060882726027318) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 1103490770423824406) (lf 119311441748167) (lf 119311441748167)) (node (lf 3350935) (lf 7453376399873705295892) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186389) (lf 1026940568519524363) (lf 103914386186389) (lf 103914386186389)) (node (lf 1499311) (lf 918839882200711232) (lf 1499311) (lf 1499311)) (node (lf 1576312102153994270) (lf 6789032397843495747592) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3375413) (lf 828753594659684384) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597603) (lf 3391851) (lf 8191246172719034187814) (lf 1597603)) (node (lf 3288637449) (lf 918820092736274460) (lf 3288637449) (lf 3288637449)) (node (lf 57729259970569) (lf 1117024657037197384) (lf 57729259970569) (lf 57729259970569)) (node (lf 16644964585) (lf 8191183105831576469512) (lf 16644964585) (lf 16644964585))) (node (node (lf 385041) (lf 864785695783780396) (lf 8781695121958818873412) (lf 385041)) (node (lf 16040468655) (lf 8412670155297269645356) (lf 16040468655) (lf 16040468655)) (node (lf 12396716465226540220432) (lf 9150639028225121796196) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1859763) (lf 7231952416195958210572) (lf 1859763) (lf 1859763))) (node (node (lf 10256777031044682629126) (lf 1116998268757737483) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135801968320663) (lf 981884781170737206) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 1103475378200330276) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162383) (lf 7231862349700968775702) (lf 3162383) (lf 3162383))) (node (node (lf 10671579287) (lf 131948912361483) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 9150503900445091135552) (lf 13356277955) (lf 13356277955)) (node (lf 1802456) (lf 7453151213295266594824) (lf 1802456) (lf 1802456)) (node (lf 3547567) (lf 127550328799264) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3539315) (lf 7305739412282139934768) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 9150566931048665137180) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129206509478091) (lf 1080976068271980620) (lf 129206509478091) (lf 129206509478091)) (node (lf 129207784521898) (lf 999873890375827464) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1695879) (lf 864791188308672523) (lf 1695879) (lf 1695879)) (node (lf 91882494649641645491191824) (lf 8855464070661142249516) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14430134419) (lf 1103490769484300296) (lf 14430134419) (lf 14430134419)) (node (lf 2023639) (lf 6493947549655459119124) (lf 2023639) (lf 2023639))) (node (node (lf 14564139157) (lf 9328967752) (lf 14564139157) (lf 14564139157)) (node (lf 1531963) (lf 7896071256936496496698) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 1103512761730449446) (lf 16711885013) (lf 16711885013)) (node (lf 3277083) (lf 738675003700281370) (lf 3277083) (lf 3277083))) (node (node (lf 2886000675) (lf 7527046286976412385308) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 8634058116775067467840) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603338648727339076) (lf 7231817306008113594376) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3375437) (lf 7453277329477995986980) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9740205138888510980100) (lf 9060532235) (lf 8560289146082511536176) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 7084387488397454164012) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495237412451287052) (lf 8855464092651374805076) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175194287) (lf 666609716033650700) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731940489) (lf 918836587893719098) (lf 9731940489) (lf 9731940489)) (node (lf 483379) (lf 7896071254737473241142) (lf 483379) (lf 483379)) (node (lf 121510330671253) (lf 134699570298892) (lf 121510330671253) (lf 121510330671253)) (node (lf 16376365244) (lf 6789149498030877360148) (lf 16376365244) (lf 16376365244))) (node (node (lf 120409073885339) (lf 981901273039798283) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953559213) (lf 8043735281518988918842) (lf 12953559213) (lf 12953559213)) (node (lf 999920078253801626) (lf 134703462613062) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3309863) (lf 7231952423892539605018) (lf 3309863) (lf 3309863))) (node (node (lf 827429) (lf 819740900933943324) (lf 827429) (lf 827429)) (node (lf 1026937276495052932) (lf 1026932871938015304) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731273252903) (lf 6789140484234552836104) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408215) (lf 7969885242734605287460) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 7969822193439333613606) (lf 1204357)) (node (lf 819750800901554310) (lf 8633941003393546321948) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 40136939708425) (lf 1053962166686400584) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500738633) (lf 7305676339897124077576) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112710479126669) (lf 85771235934236) (lf 8560181070686570725444) (lf 112710479126669)) (node (lf 846771849111306380) (lf 94564845682732) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449731143) (lf 9150666042126304673878) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 76971182915596) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 981890281211904064) (lf 1220629) (lf 1220629)) (node (lf 12416639155) (lf 8043735279319965663286) (lf 12416639155) (lf 12416639155)) (node (lf 119311441649815) (lf 1103483074110750746) (lf 119311441649815) (lf 119311441649815)) (node (lf 3383707) (lf 8781541973183208931348) (lf 3383707) (lf 3383707))) (node (node (lf 990878240020267148) (lf 1080983764853276683) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35737953509409) (lf 1026926274868215872) (lf 35737953509409) (lf 35737953509409)) (node (lf 1827035) (lf 630578719991365640) (lf 1827035) (lf 1827035)) (node (lf 3506485) (lf 882802288551657504) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1409359877) (lf 3539307) (lf 1044926379995037734) (lf 1409359877)) (node (lf 7046733833) (lf 8412670146501176623132) (lf 7046733833) (lf 7046733833)) (node (lf 57730333745161) (lf 954875278034370636) (lf 57730333745161) (lf 57730333745161)) (node (lf 1630363545429098570) (lf 7969876220142187741192) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 647215) (lf 963864887586111532) (lf 8781560015069509140550) (lf 647215)) (node (lf 1433767) (lf 9150539918246993887276) (lf 1433767) (lf 1433767)) (node (lf 5839167571) (lf 9150666053121420951658) (lf 5839167571) (lf 5839167571)) (node (lf 2007269) (lf 8560117989505461846028) (lf 2007269) (lf 2007269))) (node (node (lf 12282159251) (lf 116553870278663) (lf 12282159251) (lf 12282159251)) (node (lf 466999) (lf 1026920777444524086) (lf 466999) (lf 466999)) (node (lf 66526426882121) (lf 1103492970386636836) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293455) (lf 747680006884605974) (lf 3293455) (lf 3293455))) (node (node (lf 14966579351) (lf 136347495743499) (lf 14966579351) (lf 14966579351)) (node (lf 13624729795) (lf 954868680964603968) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 8781316786604770230280) (lf 7181492323) (lf 7181492323)) (node (lf 3342661) (lf 7231871364596804927524) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221798021) (lf 3424633) (lf 7453367408067613327408) (lf 13221798021)) (node (lf 129205167038635) (lf 1116978477548748828) (lf 129205167038635) (lf 129205167038635)) (node (lf 8043708269824413548682) (lf 9150666036628746534988) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856929839) (lf 8560289124092278980616) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7600842271574581133446) (lf 981884780365135883) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751766673) (lf 9150666019036560490540) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 1103512759717183496) (lf 1744981) (lf 1744981)) (node (lf 8121032793) (lf 693635711844433940) (lf 8121032793) (lf 8121032793))) (node (node (lf 118759605059732) (lf 136348502523976) (lf 118759605059732) (lf 118759605059732)) (node (lf 172627285327898) (lf 918836583665827898) (lf 172627285327898) (lf 172627285327898)) (node (lf 1558297154224275530) (lf 1103489673193881656) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3440925) (lf 891797393312579610) (lf 3440925) (lf 3440925))) (node (node (lf 15235063971) (lf 774704904660156444) (lf 15235063971) (lf 15235063971)) (node (lf 97926681079912863791333380) (lf 8634103152771341254720) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603338648727093284) (lf 738665108095631368) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3211601) (lf 7231952429390097743908) (lf 3211601) (lf 3211601)))) (node (node (node (lf 106507) (lf 819740903416971292) (lf 8560172056890246201400) (lf 106507)) (node (lf 1351106279510458380) (lf 9150422824656682041388) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 121509793849485) (lf 1117009263874326612) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974385) (lf 8781316788803793485836) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 102261426962443) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 8633941017687197483062) (lf 12282388643) (lf 12282388643)) (node (lf 9003002018649834291348) (lf 1103466581033435156) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1958111) (lf 7969741118750436147220) (lf 1958111) (lf 1958111))) (node (node (lf 8043492070650799079562) (lf 1053958868151468043) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953542839) (lf 9150539925943575281722) (lf 12953542839) (lf 12953542839)) (node (lf 14832853205) (lf 134704670638160) (lf 14832853205) (lf 14832853205)) (node (lf 3162411) (lf 8560117997202043240474) (lf 3162411) (lf 3162411))) (node (node (lf 94569074278532) (lf 7084387479601361141788) (lf 94569074278532) (lf 94569074278532)) (node (lf 47833655337027) (lf 1117004865827602504) (lf 47833655337027) (lf 47833655337027)) (node (lf 61029808136231) (lf 7969732104954111623176) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211609) (lf 972867685371740196) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 286725) (lf 3440987) (lf 7231889380094826070054) (lf 286725)) (node (lf 125355869642884) (lf 837755299443458076) (lf 125355869642884) (lf 125355869642884)) (node (lf 98531217785703672605851654) (lf 1053958868151468104) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243941) (lf 7231871349203642138632) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1269899) (lf 85770967253020) (lf 8781541992974418231352) (lf 1269899)) (node (lf 97318390292621) (lf 8043645201829859950636) (lf 97318390292621) (lf 97318390292621)) (node (lf 990904631520952460) (lf 981902373356781654) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129454063665) (lf 6493947545257412608012) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812127763) (lf 1116994970222805003) (lf 1812127763) (lf 1812127763)) (node (lf 3825508373) (lf 963870381587365942) (lf 3825508373) (lf 3825508373)) (node (lf 48934106488855) (lf 1103483073708097556) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162371) (lf 7305739396888977145876) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236565) (lf 1026938372113596502) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581239) (lf 9150566947541339553850) (lf 1581239) (lf 1581239)) (node (lf 1810589) (lf 5460866824533992112136) (lf 1810589) (lf 1810589)) (node (lf 3326251) (lf 7453376403172240179226) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335431) (lf 3539301) (lf 7453367402570055188518) (lf 1335431)) (node (lf 3825606695) (lf 963856087936204828) (lf 3825606695) (lf 3825606695)) (node (lf 48933166964745) (lf 1080989262411497544) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584161865) (lf 7453277314084833198088) (lf 7584161865) (lf 7584161865))) (node (node (lf 112711552966797) (lf 1116978478555529244) (lf 972885277557784644) (lf 112711552966797)) (node (lf 7449485359) (lf 8412634126500250615852) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 1053962166686498906) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 8560027917512914272268) (lf 2007267) (lf 2007267))) (node (node (lf 10537312403) (lf 105562445234240) (lf 10537312403) (lf 10537312403)) (node (lf 101717107859607) (lf 9150539923744552026166) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068439) (lf 134701314785312) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326217) (lf 1071938082557263892) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 1080989262411497483) (lf 1302559) (lf 1302559)) (node (lf 12953526449) (lf 7822338327135587500096) (lf 12953526449) (lf 12953526449)) (node (lf 14967070927) (lf 5682263782215928414216) (lf 14967070927) (lf 14967070927)) (node (lf 3359035) (lf 891820483057057824) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3457393) (lf 8560118005998136262698) (lf 4630618117)) (node (lf 10920940896786848202788) (lf 8043744272225569259548) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 58829979623499) (lf 8412679180088710447180) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962059) (lf 891787498379329544) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433745) (lf 1053936880133685292) (lf 8560262136579375169606) (lf 1433745)) (node (lf 4362477615) (lf 9150548925446248644652) (lf 4362477615) (lf 4362477615)) (node (lf 6107586579) (lf 134699301470216) (lf 6107586579) (lf 6107586579)) (node (lf 8121147447) (lf 8560181039900245147660) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659209) (lf 117656804573256) (lf 10134659209) (lf 10134659209)) (node (lf 8120705081) (lf 1116992771199909942) (lf 8120705081) (lf 8120705081)) (node (lf 136903762043093) (lf 1103512761596231716) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211543) (lf 882787995705966614) (lf 3211543) (lf 3211543))) (node (node (lf 1297071879269629980) (lf 1117021358502264843) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 8338874188302428700867) (lf 8412679173491640680512) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442819) (lf 7231799291609604079624) (lf 15772442819) (lf 15772442819)) (node (lf 3293511) (lf 8191102056431446442020) (lf 3293511) (lf 3293511)))) (node (node (node (lf 581639) (lf 3187075) (lf 7969885249331675054128) (lf 581639)) (node (lf 8633913991695816810634) (lf 819749695013699628) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1679437) (lf 9150548947436481200212) (lf 1679437) (lf 1679437)) (node (lf 13503521126143666798638) (lf 6124985642184786214924) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 5435957261) (lf 1080963973643681803) (lf 5435957261) (lf 5435957261)) (node (lf 1080969475564880044) (lf 8412553067204515938358) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12544182333624451366932) (lf 1103472078054785036) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1121531563521933528) (lf 828743699054985236) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 50031738724379) (lf 1053954472319729740) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550824091) (lf 102261427077178) (lf 12550824091) (lf 12550824091)) (node (lf 121510733373595) (lf 1103503966845255736) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211553) (lf 6789140494130157486106) (lf 3211553) (lf 3211553))) (node (node (lf 15235113123) (lf 7084369465202851627036) (lf 15235113123) (lf 15235113123)) (node (lf 125908377247941) (lf 1116998268758048832) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099005867797004484) (lf 891787497707929608) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3375445) (lf 8781478931584518651940) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 155659) (lf 3162463) (lf 792724799251415078) (lf 155659)) (node (lf 6912663591) (lf 864776895194464284) (lf 6912663591) (lf 6912663591)) (node (lf 113263053914246) (lf 1026938369496236104) (lf 113263053914246) (lf 113263053914246)) (node (lf 62129454243913) (lf 7969741112153366380552) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 42334217805837) (lf 954848888546885643) (lf 8560262128882793775160) (lf 42334217805837)) (node (lf 103915728511141) (lf 8855301941074556616748) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465223) (lf 8634103164865969160278) (lf 5436465223) (lf 5436465223)) (node (lf 16175186152) (lf 693631313797922828) (lf 16175186152) (lf 16175186152))) (node (node (lf 14161191059) (lf 918839882200645643) (lf 14161191059) (lf 14161191059)) (node (lf 169328146415636) (lf 1053942375476953142) (lf 169328146415636) (lf 169328146415636)) (node (lf 103367511432038939215151174) (lf 1103472078725873686) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3285391) (lf 7305793440084505690132) (lf 3285391) (lf 3285391))) (node (node (lf 1279038238836817932) (lf 1117010364392734806) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1532087) (lf 8855491099955487916090) (lf 1532087) (lf 1532087)) (node (lf 1826911) (lf 6124949611188743929864) (lf 1826911) (lf 1826911)) (node (lf 3506477) (lf 891802890870751264) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597579) (lf 3457383) (lf 7453376409769309945894) (lf 1597579)) (node (lf 7046897703) (lf 1080949679992668188) (lf 7046897703) (lf 7046897703)) (node (lf 44535120437257) (lf 136347495743560) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355549880548) (lf 7305739390291907379208) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 7527046286980976582794) (lf 819749699509993516) (lf 8560262135479863541828) (lf 7527046286980976582794)) (node (lf 11879702699) (lf 9150503889449974857772) (lf 11879702699) (lf 11879702699)) (node (lf 62127843385361) (lf 9150666044325327929434) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023635) (lf 7305676342096147333132) (lf 2023635) (lf 2023635))) (node (node (lf 954848892909928580) (lf 1080969471201902603) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12282290327) (lf 8634040096878999814198) (lf 12282290327) (lf 12282290327)) (node (lf 9076798002144061571222) (lf 16442327072) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260685) (lf 1044917583901622294) (lf 3260685) (lf 3260685))) (node (node (lf 2080595991) (lf 1117018061242564708) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 918839883945574464) (lf 4765294659) (lf 4765294659)) (node (lf 14899970264) (lf 6789068426640514777096) (lf 14899970264) (lf 14899970264)) (node (lf 3506491) (lf 972886377069330464) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074084997) (lf 3424627) (lf 8560181056392919564330) (lf 11074084997)) (node (lf 58827831877675) (lf 9150548916650155622428) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 9150566957436944203852) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130857656139978) (lf 8781541966586139164680) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1695883) (lf 1116987274916986924) (lf 1071975465952673872) (lf 1695883)) (node (lf 7583703085) (lf 8855419034664868462636) (lf 7583703085) (lf 7583703085)) (node (lf 14295916691) (lf 1103478674856214536) (lf 14295916691) (lf 14295916691)) (node (lf 2040055) (lf 675621313334919188) (lf 2040055) (lf 2040055))) (node (node (lf 14564139159) (lf 125353654517832) (lf 14564139159) (lf 14564139159)) (node (lf 16711622839) (lf 864793387868880954) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 1103490771497566246) (lf 16711885015) (lf 16711885015)) (node (lf 3162395) (lf 7969885235038023893014) (lf 3162395) (lf 3162395))) (node (node (lf 1335331) (lf 6715389547731715719196) (lf 1335331) (lf 1335331)) (node (lf 55530505150531) (lf 9150548936441364922432) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731139264581) (lf 693629111553441800) (lf 57731139264581) (lf 57731139264581)) (node (lf 3195211) (lf 8560054952304818077732) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1630343) (lf 85770966892555) (lf 8560199074089963962416) (lf 1630343)) (node (lf 26941055131685) (lf 8412535047308448284716) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 9150566961834990714964) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090831) (lf 7231790286609372577804) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3288604689) (lf 864793387331960843) (lf 3288604689) (lf 3288604689)) (node (lf 1080969475564863632) (lf 864791188845625398) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 119311307530389) (lf 1103489670241091596) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007261) (lf 972858889278324756) (lf 2007261) (lf 2007261))) (node (node (lf 85232590957989897410068490) (lf 1117004867103031372) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559227) (lf 7822338323837052616762) (lf 12953559227) (lf 12953559227)) (node (lf 120410684874907) (lf 134703328395332) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326241) (lf 8560036932408750424090) (lf 3326241) (lf 3326241))) (node (node (lf 6778298403) (lf 7896026204447548293148) (lf 6778298403) (lf 6778298403)) (node (lf 1026937276964839618) (lf 954875276826345544) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 65428391796839) (lf 6125057697579801018376) (lf 65428391796839) (lf 65428391796839)) (node (lf 3490133) (lf 8560172045895129923620) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 7305739406784581795878) (lf 77978150488493595035746308)) (node (lf 95668720124038) (lf 8043645193033766928412) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535120453701) (lf 1117010363385823304) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274569) (lf 6494019600652427411464) (lf 7047274569) (lf 7047274569))) (node (node (lf 81000834017453136398098442) (lf 981870490002604060) (lf 891820483728162884) (lf 81000834017453136398098442)) (node (lf 846773498580123812) (lf 963864884029227052) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6375989323) (lf 1117010363385954390) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 828739301008474124) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 963875882433953856) (lf 12013756563) (lf 12013756563)) (node (lf 11437512781245968695334) (lf 8855355989767643299894) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 122610110881991) (lf 134700509429786) (lf 122610110881991) (lf 122610110881991)) (node (lf 3482023) (lf 891794095449096212) (lf 3482023) (lf 3482023))) (node (node (lf 103914386186381) (lf 1026940571136852058) (lf 103914386186381) (lf 103914386186381)) (node (lf 1499295) (lf 954868679756546112) (lf 1499295) (lf 1499295)) (node (lf 12913148743045081579550) (lf 7231754255613330292744) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3391797) (lf 891803990382395424) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7158066364012550996100) (lf 3441003) (lf 8560181054193896308774) (lf 7158066364012550996100)) (node (lf 7046832165) (lf 9150503880653881835548) (lf 7046832165) (lf 7046832165)) (node (lf 57730333810761) (lf 7896161338824648720460) (lf 57730333810761) (lf 57730333810761)) (node (lf 136355549880548) (lf 8560117987306438590472) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 647185) (lf 94567328710700) (lf 909835981749305414) (lf 647185)) (node (lf 11745452199) (lf 954857685848326188) (lf 11745452199) (lf 11745452199)) (node (lf 12396716465226540187664) (lf 9150666049822886068324) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1728691) (lf 7305739392490930634764) (lf 1728691) (lf 1728691))) (node (node (lf 10256777044239291965446) (lf 1116998270033264704) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076626847213796245654) (lf 8634058111277509328950) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 1103478676735262756) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 738672807629848598) (lf 3211535) (lf 3211535))) (node (node (lf 1302683) (lf 131950724382822) (lf 1302683) (lf 1302683)) (node (lf 13624713411) (lf 7896161332227578953792) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 666607517010395144) (lf 1859683) (lf 1859683)) (node (lf 3178821) (lf 6272640672762163413028) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 7969822198936891752496) (lf 13221601413)) (node (lf 102816082665643) (lf 8855464061865049227292) (lf 102816082665643) (lf 102816082665643)) (node (lf 129206375243971) (lf 1117004865827815500) (lf 129206375243971) (lf 129206375243971)) (node (lf 1071985919098699946) (lf 1044909887320621064) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433759) (lf 100064618414134) (lf 1433759) (lf 1433759)) (node (lf 106114751783085) (lf 9150611975841031946284) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569923) (lf 1103492968507588616) (lf 14698569923) (lf 14698569923)) (node (lf 2023607) (lf 6789095454835348815892) (lf 2023607) (lf 2023607))) (node (node (lf 14564139145) (lf 128652189450312) (lf 14564139145) (lf 14564139145)) (node (lf 32439015923739) (lf 8633941019886220738618) (lf 32439015923739) (lf 32439015923739)) (node (lf 2040025) (lf 1103483075184492586) (lf 2040025) (lf 2040025)) (node (lf 3326235) (lf 747682203089240090) (lf 3326235) (lf 3326235))) (node (node (lf 11208532131) (lf 7822194192156302082076) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 8855419045659984740416) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603338648727339044) (lf 7305604282303086018568) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3457357) (lf 792723699739787300) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9731907717) (lf 774704900767711243) (lf 7305793459875714990136) (lf 9731907717)) (node (lf 11068262641749675245580) (lf 837764093523214380) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1495239061920055308) (lf 9150611997831264501844) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16040943823) (lf 7969660049559096819724) (lf 16040943823) (lf 16040943823))) (node (node (lf 11879456909) (lf 954865381221548043) (lf 11879456909) (lf 11879456909)) (node (lf 417827) (lf 8043645207327418089526) (lf 417827) (lf 417827)) (node (lf 9003002018649834406084) (lf 1103503963892465676) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577847519) (lf 7231871355800711905300) (lf 16577847519) (lf 16577847519))) (node (node (lf 120409073901723) (lf 1026937269984591883) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953559197) (lf 8412670162993851039802) (lf 12953559197) (lf 12953559197)) (node (lf 990912328639266970) (lf 1103509465343000646) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3408169) (lf 7305739400187512029210) (lf 3408169) (lf 3408169))) (node (node (lf 6778363941) (lf 8633895967397272535068) (lf 6778363941) (lf 6778363941)) (node (lf 8412670172895966150788) (lf 112157031759944) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808365639) (lf 7305649318299359805448) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424599) (lf 8191246171619522560036) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 8191183122324250886182) (lf 1335429)) (node (lf 3288653861) (lf 8855301932278463594524) (lf 3288653861) (lf 3288653861)) (node (lf 48933703852103) (lf 1080983764853276744) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121032805) (lf 765686708812726280) (lf 8121032805) (lf 8121032805))) (node (node (lf 112711552868493) (lf 1053928084040663068) (lf 8781541999571487998020) (lf 112711552868493)) (node (lf 846773498580074636) (lf 1053936877918814252) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13893198023) (lf 1026940568653824090) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 972854491231813644) (lf 811059) (lf 811059))) (node (node (lf 5704425491) (lf 1026926277217255488) (lf 5704425491) (lf 5704425491)) (node (lf 101717107957927) (lf 8412670160794827784246) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976631495) (lf 1103490770692259866) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178761) (lf 909808493958610964) (lf 3178761) (lf 3178761))) (node (node (lf 990895282651873428) (lf 1080983766665396314) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362543137) (lf 105559961960512) (lf 4362543137) (lf 4362543137)) (node (lf 1827031) (lf 8190984947447971807240) (lf 1827031) (lf 1827031)) (node (lf 3522869) (lf 891809487940616224) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483101701) (lf 3244399) (lf 8560289140584953397286) (lf 2483101701)) (node (lf 3825606665) (lf 954848889755303964) (lf 3825606665) (lf 3825606665)) (node (lf 99135754527527676485877828) (lf 8634031101774372962380) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1630363545429098538) (lf 8191237149027105013768) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 81605370723245044590002182) (lf 981879286095626284) (lf 972886377069412422) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 8043744281021662281772) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 1103458883646619656) (lf 6107603027) (lf 6107603027)) (node (lf 2007253) (lf 7305793435686459179020) (lf 2007253) (lf 2007253))) (node (node (lf 12282224791) (lf 116557292929096) (lf 12282224791) (lf 12282224791)) (node (lf 8120639543) (lf 8855464076158700388406) (lf 8120639543) (lf 8120639543)) (node (lf 66526426865737) (lf 134701180911652) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326223) (lf 7305703369191469744150) (lf 3326223) (lf 3326223))) (node (node (lf 1826975) (lf 136348770959462) (lf 1826975) (lf 1826975)) (node (lf 14161600707) (lf 8634031095177303195712) (lf 14161600707) (lf 14161600707)) (node (lf 7181459491) (lf 6051207670890045292552) (lf 7181459491) (lf 7181459491)) (node (lf 3162439) (lf 7305658340891777351716) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 3449251) (lf 882802289357127728) (lf 1105927)) (node (lf 129205167055019) (lf 8855491083462813499420) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634004080183119200394) (lf 8043744303011894837332) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856897071) (lf 5534689831825006821388) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1187857) (lf 981884783653765174) (lf 1187857) (lf 1187857)) (node (lf 132504104607917) (lf 7084387493895012302902) (lf 132504104607917) (lf 132504104607917)) (node (lf 46734814781461) (lf 1103463281961631756) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121032761) (lf 7969687075554907602964) (lf 8121032761) (lf 8121032761))) (node (node (lf 118759605059720) (lf 136347495497739) (lf 118759605059720) (lf 118759605059720)) (node (lf 1414162721943142426) (lf 954865381221662778) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224275482) (lf 1103490772705525816) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3473693) (lf 84667764310042) (lf 3473693) (lf 3473693))) (node (node (lf 11476983971) (lf 8633850931400998748188) (lf 11476983971) (lf 11476983971)) (node (lf 97926681115943860034904068) (lf 8855464081656258527296) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108474425541) (lf 747672307484590088) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244369) (lf 7305739405685070168100) (lf 3244369) (lf 3244369)))) (node (node (node (lf 221195) (lf 837755301926486044) (lf 7453376419664914595896) (lf 221195)) (node (lf 1351104630041640972) (lf 864785691287486508) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 121509793800333) (lf 8855491114249139077204) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856913489) (lf 5682272791614206427148) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1543675923) (lf 102263910350906) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 8855301946572114755638) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 134700106776596) (lf 1761367) (lf 1761367)) (node (lf 16510730462) (lf 7305703368091958116372) (lf 16510730462) (lf 16510730462))) (node (node (lf 8043618172539944263818) (lf 1080980466318344203) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953542831) (lf 8412679170193105797178) (lf 12953542831) (lf 12953542831)) (node (lf 14832853197) (lf 134705744511056) (lf 14832853197) (lf 14832853197)) (node (lf 3195179) (lf 7305793443383040573466) (lf 3195179) (lf 3195179))) (node (node (lf 125355869642914) (lf 837755297430192156) (lf 125355869642914) (lf 125355869642914)) (node (lf 47834058006599) (lf 963886874261880904) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214782563847118798918) (lf 8560027915313891016712) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227993) (lf 1044925280483409956) (lf 3227993) (lf 3227993)))))))
set_option maxRecDepth 524288 in
private def p38219 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5e38980168e1b1c3400b470b8e16005a383c707002d480615c866d070609aa8bec10700c645f28fec1a923f944d60449134a24f0224893445d81161172058c085016102b604280ac8bd31af42f4445f8116117a231c08b08c50876036821c843301b410c421780da085a10dc06d043509ae044826a84c70224131426581120992133c08904cd439604490e484d3022413446e78d761b9a27cc6bf09f1051603581448157021405540a9810a02a2057c085015d179e35e85e68bdb1af42f645eb8d7a17aa27ec6bf09f913de35f84f689f71afc27d46e98d761ba2375c6bb0dd5437604390dc82fb021c0be417b810e05ea0c0c087030110460378410882701bc209440d877a103287ec04f21f9435e03690d6a3ff0a5437a51fd80fe04040c3816aa3f7171c01b51f984fe47d63cd878d90921e320cec375052d066e0ce86f303351e0e02580f521f51d562f283f28e6b47d4248873510ce1d943ed81cb05a212d212ac07f04a91056037841484ab05bc12a87830ea91f4e3d987d2a32f1ca43a7c8670e9d1c2607780830e12465a099c0ff026547de38281caa35304f408d40bf817e46a440a51f581e6124405f473b8e7602fa8cbc48d232d47ce013801f00f146368c68094a3e31a1425951ef81ba03dc0d251ed8f7e1c7a38ac06101061c548ea51eb8bfe47a6426882aa3a746cc0e547c38766473a39cc0bf0e72215c3e1873510ce1c7c21191d323ad1f3e43487cea3cf022415780dc88c3022c23051e585c203728f0c06123c11e4e05f87930269478e05f87350e72219c42b871f0f86478603a80090809477e2a685b488cb022c23251dd80da0ac406e51db885e12c28ecc03b012947562468061076647528ebc06123ab108c20351d3801201d239fc73f017d47460308134a39f18ec22751cd8e461f7a8e5c735017d2136435884d0d45472613682e4a38f1d243a94785902e1e128bdc08922f51eee42b87baa38b080c0ec829a8f931ecc3e451c3874e470634682eca37f45848d1518da31a02fa8dec055051646ee0ec81fc8e6f1cdc05f50f5817e12dc87a8734a37303dc172421583ae08528dbc06101c2024403a91b58e461cb2128c08104a11e5e43587968f5321ac3d451b38e921da23c1c8410f0546c63f287b30e6546be3c288170e6146b607b829105c9463e04280f70522463a8d5c79b0ef721243bd51a990821cea38cc7190fdd464e17a81f123252016435880490bb217c42e473d8e7a02fa3f4c86b0fd1469e17a830aa34b0bd41ad51a385ea0c228c5c0f5231546860b3919f85ea464a3bec8670ef946760ea85fd04251dc642b8770a3371da4391c8570e45466603180bf0f2604e28cbc0f3017d465617a816923270c248ab835a8f4f21b43d347978f2e0c22395c8690e5546462eb91718d4645c440e518f80aa02a23bfc8690efd463639a88670e51462e042804b01511c563e480bf0e2a1cfa8c4c739017d461e42b87c2a30b018c3875183809e43ea8c0c063026545fe3c980be8e1f1c3c05f474990ae1d223c9c74910ae1ce2387c70f0e751c4638887928e8b219c3a24215857a01b419082148e9721043aa470f8e1e1d2c099517d835e04ca3a8c8690ea145ee0ec826a8f7f219c3df516f817e45bc3b2417f810e05fa8bcc0c505c945de05f87098e6a1c248bac76503891dce3a588410ee545ce3b3874190d21d028b8c86d1095081e0448206a227022c88947758e221dd241ac86b1069081e15c826683ff07fc00f82068307021c0888182a2df219c39a484780da0af40eb82168e2f1c5c423516d8b1e16c28b5c021006a07f23d2c08703051c6e38d87a4a2af455c3d3516983c2078c35c516786ee44ea38cc71910c5459604e8488a2c70c2c8b0c85b22bf21ac3cb515d8d92100c287515ba22a00da3d0c86d0f41456635f84c90a92162c09584f8a2af21b43ca5155897e13928a9c2f3041e0c5a427c84f0d451fae42f87ea9007200c43687588e3b1c74401855ca2a3155c2da514f8abe0d6c8a6c80b10361eba8a5c7e7229321b4401514782ce0d7a8a2c5870341450e2af86a3100e217c42751418a1e1f9c3f9c86d0fe5172e2e586b88f33217c3cc513f85c60b6c06e513d8982157a2e5c0310066172a89dc58d013a068289cc6a721d144de1bb86f4a26b0ae413151338b120f9c24051318afe1164240512f8a7244b625e84e2a257007401983f0a2530db404481d905720992893c1d90512098a299c3bd0a654496045849f077a1192891d1231ca610847245123a23a395c2128e46a2430dc41b6511f86ea1bd288ec437083e3932207c06f081d446e3e2911990821d2a88bc0cf01aa00da88ac1db03ba1ae2206c06f093e1032889c4a108c9444656e83711725443e3478695056a443625480dca217043c26d51098b0a1212883c6ad0d6614ba882c48d0969203e433880ea2071614244510195220dc45ad46ed8d761bb287fc6bb0d9e1baa87ec06901f201e287dc06900f143e625890f78f7e43d643387daa1e71b3c31645338116127c22e452d8a661abc29650f180de0ed420750ef8d5243b62c690eb86f21bd2874c37721cf163437a50e583be098a871c85b103f21ac40f50e18b0a1bd286fc4470ac5437608c817ca1b713342678036a1b30be41ac50d783be0adc10e50d589821572869c20f0682091a868c403087d) (ReplayFast.packedGroup 6 0x12490753098c76199a983c08905720372982c11706ce4c0e2d287a4a60303fc0838e60a5ff045c3d252fd8b3e14ba3c9c0630f254bee16e837525f3027c14d52f78546074c1378252a5eb036c06491f3a3e6085a979c1b502220512978c51725ab1294209517f893e4b5209bc1ab22fe04da977c1b706d20ae41cc52ed86d244d2177c0f701590b9e17780c705cd4bae2c680a703494ba62c185b4a5cf16e42eb51918b724642972c5870b5d4b8e2c186f4a5c3160c27b52df8da618ac37452dd89a215ca96dc10b02f54b6626584f6a24f0aec89352d786a21baa96ac3bd081d0fe62ea881b106d0fbe1f7802107f14b4e02b847b25a30edc1f852cf8f3e0c22966c7d708e94b2e2be84cb09f14ace3f4881f0baa1a7427152b1899613ea1dcc6b30bd2179c02e83b907e14aa626484f8a3cb20cc3c449bd87ce17aa4dad157234d26c612e912092f71fac3d549658b82193a4a9c57f08b215c2492c58102ea15ca461c5c5006d0d762e285c3006d0b461ae89b512f620243eb808300fa0b444a9896485a30d744da897b101a1ec4404878d0b0a01fc03e808113621bd44de88c304fa0b449598924937b01fc0408371256126c635d92a886bb26c41ae487585b247921aec35d0b42168c4bd88090f1a21d403d807d01021a4c16182b301ba0b8413e88c286bb26c44bd880d0f621bfc367835d137926c64bd8809107226c2964c3710de94b1e33a80dc86bb1c0c1ae52c58aa616b2961c12b09f14aee168827c93330b0433d497ba57625ec4c5899892a711cc2568952a58304840c752bf8f2209fa4c5c59d0b6125ee95d807f01064a942b0856312f6163c260898b257b15142d652bb80fe020c2bd858313324a944bd435d86ba249295cc7a70eb14ade12e865091fb05540cf435d80fe02041ae838311f94ad616f8692a5670dbc958c8fd255f0bd41af52ad83b20992955c08301024a9a42ec85d106d4aa638089bc9363020c04089b0a54f16ec32149b18cb2190433689b0a54b12fc2b152a3860a4a8600e81fca2cf16348b3837701ba02140d0529f8afe15da94ec3b5082947a68f48600a537015c055529988c211941db9102a52f1cac3e052958086018c071929102664a4e3a28728a5230634048528f8d7a080a946c58703494a2e020841d080e47b68f68074a5134a24833843320b54a2620e842720c14a1e2bd858502fa00740555285809602aa941c4d10ae14a060da811102f549fe2b590dca4fb03e493dc05121f549e6268857b0b3215c293bc1450a32058293ac3b50a4a487a939c0e7008e11bc04a527182f605fc08c8570a3f717248fd50cba196124424d90b6a197432c24790b8a4df162c37a526d85261bd2935c6d70dfd49a61e083bf0d71499e2c28480a4cb48441ac5263902a1652930c3bb07e1497e41688070ab9497633986fea4b70acc1725259897e157292bc48f081e41fa92ac4910f99494e03581bb01b949461d486f4a49f00ec217846f00ea49368da8092a4971c9c3f284b6a49319dc37f51758e8a45d2923c01b21f549162e085e6a48706ec15983a706460e62920c66d0ca548fe02690faa47b0ad4172523b8556462291cc1bf073148de1bc829c87030e0406e5235837e4432919c3af080919be33780dca46304240a2522f80ba0fc2916c1c5012648ae3958766a21b0b048865223894a488a914c5c10ca9489e3a1872ca44b06240e252238a4a104a910c3b50a2e487e2528414a43b0bd41ac521b8cfa18c23b9c46f0125084e09a8773042546768ce8724a4330c4c1a95217876a0fc290ac6bb0de904e62858138a4274364908c7b10d45483e2708124a41b1294878520b8a6e16d28e3c135238e05b2904c5890de9481e25390f0a40b1c4c3ca5203875e101a0eec1fd03ba19528edc7db096147663e687db0969475e2f283f4a3a31fe4428416b820e06a439687290e5e1d243a7876b230205ac0e1831306aa0e6c1cc51cf8ed6072a8e5c3b507e946de048872f233b1dac0e243bb87760ee435c518d87320b04891c6d50b3e1bfa88ec7a10f2921b625f83d109c51cd6079873490d701f48c64715892a1c52434c0ed23b5219e24884b690bf020c8e747c381061f0a42bc0672339215603e91b690a718148914133835604ca03cc06f00f1213e0d591d09093123c8eb484580fa4762421c05903f9210621c911c80eb018403a416b80fe05aa04ac07d0129094e040825282db01fc0b6416f80fe05ba203c067080d024603e80908897020c225440580ce1012205c06708151026033840884270194109413980c604e209ac063026904de03181368893020c224444d81061132049c07d0125025e03e8096889f020c227482d90be213a410c85f10591fde42f87f68ef3217c3bc481b90be20823adc86b0eb51c3642b870c8fff215c3ff474390ae1d0a3e6c86723951c1e43387068f6b219c3e647b18f6a1ec23cfc7b50f3d1e463da87908ec71ed43b1480b9036202a3fcc81b0ff11fbe40d87ee8fb3206c3ec476190361d8241cc849107120be424882e8faf21243eb48239092208a389c86d0e2520ce4368832905321b441447b38f66211240cc7b310311f963d987e48f7b1ecc3de4817902e210a40ac8411029200642088008ed721043b5470b90d21c2a3dcc8690f711a8e42a86a290a3214c351484b90a21a8a389c84b0d45)) (q (ReplayFast.packedGroup 6 0x210c0ee889712122344066802d043a0d0c451820f11fd228e458808b010a006c044802d200a3aa480c82731f7608042f284832036405423488f483bb210c43e935511b2077442188cf115624149a980cd010a00b4043896f011e4a3c45189a292d3048445549679fba3cd418a8fbc92c707cc2ee48df805a087246cc1dd11da225e421887c9117154487f487d8d9e21e62ab86ea83bb21e49aa81dd10fa222c94788de9117059c0428089010e1c04474935f11ca093c742808f120a23620eec84310f2225c9aa81dd0b06222a0eed3730b064d544b18701010a021c4b481dd26ae259c0478f7506923a224b3d35f12cd0776045808500360224043899f1382059c19f81dd1d1209cc7b34969a6ae3de24b1c089010e093c76a833f1ee24d5c4b1489790f24d544c0889710864d4c9bf93570e020334042802d010e26a44b4899f011e228e0b388a293534d7c82289a926ca093c76a50458112021c4b1834312ce093c7b849a9819a02140168087011e228e10e89a8913f022c0449229010a00bc00d9360912f210c445c70111464d5c9bf888b112e41149af889ea08b022c044824f20892606421887926aa022c044857b0b0a26041279193112e222c822c447068641128c9c24f1ef302240438ed512c60d0c7b84ed5810a022404783431d59260643c93550b0a15ec4c049a99d1239fc18a8e829303022c042802f0036022404387011daa228c4e08981133e25a49148167011e0fdc4d483d71d153b5676a8f75a6be4d9276ac84326be259c1a18ed49dcf0f5c76bc85111771fbc27148b98fde2142457c58d090921e6457884311760d0c9aa8879120a22e245fcee71dae062473648b991723b540b3928f117d3b560458085005e006c0438e891ef211b41f88f74920b16149ab48bb90860334042802d010e4dcc45f821d0b0622ec4578343010e059c7b5820f118922ee43c83770256068a421c3512326210c45d8904917b4d6c3ce48bba71a22bc066802d043a0e9c9aa88791daa0e8c45e88bb118f1afc37a48bd85f21b1c045808926ae22e49b8937d02ce22f49c787e722921c4c86f85b70caa231a45ec5370a764d6445e537da6fe22fa9b8c08b010e12ec25f8577117d4d861fa84869dab1b1c76a858311753b5643c801b005a021c26e937d272214ec45e936103fa059c09093711daa087c768539186724e3c3f788630dc218a445b538f8242139425e84bf26c222f29c6c3a706ea4e2e042808905354e262eb937590461e6a482c84306a2464c45889051f970dd4042808905be0a6a7dbc2f30615210e421935510fe3edc9be88f907463f2a947c57b26fd3f2e7e5826d003600b437a858511ea023c0fe81f1010a021c7408e65030e3a4a7e5c01b005a4a3c0f881211a013ede35f858307461bd27b1c5830a8a4aa2751c669102e1cf2743c1f71d01266e77181891cc9210e421802d04da006c0fe81f1019a00b410e80c1003602247db83a71f9608a487d8df090870e9c42149978c2a187c4d24843849e266c1a8919326aa0334016821d04da022c00d8089132e3a1c7b18201108648a4472889f26e2083c4d94997a6aa093c136808b0112021c9ba8ea32452194c32a935f0dfa1acc2bc89970b0a258a751c57b26c9258e445816712c5265e9c48ea3132d3a1e042808704e609bc743499b8746266a9abc08b010a12124cdd355133533f62dd85d69337022c00d8089005a021c37a86a90d4e4d5c94785770caa4e3467e938b13354e3600d802d251e022444f938b83e2093c69a4cfd810a021c0b38ce319fa063468b4ea3810a4e2444b899f011e0b3c0f98ea2a7134e2438088a2a7130214044808702ce023c7b18e8704de3a129b2d365113d4e1e223863ca70b186c2eb53838b76093c31f5381888e15729b9c08b010e15f49b951939212464c9aa88ab02ce268c2bd890923264d54455816713464dfe04580870b3a15d29bec02b003604ba9bdc5bb049e111c321537989ca4dde1858f658f3e1fc27b1c0850112021c7408f6304e23d929b9c4cb0aed464e9b9833923254dd600d802d03f94dce467837506720214044919f03d60a729b8c085010e3d5c769818d1d054dbe947829ca6db093c1af863f26d720e43d65369904617529b3c1f325cd4d960b3899aa6c715349a85361811649e445f535f81160224920535d8f521e8a9adc7ef09c94d662cf85aea6af00ac00d86bf025d46d601d8075236a21129aac377228b02140439144a6a700ac06581450a9a4d4a747c18d030e3a3a9a9c0cb005605149a8c59f0b654d3e3368692920b1c044824e9f83163a7a9a6c6d10a9e1baa9a5c2b72693077c10b534785624ce29a2c05701594d0e0a084c909ee14bc9a0d20d0a614cfe0f281e70d714cf635c81e706d94cee04082a30e794ce60eb8216a66f17f42045335820e1e4a999c45f08ca15fc96e53318106125c3e6532f81ee0a1c056532d836e0da40bd532b894e104a994c1d904c54c969928e2b045a404a993cebd00863c32992c241044e08fc709531380d64c4a991c5bb0bb54c8698380dd010e0db298fc46b08d239ba98ecbbf0e06320298dc70519794c663828caea62f1c045eb5315a3da1012989c06f0a594c4625386fea5fb1b4497e530f807611ac049530d8ab611223c3c7b30f0d46be0ea8091235e094297ec54b25f94c2e1598398a41f) (q (ReplayFast.packedGroup 6 0x108c785419580d201b49da8195280a38ca0cac4e7276a506403484231b5e01a40358dc50a1606cc24d8e350dea06546e98107026a507e3a6941d903216529dac06f210201a403793b51c5d506e9be86e0a8335044014801909e2502a38cc71909c55046273940f8b1e16ca6b6cd75085e35b2a06c58f0b5d21ce213842308524332273c4e710e65044a078423083a109ca0c940d214d506643985b4a82f07dc1889415a6ea1772a07c4e710e650440379415086610e4a079096a82b01bc85f842f281e42629a1c6d92685504e16182292799504643984e700de01a4a088e491c8e10aca078e38a82301a4a088e53082e503c71e541180d2107c20c8e3b281f16d4a06c029003213d4a05c58507e150266eb940386e205ea9fbc6cf0dcd470e0d581ca9e4701b403482a50546380271ac0290032386635f86bd07e921ce8e184e700d221cc0aa8e349bc7034c06182ec90e7139c8e18f232806034c061806d00d216ac9fb81550aa638146688de30dea21cc15482a51c32388414283a505c921ce20b80691c5a00a400c83f108ce21cc0368e051c6e475c6fa80f100d637140d5848f01a6030c02f87cd0eca1f6c0e584b5073619f410f82ed1c414fde27391c300d24fdaa03ce5108da3672a01c06908424fda791d1c31e46139a8e1c4e7280610bc1e4806f2385500e273806f00da05542a99403276a4204a02d01b085242348eb82231fc14ed6037806d084610ec842901723ae4ed2a01d3d720f550067d384231f51470e0aa93f09e4701bc03481551c5d3bce77984390876431a779d0bf087a430a273c4e700de01a46d98f1708763c6c21c8f1927a601b477c85531de3475c6dec2231de136e603780691b6610e478c8db927a5139e273842308523c94273841d084e108c0368efb1e263c8c2a991d704463bca6dcc029003236b62a983f089cf139c03580691b5715340ad498980d201b46d580d301860ab41528dbd238636b2273c06900da36ac6dc806b1b4a056c29b85570aa636dc21084170dfa36f42fe89bb12f22624284850d09ce4ffe38c86e0a7fb1f148c391192312003c09a53fb883638ea9fcc6b30d5a14c2715ce2b1c254fde0aa8e32a7eb3ff4111903aa7e7457c18853f1a1024fbe20e907aa3af00a400c91d6832b009400c8195025d4fb603e803b01261cb439487490f9a08348c04d95831a3652746ce8d1eba062c74d4e8d831a061c74653eb88f6066a9f4c6a10d36143a9f3c4590c9d4f960538488a66b0ecc2245227835e4cd2718c1f52345369e6c48da91b0e06246d34d899b12362c0c58dce9b1306340c38d889b2b024c913812490e701a403e808310e6365423d8e30a7c74f5c7174dcd80de01ac0348dcd084237226f6c06f00d237b42108de6a7c31b3c37453df88ce0fda9eec5b90ba94f6e1ba82df07554f6637e8692910f24fc0908886a7af108c2179076a7a701bc9e993d5884610bc78753d380de01a46d8cdb3082e36c294bd29701254f463f284b0869b1b4c1a686e8a79f0d4487f46eb8da60d3c375528b875e4a2a9e6c06f00da01a470493cb9f7e08d48064fc380da01a47068fc3046a403a9e4d20506114f1e45192e6a78b0bcc0fa85b925ce4f0e36591709c57087c71552eb86f24baa9e0c58b0b1a0fc29dfc06f00da10a41189030a77b0a0c17253bb9eca469a9dcc2df03f94ede11482231fa14ed603780691c5e088c7ef53b388060f5483b53a78d9247448ae536f8de24dba8f0c7250f8a108c8f041e98d661adc0f4519781ce06c40c5855b0ee6465c9d353b1875e106420247d18f761f4288bd117081d4ebe253840ea75b11ec9d5c3b708b94ea606285a502894e9e080818b02d94e962b587a4a6070e0c98150e786e6439a9d1c55b02dd4e86040807f1c3e0da46ed539f878a1ae29cec56d0a65471e0d78107030e471a9cdd3950d714e661bc939783424a3408587a4a72b128c32383c508bd4e4e2a29358a72320e4404538fa53244229c6c8330f294df636186c70e021c0c9be537f813e12129becb45070e2f929b9c4430c79173e3ca879f0e2621942e786e0a6e301ac034815aa6cb01b410b802d01b9450e17c816722854d861b786f4a6b713341f953578da618c437353538d3e0c32968c3d5259f16ec2ea528f8d321a6c9bc51938b0e16c2893c3d30c3a1752822c5c12452449c3274fdd88b2121a7bcc7d910493dd62f485e700ba4b427b8c5c104b219421fcc5bb07f218f27b3c5bb103a20cc31e4f358cb616f431e4ed586f2029c14d49c183e60b2c14048f58aa64b2a474c0570161210e42181dd11d21aec7e58375019e0334045808911ea48a433d86f50d9e1bfc2d586ea91eb210c0ee88e911ea1b3c47448f59f9623d24adc6cf11eb18c437448e9819a00b410e81dd1f96210c067808b011223d431792290cf6256c47489b7139a27041a1820f1353401480c863b2045256e066802d043a1c044df88ed1392083c32d833d204523d647a80cd005a08740ee8fcb1086256c47489b7130227324adc70112b526061a1820f2041256e47a80cd005a087442189bf11da083c19e902091eb07747e588d191a226dc30b895a91a3189c3088954916316ec2eb88a3a59e209a44bc5550dd507760ee8897121223441a188a3108622c40429355120a21fc47a808f1d7a18a447948d9a08e3af413890589147) (ReplayFast.packedGroup 6 0x1bc7cb81d50552038403e805f0052006412887810f0a1c343988223108a08c47c7846707963ec43aa8fa68ff30e8c287806d00de08a47cb450f874601bc036806b1a3e143c3fc81ab1ee63cea3fcc3a300de01b49f683a3032a03a401e806f00da01ac217843b038a1da43a193cd10de08a479d90250ff240da437c06f00d6416c8348f3f0ff3475c07f84dd0249143e6d7886f074610e4217850f1a3e1fe40ca80e9007a047406980c300de017c0148019111a03fc0d583a7038a1da417287430e924bac092813309ba0c4c1f883530aae426268ac5870de92236037806b0052006468a8f4527821bd2437c50f1a3e1fe41d1819500de42041d3806f111a3e2403780d301860bb443793bf218521be036806f206235d406880250d1a1bd48628581055a1e941aa91ae8a1f347c3fc83a3032a0474037806b00d205640ad850f10de3e241d3888d807a01ac0378f4d00da40c407480d301a2030c1118ff305ca0a441368ec302d60242437c537074610bc21d85530a9a155c4468891114e12f436287190dc1143e43783a3032a03a4068805f004a05f49fd842f0876353c827850f035a12448bb4d4f80de01b46a7504f804a01bc154932d074e4144a02904ea7f70094068817b06aa01bc0369031235e0aa4996904ca35f01bc036903101d200f400c802704463fcc0fe826d05220a0c76191af2099347e1d1819500de01b40c2818d1a3e40c476193fb231e088c7f953fb80de01b49f6d0311eef08a48324f7384523cfa6a7d02500de01b47bb8d4f0de9347e0ca80d1030a00941d1842f1a3e05f421c818d0ff201bc7b98ebf19e23b1437a8f77805200642bf84f189e20fc27b9c7f907463dcc061801901560344012817d0afe01bc23d8d6d0de93dce061801901560344012817d0afe120471a86f49a3f061c0c2806f018601b400c8d1f1d1a3db47bb8f7f015611fc6d482291ee51fe61d1819500de030c00c86f10de616c42da87f927f606140c39403085e4fb474680a9052a3ddc6d493cca80701bc76193f11f114fee1d186f30b6a16c42c7850f06ee0de406980c327f54fb6037802900323c1c9f8856d1d7e44246d647f98de616c42c785b50746065408e80d10052009400c808d031a143c1b9819b0f4a15b48849403085e36b40c680e900de01b4035805f204a3d1484a80ff035611ac24693ec8a1f14dc1d185530a9a155c4468891114e12f4362850f0fea1fe43f488630dc210d4897540981a603441b183989b5f065408e8daea80701b4037903101a6030c1bc837704520b9483253fb85ca49b49e653f181a2030c0128019032e500c0545219a4324a52828c2ad055241429dac0d301864ed29e6d41300de4f349e9c2231fa54ed614982e4a4db006401381fca4c7034c061925105c93c9e0c68f26a45b030c00c828b0151465e04081d50e1543660218f2781c6024a78ec58b25510e8e034806f1c8e0e8c724842b1c72375c2da4753824a1d0c3a94dd7805200642c1940a874701a40378e47032a035406880c30052009400c8553074616ac2bd85850b0e392c0be83f108ba02ac6eb8e391c8a366478ac049232d0e8e0ca806900de38bc6f38e4701e20e8c66a86f4874701a4037806b1b9206ac06980d100be3c540e287690ece1d243a8813306260e8c1cc835506c647f46eb4f1580de01a40c68d9901a2030c0378069004a00640c28187281202a2787c18d2459365602180e31b293c062f38eff8d6613ea77cc06f00d237966f28de9082e379a778c06f00d23bc471c8e47085a3932778cdbb1c82105c72b4ecf882e38326dacd9d082e365a257ce23082e38a20cac4af032a01bc0348db51c5e38b420b8e329b6b50440ca84af02aa36d2766c06b00d2371c6dec4171b9536ee21093fa9b6b01a49e98db68e6b1bcc2d844af9b6a10bc39a84af21b201bc78b44af9b6a10bc2574db984ea02526dac735032a5044037907702aa3c3a6d2c59110321d3239ad411032a10742118f1302aa108c257c19500de4fc20cad411005200646d681952822055425744e780da01a470680f11bbd12be39a84af09ce36942148f249b4b01a46db4989a4c61f12273c4af00d236dc0ca84e70e6a12bc6da81b30b0a119c24d8e351b4a26247804da59b52494473a803b01c236926dac06b1d9d36a606980c324a249b41724da580da3bec06980c300be378c172868d04da3c9c156886a931301b41148efa895f139c39a849b032a01ac0348423084236946dd850b00d236d44c4806b1b4a06cc233805f095e47640788da8895f12bc6dc4db580fa020c6c3847b1b6936e6034898900d636940d9805f283a1cfa39ac1952822139c03793b51e2e01bc0348db308763c6c78e86e500d63b340d9849101da01b477c805f0052006439a8f150e7e1f946dc83f308ce12d433e86369b7317946de473580de01a46d9843b1e363bac6dc806f00d236cc0368ef90b1e119c2bf87351ce211ec2b884cb1de11cd6037806b1d9a01a46d98f1d03661244076805f00fa00ec39f873b10d61f943b58735096a072c77f867d0736378a78ec06d00de3be415282ad1dfe3c741d394058d1a378a78ac0d500de01f40418e71275a3c529dac19521b30554a084f0b849e4362783c0d1004a1e941b9817c9ba71fc46e2c79f062136be035806902b10656a08806f00d206542798daf1e0e)))) (q (q (ReplayFast.packedGroup 6 0x38d403580690aa615348eb8dbf0422370c9288890842301a4035806d043e3702106c3a300be034c035806d084610a47a98f3d0aa6475c1118f3681a701ac766841d08463d1a068c4171ca9030e25f84e280bf0b546eb8d4f01860b5402f808d0aa600a400c848507e1017e1d181951b5e353c44d82d5018603442478e3500da01a406984e71c16363c04184f100be36a4701405f80d201b46ef81ab01fe009402f81350f261d247918769038a06140c3932d1ba1017e278806900da377c2858e1100be0a9c37e8e1480bf06ac71a80ff00da01a402f89710e1e072c0e283130736061c6e894090de9034e0ca83a31b5e353c44d82d50186034471a8069005200642a98dd707e212140698ded23ae36a46ee821f1bc1034e16a80290032353c2a983f108ce06541d18daf1136030c0688dd7090a38d403480d3041a0844041807f1bb24fc437a421181e206ac247805f0d124762106c195074636bc6a7889b05aa030c06880f10356123c71a80ff00be0834041897123ee4762106c0691b52389a069c3a3032a03fc6a78daf11360b5406180d1091e15342ab80290032154c1f8846701a6017c108874d041a04ca108c3a3080603c4233848f0fca12d438089ba81a703c40d5898f026a1d343f2870109690346036806900be00a400c80d31c1a37a406884671b590346021807d01fe06ac07180d11e4d034e0348de91b3a034c71484f11c6a36a2069c4f1035601a47288495010601b47068e3501fe017c07782a512e21c3c18981c50396061c1cd86f52812376a061c2d51a9e00a400c8dad05aa38d444d8daf032a03fc1d1806d00d2017c233847908f61d5492888711b12030c7068de90356063407190d901a31cb4395874907fe04d405e83fd0421030e0ca804305aa38d444d8d4f1b5e039c0618ded03563c3a061c04324a2034c06880c300d2009437286f505ca09b41bc8371012a0d4c0bd872d06261d2494a870a9b13226c1d1806d00d2017c6ce8d8b1b1e123c21080f1035636846f1867d0d1a47641568da290e3494406980c300d2020403e8d910dea0a14172475585aa11ec6a7889b074601b4034875500fa36746c78d93084236842a991d7043e36323aac2d508f611e4233889b0746065408e80d100d200944388de91bc2362c2478ded01e61d540d981af1bd6373c2b68f07034a05f23aac04300d201b46ef82a500be21ac13a87551bb921c616a847b08ce226c0ca80ff07460344036806900be00940d588711b3a363c6c9848f01e20a9425789710a1607146cf81851b1225e62b6817c90e306ac0ca87118086038c787470ba2fa373a257c1ab01de1e4a205c1fd0bd50b561d1889b12f201a420584af054a36bc77c80ef0356065407f805f1d4619f416a8e3b075e0124388887112e20ffc0e191970e1606140c68e1f03a236d49168dfa90e301a4013808110e2387c3b6d2010d251c464bc82a501de034c0688069004a009c1cd87110102020c03f93a11c3e39446ed826b0f4a0e642b6866d064a1bfa388c0691c7601241d781ab12f203fc02f83ff0e561d048cb870b1c3e07446cb8dfb024a0f4479391bd1b690ffe3a383ff0e6d0b561d1889b12f201a420584af054a3be407781ab032a03fc061805f004a006420b848f05aa0e6c72181c5030a061c6ea932d1c3602040c691d91b6a119c05542d5854a03bc0d5806900be009c0e5876d12e21c44040807f05aa386c6ea826d25d93a8e44d8d4f1b5e3bc437286349cb309443c2933a9c8706ac07f806900be1da44b88749010201fc0998e1b1baa0c4c9774d9780d200940c28187265a376a4b8c7690eca1d243e683ff87fe04d2205c89b1a9e36bc1d181951df23bc43728971081618d24b8c0690de21bcc1d493b524c625c46da440b874601a444d8ef10d1a390c24e89790bfa19f477c81ab0032102c71d8cd301e21bd472c808100fa386c6cb8585265d3966156805f1d45102e1d1806911360654778868d1c8612744bc85fd01fe105c1d78cd90dea3964285888d2236102a72cc3a3082e226c6a780690b563952721ce59082e390a4bcc06d00d23b3c703489b874606546a7889b1b5d25c613692188e3312fc38c489b8846107406a80d10052009444d857b0b0a375c2c385ab02fa11747d490a91f024284285855b238d226e2a68553083a108c7b984291e7e3f0c7c7889181a6030c37a82e506f225c409088910806226a4b8c971080625e27c7c06d1f1d3f0e7b9806d24a23e3e839905f201e475c1118fd69ee738d46b74f3f8aa610a4211841d058601b4114903d1f86475c8144f3b89b61ae2748c18d030e3a426a7c195023a4dc2696c46707e10846021807d01fe06ac79380e30e5a1ca43a4870d0f9a08448c04d1f823a0562278c029003211fc278488d836621be28581348ff34b2c1f847558032009c398c5e50405143e13a809087970f2c217843521850f2e84b843b21390e8e1d1819500de143c7d187f91f3e0f2c39880c3003202ac0378d2d0b0e36a2398c06f1a5a36a423f8730879701bc0368f97007a3a6c07083cb0eaa1cb4048826d24da21161118f8e8f0313741f84755879601bc0358f2d01fe01b47cb803d0e86088c09282311f1e13747d891d70e633e9c2178fac879701bc74d806b1e5a03fc01e81851d1a0094068817b06aa034c061806f074e4cb47cd91c900da) (ReplayFast.packedGroup 6 0x4b2434785870c0a05f409783532242093493587030d062f6c57c8a1927464592935d26b0d0716ec34192a6a4d732cc5a08a5928064596090820f1de93b562c691648053247c014808b06e2515c76a839324d621d2a2ec3d724ed259e1eb8966a8b7205c3e35459867a0c22a2bc58d0149515602e83f4a1cb0f5c9594ed5814a439476a5385a70a513c230545388164e1423254518192036c172544f8b0a16c2a26c5850b59512e3818a8317762ef457981f70c120bcc19f93c6a8934dd4a135447849a4a9a9bbd37709d551160908e272645510e3818b26917b14e425e88bca88314dc9fb543f8b721b2ca1ec2f3240a471aa1dc2f30d961c4aa1cc20f08064032a1bc3fb0bfd230e2f685e907d6230a49fc05f127d50d61798308a8674dd418854318a9e1b4437353f186e605d49f8542f8b764c8c2eb83c90c0a12243478695011a1964161863d23ca0a02a16c6d9028214ba823c1210622411c3ce83c90ec2122404681908dbf1b7c2eb542b869e1ba2a14c6cf0dfd509e179833b06115096179833b03ee0c22a11c4751ef2176aa10c33927c1507632c8692a83301540585413867e228c6d7541185e60cfc184540b897a13929cfc3c3273d5026315868ea80b06ac3c9540396820cec5f0440b806a0084205538581b603249c253fb811e11d29f8c57327db1aa437a53d38d5e15ca9c2c2e5249d102e1e283b708154be61f885eaa5db015405551b7862e44747db504fa6ea0c3a713c825104e1e7c3f78917061d24a61a3904e923f15ec2d849178d4213a2489c6050d1d22060fa92e68adf04848db417787ae44b2052d0e5014a00a41b8839327da4e12052d0e50afe4b2435e8371014a1a9471381770ade058c90a845301160e441c792f900d601bc9e98535011a220438192ec9103247c49988811252234c48989170b764b0417986c7097a1d8442853ed8116128c16092f8a7cb44840db817ca7a700640138203053902962bf845306e2022c88f82df25f61aa414b829b0ae602940bb837f01ba009c10152f990ea4be406e480390064a929e6c6d50d714f2e0648464a7830a1434953bf86ea4852990c83710364b3a976c95d11d60cec02f50e5a1ca4c849765303a29a0d7a976d303266e1bfc15c86a525da143a990c25706ca0e4c1b880290b0a4e14251846526420edc04f8488a76f0abc135530381ae036498153b58042080a9d2cf6509c54e8e1a3833f15f12fa608e830a81ab1c0c5f44029805203529d0c4d3006d035606a8464a7330f142325385a1c21a9437f537190ea1a4a9b3c54b0da214aa9a1d15724394cee3f78824a66f128c15d9302a60b0f141db85e6a60709ac01a8464a5db161488f52dd836a04440be52bf83d617aa948c85b22be1fa418592878d4213926e9cdd309c94a16365910c9bd716ec6f5527f89aa1ae2429c6cf24b921064298840a4ef12fc952914b09c549ae931925ca4cb1e64403480390064b02931c6a50de9493e2518692a46337340af522d85ba0a7a90cd2af22ae468a900c5bd2421478e2de86c90e2547861ea912ea3af0bd436485b924c9471e19d8fb6a37b0cfc7db51b78f3e3eda8d7c1fb0bd5465e5318121190544364168836a1cb15fc2d850d987d6122209bc063026d413e19f8afca08f374c27542b78c324b420efc1df056e09aa81ec10b025d40de35e86f4a01f181c9e34fdd8b0e4e627e1c0e3236d3e3e0de92769b1303b46c440d381de034a7b9c0ed23c1260630a89809ec315249a14f53837e4c1238ac0ed0e29362e0428d8a9b7301146dc4f3f845a4eda6ddc4291b753cf60d893a29e6f15fc7ee4f27893a4cda3b9c0e70ee53c8e2c392869e1f010c9484f0781ce493a433c0f110cd217e24c885e8f8712543e148578556215a42ac03b10a90c7e0f0831e937701744dd4755891a1d5277cc1b912f1084607b82109de7010c7934ef18b1a4f9244fc585113d3b3e1a888969d9b181c973413380c604ca751c0f900f1363e0dc8d8e9d3f0d449a64e91837249fa728c2b721c9390e70f88fa9c4f15cc35b836c9c3f01fc04092ae9bf3387c6fc82291fa9387e10f82231c4d386e0fb827e9bdb4aac0fb92bf107937ae0fa93848d0720dc40d81f50bad190604180810d0619026f1c60d26cd3786158821a9bbf00c400e82029bbb478c001801326290c7e18f82189baf075c10c4dd588ba48a26e7c5c10bd1373691881609b97128c15d864b0cf5370e2d292dc9b7f01640974db5a116424c31d90469b5f0f5c9914dad9d223a7c7b04da98b0613e2311c6190c1e188c6594da388460f2a439c6250c2230ba429c87310a5368607c82ec9b3f0db41419128908321cc72b88411cb536766018121145521ce4398ef29b2f31f41eb8c569b1f04649d24d8b80d203d48864d89887212da6a7c0f5250926ee14185e512e30764100489b899615ca448c1b925b521c6073849310d51d561d8846908911c3e0db836905720c8c08881450732053c3d284d126061b54295470ba79608a49e94689a2ea45f2287d26b073113c62e384570c9d139e0f881f513b50cd62c390ea865b022c0358335065a45a435c83c5006d0ffe0eb821c87fb097414b43a38d5a1a9c359916905ab0ac410b4211850e083602b80a880bf017c6a741958b1a0692069c18d0a1d017e035805f00d208346e58daf0746034c0ca8dcd1bae)) (q (ReplayFast.packedGroup 6 0x542aa7bc39129ed542e5dc8a8303ee53d45db86c509824f241c78af2951f1c0c3808a8eaa1312fc25e8bc4aa0f1c043818bc0a9f30f5ca7c417382e61aaca82c58706e61bd2a81c5570dcd540635b89258b3a2492a7fd1b1096953f62a585b482e753d40b954c3a986030aa7dc43b199153d62cf91928f231e4414054bf8b7607dc17994bea5af155c96b4173870605ca9d2c7ed1046378a766d1711d9905ce1b9817329e653d4a7294fb071e53f456d8beb18b62d2c1eb93a5284953f62dd9447176a2abc6259205163153ee6338abd19022f0c2dd9205071e2c9aa7cc3d517f953d69f88cad18de2b446458c4f0b7612f41eb84e30fda208c0f985da938b0f544e254f38b0e4542a73c60518e7155c9fb49c58c42258a465c3d729cd05ce9f8837328d253bc63994e529ea53cc0b9838f072253dc4e288cb11d6263c2dd9204a9ef464c2d080dd013a4e3a902c6cd240a5092a79c373187e009ca7954f598e653945e18beb179e16ec1c78b010d9a0bcc76b83d5174952f65e18705190531ce9f88cad18de322c2dd84bd071e2ceca5e8c72a9e70dcc1b6913b07264c1ca78c5a12325242e485833900bd53be1b994ed8b0e4852a75c1550b6953a62c79192a9cf0f545f94319897e0c62a72c4bf0982319aa71c05f12154fc62c3859d27e14e469c890dea9c31a84a0154c5a98a0c22827c1f7209e4c8aa6fd13f0755537624982ab0e75228e45185d6a9a71b1ca694201806a0802a6dc7e50edd51f62c7947ca9b30d145ec54d788861572a6ad1b1096136be1eb8daf2676030a990d321296539661518e58a9a70bcc19f87131dae173c42c83090ba61b829e4c2f3067e4f22a68cf6509d1533ea43879490a31b341798850a99b0f5c1ea8bfaa99714dca64c7ef0185531e2aa93f6a98b4dd499154c3a6764c8a38ec71d103922e645c84e8a9831cec40a8590a97f1c4c40e8cfca97b1b34902c2f3240951063029440a9770bcc366882ca973058c0cf54b783ee0b2c13c54b58aaa13e2a59c5bb0c7d4cf699e8c3e8f231e4441354b183ee22c2a57c5bd0d96196ca56c20f0c0152ae9c8863ca95300d426d54a789d24cec96754a58c164b9aa51c1f72869511e22383d7018649dc3f681631072511c1b654a1a4d21052a4fd33b0bb952761eb945ea6f30bcc25f9378a93712b423854998b7a3b5aa4bc6c9097a3b5aa4ac403218d524e32c858f2851524626993cca91f1284230548d89a61ae2a45c44307921202a44c7410f81521e8a4855ea8b30bcc0f89458a90b163c31e94838cb250a2a40c4a108bd51fe1e8912ea8fb196437f544383b2510aa3dc8630dc151e62c7855ca8ef1f5c3f65475897e437aa39c01f006a0fc2a38cb9b07a22eaa86cc6150c523012590c6c70d862c82051c58d01464362a37c33d164d51b617986c7062d51ae1a49449867a5122a34c087005a30faa33c46128cb12842519428a8af16f432d863e86030c0418180368347021c04281a2a8a71b1c3628af4a897036c06482e8a8930d145805443855e0992a17c12522e60712a01c1f106114e162538414a63b1af487352b5a22a07f2871c3b708c5228e34d88a2a153014c0544e55a152430420e8e549f7b4dd49734f05868a2faa773c2b10d2100a60148c798b064b12639cad117b2509459d4c3f86da0ae4132491f8d7e16249b04853886e10c42129096814b1e6440d830f014a176a341d0e30dc102961e4811d09f500a6429891f00521aec87380a507064e12014c3830d0600a498e49678e062efa429c91f08c6214c2058683005230fc4298ab9123e118c1db83c50786008401a846101b631cc10281f71e0a32044b38b2318f2087460383d31dcd3c1601486830e060e0c5df4853923e1a0c014846109464ad45df870310a63202014c3830052247c9c240299e0a00a435d945725913c16014891f10a61182773c20f1f79259e35d82fb0da61ae2014c3830051244e230846309464ad4205431989822ac2014c683123e0e3c4b38bc3177a2bcc19f85bd05e63b9ca29802908c20c6425189129dcf1a0c1c78af305e62ef42de833f123e2eec30483190052512a18cc6c71772110c230925d0daa2edc26088510d461c4c405871b10b2157418c85050dc1259e48f9467071e1a0c48f844312ce00a4a21870318ee2af40fb8585289250ba4b3c38f0886118492e86b10d821b543818c6f18ee2c9c63385bb05e60cec26088510d4620b4405879f106e158c18492a702c607dc126912115791a0e48f838328ce5194a27868307060e3c48f846108c6036c06c925d006a00cc35886a50d821b544b38265280616b429b8ee70e0624a45468bdd17c62f5457e81f70b7212fc17993c89dcf326c65c8b4b196a316c25e85b905e63b9a4b3c46101b2118c019814501b600d410e83b700424b241a982030b0e04bc7828bdd15fa2ec40fa89669e0b1c0c1a28cb518b629841eb81211e091a0e1c1891f28ca1a0ca33c6bd28a60dc401492c908c2118c2c380d924ba493c01983c5076e1ac40be8d9f0bd5519648f838310a6118401493848d07513c341545fa8be4b3aa31c4bd28c30f54968945f91762092341c91f08c2118c06d80d924ba00d401986b10d0609942d894038de6161c0be836ca4d712fc8b2c4bd19151a0e48f846109460e3c06d8463006a087492e86a50d62008401980d90886) (q (ReplayFast.packedGroup 6 0x573e19f834715e1228e0908fb68d2f1a5c45155cd891a12caae5c5470dcd447688e942695532aa430b8a92ab93128422e53378b76208c41c93370bad571e02e9562aa571694a95514da29a157aa9cc0712a5a54e28f8c0f323e157160c9817cab8745a410c5595807a04040c380e902da565403a55c183661414aac53b189364ec2adfc48f0a0e4ec2adec49507661012133c101035205b20f3c26704c6079c32755bb82223be209cc1b3027156e61d7841909c20f6aadacef3252604caad9c5c10ca156c63368650913715f444d47cb8fd21f2a288c1f5201d131607f84c50a214b0e2c592c2ab5f192c22f55ab883a42aaad3c5071f89555e2c59136a9ef1824973547b85ea1c4a9fec50b109d4e4e17c8316a66f52cc0f5824d052d4c563368964a5b30b7c34852579dfe17aa918c72300e9034e02180d29ee7123c7b950d18b1e555a787c58129ed36e632593369b1706fc6c543fd86e20ff2072c0e51b71370e0718f0e9a3f15ec6e14b498afa4b625a1c58327252cde369834f10f12cbe24692569647018c9fe4b1583565562574c42f008201d2427cf73084644644278015000a4c524fbc07f244d262e027915a91cb0b7416b80dc91c715ec4c547f58242469a220c8e511c656ac22085b10b6a168c2d0855716961c045a495a30a2744fc3494441ab6656ac8918b2f0af6160c2c38b37164627dc26095a708820ce41a88b4b0d8a04842728b0f0fde18a4a3d4441ab56448c597857b166e13042c28b150b0e27dc2c18b230de656cc47288e307062ba40b392310aae2d2c58786c507a256c4ad78b4324ee1f2c3fa87f10c26100c868846b0ec6144c220818f026201c468f523187160eac2d992310b4203e4ad255a795fa56d42ab95a6ab6b56cc2c18b232b56448c597857b166e130458795b10fea56d42d955b780b60fc2adac58f22ba2d0aad9d5ab22462cbc29b85b50b062c8c29c8b0eab631fa440295af0b62163c2ce8b37018615741e483d10886120458a55af8b0a138c1e88b14ab5b168c2d855ab91ca238c37e85b10b661bcc2c18585161e14dc2ab854d16462c545a58b2f07a21b1489787ef10c61c0c3808afd169219cc1c5913f29be1a5419c86050dc156a62a98da8a58f19cc96355a78e062d2aad2c38b07120372ad1c70315f948b604d922c8a63015c02d819a890f021404584868287050c29890650a5d568609e8336ab3f03d4056559d8b860f942f35587ab0e2f0aacdc5ed0bd2170c1f855998e062492acbc54d27f156563a88720ab27066c0b081590a9a4bcaac8c3772519563e25f84e8ab1b17140fc85e8ab17163481b55898b8a5572a46c6d92919561e5d28539179d5616338956f0d25560e1278278ab0318545cf5511aa2214ec29f8b98a71b093caa0938d0c7d55fe3cf88650dc155f61f38488aaf716642d7557987ca133427d5577810e02241b64eada0823f3413a8eacaabf17ac02d955eaac7022cab1555faabe4be2abac0c1019a0b92ab9c45f0b863dd2ab8c2af04cd55be15782b50ca155b61578262aad7093c1ac556980ba179a8bcc0d722f11dce0238772aacf06dc3d25565849e4862950c031254136be6458daf1935558e1db8036aac3118c2e1955f876e17aaaaec01f006a4be2aadc135001e1f32aacc0ff0269555e24b90caaaab0b7c14b9553857209aaaa8c63b04a5553e1e1845ca74301ac0dd811527420512aa6c55309f9552e15e8216aa93064c0b05065894a103a82fc50b244d38a6714905f083a41928b2d4e522ca31baaa3d24f08c154ce01e80749e7f54cc6fa8f3f1f7555161a28bceaa8707c4123554183e2468aa9ec421087638ba93fc6d924fd065e0cb86f485fb0bf4aa0552b89a254aaa99d53d2a65550617f8036aa7f0afc10b553d846a087c702553b9c6e54e682c8229204150b636c84d505fe1ae2269c141285a14b4269840eaa6f0d145e148af814e22baa9ac53f16c154ce8058f3f1c4154c618286b89bbb019c6ee5325a64a0914120822f1c0554be086810f0d7154b6a91900b04623882a15c6d3285554ae2c08570aa53037404d8fdcaa4f0d145f65525856a0bb2a91c22b04863812a90c6bd06690e0604d829a86ff0dfc1c0551f841e0922a8ec587223d546e1bc809b05ba0a6aa8cc4d708bd545e15782e888a3442494c8451222554569ac951295632ac429f853b152d2ac6558853d1529318e631853f0a76304a631cc070a7a318aa89c7010e062e8c5e68539178154465cb853d176d317e62f853f0a76303262fcc5f0a7a3002a87c537288d542e2c3920b02e55406a0a83089b8f3d1c6e384231e89449e2dd912681ab1c0406a54f782ea15daa64c68523b151a60fb8ad8a88f161c2da5413876a10429f8c5bb0c7936be2238c4a82e705cc532c58712cf154c2da492580be2572469c85b0dc105ce1c181728b9f12fc25e8c8882e705cc46986b705f6259c3818bbf124a173a4b3c8d305f61aac17881732a161c0c873950112ce12fca888a6515e207dc6d74967950e2bdc5d581f72825234e0b993f1071e259c46987030b9f2f545468afd03ee24a417984bf0d8e0c243ce85cf2991234e381838f27e2234c5438a65097e5442469c38f07264fc41b994692a1e12fca23951111a653dc57855118b76534aa87caf70c3e0cfca86c2f32961259e0b989672a1705cc9f885bb0e06) (ReplayFast.packedGroup 6 0x9bc12288c5116e008c06580cf0182033446f82e506a654e2462c6e904de08c41218245118a2724044838f121225541bc8085003600b49b78d1492ab0334060808905ca233c127900306424102374c26f0462033401682170dd124deaa091f52b052316a3789af0c1a26fa374c8ab0dd202140438eab1eda06247cb46e984de10a44b0426f84de1814a1589bf0c2e2582212c18b1d2909be13784250c0a1ba406680c100360224016808705ca210c1d2836d107f07f435a85e88dd31ba41c188428dd3151c45b86cf010a021c30286e70dd205540cd8da7107d22de042808911da26fca2489370d96083c45b82f306e20a7418b81eb223922de06680cb073109be2a3826e91133a34769426f911209bc408c08501122042137c01b005a07f4137889d918a185c45b4889819a032c421839884df02140448d91111236341378d92911309c41398df2907f227430b888890230dc414d4597819a032c0ee8398884b10942a3c0c1248d109621296692cca599c2f885f5019a00b430293e1042e385419186fd1b82165c7084425acd20334016821d0116022421285471c02382cb368e15092a0ecc2f882ab0cd626944d9883f2482461c4db8619080d109621285478bea26942fa8954884b599401580cb019a00b410e85471b82051427f84248a8f0334016821d0b2e1bf47084425805e006c30288110c16109420d89af130e383c703854707e920464b094311291165e0438dd1035e022c70583b3092a00bc00d850b0ab6165c4098811230e1f3c20284490836119c1f98e06acdb380431d8e14acd713cc1fa4e17926e1c144e64df1868a24da6c8cd911be209d470b5669819a006c01682171c1208941018df6accf18344d75665934a25563108954a78319b49e095b0acc745fc2425635806a00cc182560d8b1656d61bb90369dff16241f38eff13790c0e2e0803304ba0c0c95b92292242128c0bc845ca8df02240459228a35f0fb48d743fd84ba0dc41fe8d0f853a263e07b80aa8b3717140fc89bc870b0dac35c41a386920ce408e86ef0de21aec35f834503460eac5e78bc3024228840d283390d76598ca3541a3860e0ce435d86bf0346319c687946e83471aec0d1964d2cad068e1a281a3060e0ce4b14811d0dde1bc435d8d0f2c6a263c5e781a52c1a0df41c280f702c60acc5c280dd234a1eac3f586bd0d76324c3778c1707aa16c42cd80c31915343e189811d0282056407c964721f61e0c6928d3f1a1e01446738d3908de56d2b31c1410f060562b28c6bd2ca1597666d965d1afd59860d681caacbf3f2c0ee565d884635dab2dc0ff036604d2b2cc3492a89595e19e8b30a8df1aec35f834928dd595635e86bb0c6d594e3818bc69ef311dc7bc85dcaca30a440ff564f8d3e0c22b26c6ef23bd1e5e3cb87a2ac971c6c418564981d201d2b23c6bd009e080c0ec81ff0de21e0c87e829aac8b1efc3fd5171a2e21752b21cbc30e022f02b20cc090e02302a3dbc7bf0f6d58fe23d83f6a52f039cade846b252d58f63958092ac7703b45745639824228c2b1bc7032a2158d635d86bf18ce048452756338b524972b18c051239558be35e86bf239558b606c910eac5703740dc960c92d31c145f041a3823a1bbc37886bb0d7e068c4b48984a3df1bbc37891eeac5314dcb13c6ef0b6956e602495b8ac4b0bd41afc24f06bd52b636594acaa8746acaa1562385e61b2c107833d28061804b10c8290f29587e04d829eac3b1afc1bc926eac3707d419e82f31161586628b840c9bf737ec2138ff2ac2f014c05856158b120f9c27b501389a2553a715d0131c5637fa809d0130452088c7ed50139f9208d48094de981d603bc0798de89f4303b40748fa0ac27018407582a30e75584635f857d0de950be07f81ab285d582e2bd858702f9567e379829a8fa30ec422587d107b94e06025959e8e3b12fc2dd83d70baa111c38e5141a25a12f48a04f5989824e02744d60b1d12062c7ac560f8d1a372a087c10b021e15cab06c6f10dde067ab05c18d1d113a0e0c681871d05582615d826aa7271b2c7adc20f27253bbe7ad96091dde416410f9020ac13582411b8225201558267e8822b1f753d6e7ad8241047608bc7dc4f5b9dde088411990129ddf3f6c7e482271fc93b962c484fc9d330f4c2ea4d179d32345c0c68ce29d33062c0c38ce49d173a2c0c581871d313a2e745818d1eb53b4e7698e709d2f3a5c73348f9824223e276fce771dbe06247774edb9db206247744ed39dd6062476d4e979da606247724e899d2e061c7445601ac0a5802b03c01d21f529be0fa81f114dd581630a861f0c4a32c2b01c04f25695806b008cb70c2232cab00c60d0c3632eaaffc621196d255e31d8956a457038c0c68ef32456073246fc8df01b957f601f80748653086c10b832922d157ee01783f2abf3041c09a55f786ee0682afad33f04c557ce250856d275557c60db836924e1458629e86c50c520d243709161280557be25093aaabdb164407e95eb8ab205f2af4d33f2269579e1d98495080d579601d8074abc73d8c2c1855302c216bc0ad84f9069606f408a8144abc30be41ad55df806a00cc18283baa3a706ac8e9918092cf160c4b355dd870e07723dec7bd0e65576e02785e7040553b61bc94ecabb303c40e255d787464d1c2f555d5883e12c2ae9c57b0b3a15caae8c2bf0435))))) (q (q (q (ReplayFast.packedGroup 6 0x33be67486f1034607ac14e813b04da33bc67a8855265a34bc0c48d2099df061442a8cf499d31af435d8ed099c7014c097477188d23a5431d87dd0f9e112a0d1c2d905be068c07480e11a4a46b467241a38d7a1aec76881a30d7a1afc16c82df04da1dc469f8d6f235a0a0c02e8cf51a1a4f7c8da4771834604ec35f826d1a1634043b88d2b19de21540c2818d1b7e34223b8c2831a1a1bbc35e86bf04da01741fb8467090a1dc48da8ce48ee31af402e820303ae073c01386bf050634341fb8467027609b433e87711b7e46d46758ce919be0aa401e80750e3e1c9c3be87e504a6219c2598d3d0c7233dc05d8ce322261564aca47718d7a1afc68683f708ce1bbc37886bb05be09b40c281a110aa33ac6748d3d0fbe1dc4118822d19f233b434691cb06a633ec678831310ad34f633e8867096633dc24581b91bbd340635f8d251a72339c42a8185031a3404699c05b025d342e0d186bd0d7e0a4469c80571a160edcb1f4d0b83460a4469c805702761af435f867d1a7a342c03a803d1a0204bc05383ee9a17123435e86bf0e4e1f94259846707dd068e16c82df04da19f40208e1903460a4469f842f00ea1c8c39387df1a163a5469e4d0b852234fc143813b05b219f43e487e510ce350c2508d0b1a66119c25984930dfa351a699c6a708c234cc328868d1a89342e2ac856d1a163462699c45d0a6600d41d68d3b042e123c20385f51a65342e0d486bf00ea56543928d010ed6014c679c12f030a57620d1c26d05be0b6470c8041079204ec37786f10d7e19f424481a319ea339c21782831a1a01d439387e510ce33dc68584a91d2a33cc22e85590ada338c0d081a92b2a36fc66f4e9588d25732685c6a719f619442499481096611a467941a382761af435d826d1da2010468581a31a7d342e02086bf00ea21543908185031a1cac6df92731a1538660208d251a5e46b42178ce50347068c9394ddf8d7a1bc4170887523ce347604289870539068e918872c8277068c09d8cd782aa589a0d1c2d900621a94355813b02120b7c35d81a328d6085c19b41a38346335c0748d2899af068c35e8d1d004a00ac43a848b0066007435f867d1ac60fd46ae8cd7085e492a68ec0d9037e359c6ef8d1d1ab9377e019801d1c3134760d1813b0212042c68e8d2901d2344c0d780fd0066335c38f8745111a04d46af84ff0829335e5748d628277335c35586a90276046c0dc8eaa99af1af46ef81a3004a00ac43a8e950066007433e8cd71a7e122c35e86bf07ea34e4769c42f24962ba266bc1a3004a00ac43a8e95091619f401f8ed31dbe335466b4edf8d7a1aec3194ed383461af435d823d0c6635fa768c63319a93a5607680e91a5d3376076843919af12dc8e680748347007417090fb03463362666cb9d09731c0c61441a38d7a1aec25c8633034512e666382df19a60c4c17080fd0cfa3334084810b198633140d791810e9a1f9425c4cd38d760d4c66b44b9824e334c07884b899af51ac6684cd38066007435e86bf08ce0fdc0558cd308de32fa666ccc701e21af46ef8cc905c20074019802500561afc16c867d1d563a543468cdd092633343ee84b308ce0fdc669846908de335c65f84a12c5602aa666ccdd198200cc012802b0d4e1aac354826d0efe1cac6e18cbf050e194466682ab03a6094c31d8cd70942444c06e856d0276046a755c6ef0b613a56012802b0d561aa488781bd0372046a742d1b10965335617081a319aa3a146bf8d6f1aea10a493d8cd89d274d2c9a3829c9d0b33540d1868f240e35ba66ac1a319aa10d46bf4e2b829a0cda66ac1a319aa33626bec6bb06a651ac6b44d0d806a00849b74cd583460b8487d80511ade068c17090fb1afe007c35286ab0d760b7c218868f1afa54fc0ab814d066e51ac6b141a385c21a3c66a842d082e10ac2178d771b02336c0ab90fb009a35a40108d0d034613fc9c24cd59c561e0c66a8e351ae610ec6694e3580ae58ba66ad65d084210ec66a4e2b8d1e1bbc35e86f10d7e0b8416c8e8507de38ac242829d0c9638d41db84a323ce0fd400f826b037e00a2742cd73087610dc6698d712c8e055c69c823b1ab938ae37786bd0d7e0fbc02e84851c2b0edc1fa4e1385564c22707c7931646382e00a84049c0338047f29021044638da700ce01046208946fa4e019f7608f47024dd19ba23f241228dee9ba308e411d8e1293674c94a96953a92ab055c0654927822e05ea065ce2b12aa032c4938e2b12aa032c6f949559c5608dc11e82251c05249e1158dee91ff108c20b8e4091a310b485f489d9eea0fba2b2c4790aca57ba41fc66d0d1d008e0118dd1107e1c0c493483f91a23f2c3028955107e07741a58dd128de008c00d8089005a07f444e89b311fe07c41a4824f1f9920fe00d802d107e22da6e8c615004537062de93869b5b1c0c4864d9382ce4db26c8c6c7279124b649688b49b1b023c0908190936f12f429d84e4925b2214496891d122223c4127808b010a0224043808f1d623a142238167120126966d68ede93371c0c9af892c890f16241f38486932f02140449236930f006c016820292ab265c01149318e061c0449848c5888e52ac2ae48b786de55da011c023005e006c016802b222d0f2e30284290795008ea7380228dd3266c768426f9d263d540c58ee2819708c4121823d1f71008e37493550c0a) (ReplayFast.packedGroup 6 0x38660d58e629a070ac49a3821b1a0639926efc0ed2cc135be2468d6b8762112a6b3c2211cce08cc7358d6181f20ac48f94d579cca08ec7364d55a4d2103a109c2c1275e129c01780dc8023003c0088212832b0af40ca8e669aa308dc7354d498d0e39d26a3c6fd1cf1350e24890f49a7b124c73a4d318c7209aa697c7df0fb61d24aad4d29a5ea103a693c06901f20372692d5bb0ada4a341b981829a4319f41734d11835a1652683c07101f5340e11c82231cda0c9c73347c780ce123404180f10f8e105c20f8e6f1cee49f47358d131a061f346884d038356053472f47c781e2019c24680831a0e39ac6898d030fbe46240d681ab1cf2397c3e38cc119a51f1e34287c69a2f0dcc9464d0781e20ecc246806901f249f498f8d071cf2345c0d581a91cbe39840a680871cee48d4aea8e7d0fbe461cade840709fe17f4979832f1ccd345e6838e7924fa4c7c73780f10766019c24680831a2e101c3e091870f9e1f7c8c4844b1d2a19743e34d17a4fa4c7c07c8d171cee055c8c190fb1cda399400f822105aa399a68bc0f10766019c24680832baa1f743ed87e10f9e1f343b5844b0542072c331839b238239f2683d27d263e03c424684b10fbe461c6834d03a30e56f468b8d031cf1345e24683b3230e101cade84ff1a2e06ac0d48e5f1cc24bcc1978e671a3717f43e34d179a2612348c395bd01e2019c04187cd0eca1f6c68580f11cee3304283867d1cbe18d40a590fe9a270a8415182a51cd24d247334d118eca342a686ce771a17055c7368d09873a072a683d5bd1a07142c2818e5f19a7053473b45158d0a12da0f0ccdf003e00d40f181e10a2a032401a8cdf082a334c2d945158a2a105406490fa8f0f33b473342538556094c3c386649a030ec493d8e6e99df0c4c73492ef1cc11f8e73a8195855a17f424e80f30d0a08a46c382271cda055c73b8e631982107c3ef87e3230e205c20384090cca0eb41d98cef0a0618e47398e790942065422f4cff891e39d267dc0ef1cc533de0d48e6299eb06b47314cf189fe04d20cac1a7035606a472f8e61022215b4add87a506e60652677c013054e1a14079848f00ce43d242bc241045608dc7368e67042a39923bac7751b0e053473b841f1ce91dd62118e748e1f398c0d481ad1cc239e497985210a4e337c38795c31ccd1c3e97985250e1e39a4738814b1b0e053c73b842709fe1dd43e3c6fd1cf91dd63ba8f27001247b23bac49d0bfa0204156806b00ca337c20382230f8e461c3e48e650eea1c9c42b831319de462494580751cc639bc01c81a9035a398473c808702224bcc2938521222a3d4c1dd803699df03a47314ceda1fa39940a582211cd933a60a58e6c936b26d48d24cd986c20de489a4cd786f2026c0d24cd5a58e1a4a45fc8bf1c7a108c85348bf882e1074729451b9d1222fa28ac51b0a2a1ae2669c51f0a4645a2664cd3f1a7211bc6734cc7978604845104cc58a521ae2661c4c1118932fe5dc8ba71eb22eda344c58d09010c1e98f8f12827f04fc78f846d1ce904fe23784691ce504ee01a81e32aba0fda099c133027604fc66341938c661a3a09fc13b0d760b7c09f835328d634a209fc13b027e055cb148d30827f04ec6949627199204ec35286ab029a0cdc65f8d25060e33fa09dc13305c20b7c09d831319a648fc16f86bb02760c4ca3583531a0e09b409f8ced0266334c37781931a2605342da4193831a010c0d58fc2827f0b7c09d83130266335209dc13305be04fc66b8ce919a604ec19081588277335c0998ce91986336409f813b0de23a4c0d580f10d7e338c0c981850d123312674c13f05c20b648f94cbf809e32fa66bd627027e04cc16f814d065e334a664c04d05c243ea65fc6bd03ae080a09fc13f05be04cc66596270d4a1aac35d81571a9a38aca35413f82661bbc35e86bb05c20b7c65f806b1992334c09f8ddf019e16c4319962c999332fc0a696269983123c20f84b6997f332409986ef04da335c6748cc3197e4a54a758cc099d3332466b81572c4d3386010840e99af04cc35286ab0d760b8416f826d066e51ac6698ced1a264a5491f8d0699933b7c099829119921e0c1128cda99931e0c6644cd58f06334a0d1c0ff230904ce09d86bb05be068c66b828719c20d4c1898321064633a466a868d044603a40308d491a2204cc6a88d55010206ac88c94dc99ab33a40748ce105be1aec1a9832306420c4c66b81a302763354afe871f0e8a088c099c6bf1a2204cc8be8d031a36064c6714ce999c20b7c35d83530642068c1118d2699cb168492e4ce199ae04ec35f8ce919de34a46728d0701d2358c6898ce30356061405381c523363382677c239034533a60d18071023a056411c8ce580d61bbc66b8287034601846ab8d2903a603a46b185b1037a377c24584a9094a35ac6af8ce508461c7cafe4ce585560204136877d0f9a094c0d381ad0c76377c6b384a11ac1338635e86bf15d233c266bc1a3007e0b7c6748cef01da01d438f874519ea33dc35d835319ae0c4c66f9627029e33940998ce099ef08e46764cf599de03b467481a3007e01d4390872b04da46d4939846719ee08e467a4cf799d209b442a81a30de207ac14e813b0dde33dca758ce904da33bc07691b508ce068c01f80750e421cac93986bd0d7e0fbc6844cf7830a4cb468b4cf58d7a1afc678c3ef1ab9)) (q (ReplayFast.packedGroup 6 0x217c669c64b2c11331609e87e31ce1217e03c83691cc11f4e251864b04d605e4232444f82ae361a03cc0791cfa009472f807f027a39c405a91f31cea123c82f8d4680f301e4733813d1ce21f4c15991f3027a39c403c8e67089e1f4e3f18e6a889f009472f80791cce1f4c18a8e6d027a39c424e81af016a01fc031873f0f921cf440b87370ea2113c2fe80fd006621bc1d3839906aa19a4335816f0cfa18e42ac8da11b0e0bb40648e7508ca475473947d3827a1f4c738444f827a39c424e80251cbe06bc03f80b501fa0c4c8f9918480f300c403c8cfb05aa39aa03cc85f006201e4227485f827a48da3e9c49d089f009472f807f035e0c9e07e80b5230909561148d86827b00cc20780251cbe02d407e848b094a127c73c8e731cea06cc041911d0f2600cc27f841080f30c4c10c4025804a01e473e82b51cd60afc7338229044e33a46c34115845639ea03cc02500f20acc735407980f2399c08a8d87006208fc73683270431045601280c72c0d01e601280c7003a08a43f18d8700f239c2012c255006600942078e70804b00ac012886f04aa037406f813d1cce01940888e6100fe02d407e8033022a39f42fe87e3093a39ac6938d871cc639d411681a91cda1cec39e871524861d2c40b8e7306aa05bc2ac866b0c72119208ac0330222044c08a82550056009443780dd19be04f47338cc501be0194730807f016a1be435c86fd1cf206c439d8815089e39cc32391c0889f06c47e44255827a399c03281111cc201fc08980b50192122c8f9844f04aa39c466987e31cd633b46c3822d1cda490c1d3912105c9095609e8e6723e6113c73481d50916032403281111cc201fc05a80fd094a127c2538e791ce639f40d8855b0c761cfc12a87d306aa217c6808d87045a08a473692431cd5334e73e84a9094639e473981b10ab6367c39d4775894239ca227c1111cc233dc24580c9027a399c03281111cc201fc05a8cdf0e761cf48c4873f0e96205c8c387d31a6239f4227849f094239c473c8e750bfa1dd41d78e6f0fc639ac66986390cca19f493e82ed1bbe361a669c0fd006600c4135835506c205bc2ac846308f21bd23bac48b080e212420f8cd31b0d113e0888e6100fe02d4245813d1cce019439d874b0e7e1f4c6988e7d2312461c07e80311ce6113c13583551e7a39e42528e710bfa0ecc3ba8406889f39cc73e848b00fe02d4032873f0fa646248c3873d102e18e44b2844f0ab639e42528e711cea17f41d98665080e12b4225444f891600cc00e844f089a0ec423383f31cdd34c624580fd0062129c25484a31ce239e4739855b1e7a0ecc698523190de08ac1188e6b1a4e361a8e0c46508be15fc2b94cc599be48c473c849b092e39c4739938523823312918d231246f33fc73852318a4a4e12913c5250819488e32386f70d7147ce88e8e749b3f20542c9413d827a367a698c44f06aa34c26cfc031043902d615080b5017b00c410b40b5854200cc00e8025005621bc73382a5055239ac73491f31a4e361c05a830106d20d8405e8d9f0c93088c73240bd9cce0ab473e8d471cce0aa473482ad1cfa192c7398639016a0da47308355017a02e407e80330ab63cf43ab87d31032113c2c883b309fe4e1473840b59cce0a94735886f00560a848f98d271b0e009473180dd1cea0aa473482ad1cfa02f405a80330062337c13591350c920b741cc82ff24fe1bf48f68e79022a4e1472f93fd1ce147ce73382ad1cfa128c73984a91cf20aa473480bd01720a8407e80310cee09ac1aa83691cc2156c79e87571032164a8f6c6f90c921ae28f3c6ad0c9d47062518647266545be191870e9a87448c01a84109a0706b46a14cf5894e21bc15a8d2700363a8a109ce6300d221bc3848e6b01f2084a384c50500ca020c0d68491223a21bc15287090e7e489c3c98185103257b4730473989fe15642c8413999ea108c88e849d00ce0aac040873b0e7e44643e487390bfa399c6f083131a06397c2858e0b02711ce604082ab093a019c88e87389bbf0e6c88e8e63035a45bc6ef51b58c7619aa8cdc2ab2aa1445e68d8e6705620bb417483751d25443e8c18157018e39b499c9041844e399a591cb230809400e832893980423a8c7358d131cc603bc1de8e7301060ed47378e75090604fc24692f11cee10ac25889390fb61f340d592231cbd3c7e43782a1054e349c7354225844a08ac73290fd1cd521be437904093ef45fc739486fa21e06dc4378d87222e39d406289f71cda055c73b927b085639ba4fbcf1f1cce21bc6c389f7054a466a4fbce6100fe4c0473a849110de361c88e8f1f1cce069c4fb9003230921be88b8e7510de39c406c842f21e239ba8cdce6b21fa0884732517d8e0a219a88ec0f11cc5445e4378e711cea0364207917f076a0efc7398483263e06dc0df8e610af239e42ad8bf290df21bc887c1bb1cbd43d620b923290df21bc2859041837e39e2437ce751cc6123c078884f1b0e21bc73b80c5230639946b381571cd921be7318e75034e03c4437874d0e921f943b491f71981400e18a85051cda3f360ab8e769f93156c2c94f55a67e09aa437c1a7037606dc0df8e5f260221bc73c4f1f9e3e031406b91f29e3f035c6c3933904363b8e7328239064239b24c4c50313124ec2768c58309f53aae9a38e649d2b0c4c10e4e89a1f6361a715c1bb0289) (q (ReplayFast.packedGroup 6 0x337c11e945124a239b411c822d026d08f613681df044a122c06d8e7b022a361c66f823d046e0bb473e8e750cfa1bd4142828f1cd239940e9813905af094c73c863b0ee908f666f911e844b39d4112820b1cce04546c3823d055e0b941418648847b44740ef8e7b044a08dc73e820b1cce17f4738917f1ce604546c38e69047a39bc1da9123082108f631d8499008210bc09f83b10fa21dc42e6921a846f1a34a9242258416399c0ef8e7b046e1a3416d8e7d1cea0ab42fe8e7110de34f408a8d8700c208948bf84a51ce639e40418dde846f08dc15982e8846f082c73382d71cea04546c38061046e39c424791171cf2088c73282831cd202041548dde846f077c73d863510de08942529483094e39f2112c06f01ba00bc207420b822a04f46c341e1a2d2085a0efc1151b0e08c411e81379d56399a08ac1371cf6008c1058e67022a031c0649230822b077c73881371cf6082c73385f503c239f40118e6300d221bc11281151cd60ad41ff8e7501ba39cc247842109520ecc73c840721ee219a08ace67026e0452112c1df1ce204dc73d820b1cce17d433e82251a9239aa112c1df1ce2078473e81371cf6008c731806910de0ad41ff82ed1cea0374739839b223a123c21084a9076639e420381ad239e1f12105c1e11cfa0afca9f9339003e399487d81371cf603e46a841e1826e39ec10585f11ce217cc7338225018e078410b4225826e39ec10585f11ce217cc73390fb25ea3382109c2a72311082e73a81371cf6215c735820b1cee055c87e8d5684170b440ef8e71026e39ec210867f223a1274033802319821f7c3f29187080e10241d985030a0e39cc73c8e5f0786128478f873e83bf077c09b8e7b044a4bd473341df826e39ec01180690022077c735822b046e399c732804f03ae00dc1da83c12bb5077e09b8e7b004621bc07c91dd044a399a09bce75223a398c1968e5f0356018c0ef8e6b1a26082c73e81371ce24ebc8bf8035127239cca9f8e792662399c3b282131a1904de73a8e630f8e39cc1968e5f002221bc09b850b1cf20c5403f8e611df215b468b87a4862b077c7358d13065a397c0318e63035639d488e848f0f9a1d9418f8d0c826f398c1968e5f1cea44740ef8e6b1a260c7c73b848f03560cc47078137082e0c4c737927b02ae031c10d8e6d062a399a198c1df1cd6344c1968e5f1cea398c0d5911d063e39dc00781350e921da4685431f891e06ac20f85070662004c707420b83be39ac6898e75223a398c1968e5f0356018c2498685063e39c41058e771982141c6974331883e0cc218fc31f010627da18fc7d31cea4474249832d1cbe018c0ef8e6b1a26398c0d5873f103219641ce831f1cce1a148ec84670a8e39cc334c40d0e7214ca2a3c1df1cd639d41968e5f1cc61c247e6431f99be34a497a831f1a860f04209948d04310e7673a849303be39ac689911d1cc60cb472f81ab00c639b41ce86690eca1f34040800f044e39a48e98e670626435a0efc5470fc639f43c390fd03be39b23f1ce751cc621bc67a83ff1ce21f1c73947878a8e49f4737832d1cbe055c73b87870a0e141473887d3a00639e23c3ce751cee10ac7318493223a0cb472f81ab0b66400c73887c7075e2c8c73984a11e3d19a667d8d08889f14742d943ff89460ad4693432d9cea0cb47358d610f0d0f0e731886f035a06a473c8d251cc10cb61968e71029a400c2d9432d829a052c73690411cc61f1c1968e72866306ac2838b22865b0ce404580690022337c1198e6503ae460c0278037018e0f0c1ff832d02b90c9e37985b48417055c736820b1cd608cc8878e6484a3123c20b9202841743f40efcd671cc904f609e8de0832b3e3c73c413da68e3b8a05ec5c10bd502d615f936480f312647094025835a4cc2008ccdf006604f473880791cc2045c08c80110916127424d84951cfa39e4739856d24461192008ce63032a004473e87d323e6077c0128e5f016a03f4a024011802239e40ca91f303be04f473880251cbe02d407e802b10de02f47358e751cc606ac4278d871a4e128473980830f2502f609e8e71017a1f8c7334195827a39c41608e7d056639ac0ca8e7483bf47cc0128e5f1c3202f4733813d1ce2077c15982c11cd61f8c73e41df83be1f4c1938e7c83bf009472f80bd1cce077c18a8e6d062604f473885071cee004473c80791cc2018c05a886f0e7e1cdc3d9877f1a36082c1988e6b0dfa0e9c73e92ef073239a41aa82510cd209b469043318452113a0efc0251cbe02d407e81df066239f43e991848663009472f80b501fa4614193c13d1ce202f41938e6683bf02f4733813d1ce2077c0408e69057639f4193c5fd05a1077e01283271cbd02f615e80bc802300c40088e67057a3a540088e67057a009472f81b3027a39c428580791cc2046408b80b501fa00c466f91f3233202040418e691ce60da40ef821d0c9a0cc435c401190be04f47388cc51cfa17f40128e5f0366142c05a80fd23e600448cc485f9cc6217c735813d1ce201e473080251cbe02d407e801d06260c5473683a725de39a40408ce901be03a47444ce98366142c3c94cc590be39ac0128e5f036604f4738850b016a03f415a91f30f261f4e03c8e61006600c404080831cd21f4c739485f804a397c0d9813d1ce2142c05a80fd19f6331473e8793006202040418e691ce6) (ReplayFast.packedGroup 6 0xaf410d4d178b72182429d8d168da31b44ae54d4782520d722d3c5a724b9345e68b912c9a871e341404d3d82c615da698cb37028934be2a992c29a5312fc8aa855f023a52e2692c40d090121b629f886c9a4315342964d1b8d7e4b8a68bd3690fd9344e2dc860b0bfd343604f845085af0b5c85f44eb824213aa685c5d726ea33d2684c3491e090d1e6848aff068e2d32684c33b067e2fb2683c5a7249134062c484f699ff016cb354cfba54236fa67bc611295d33d617a830e99df07d43068ced9f7a0c420f0c337057a0782674c447272218f2670c6cf25ad337e3bb82488f7b011c1ed87bd012533160fb881f22be593c2eb4ae98792047482749f7a38a07fa33fd43106a519be33f866e9377533460483d31881255e1eb88de909f123c427493983560712480c5b90d921a8a46fc2f52a0108962e08237017a3cdc0ec805505160892437c609278d217e0bd8181037215c242ec08d04e23ab23fdc031006a51cc46183f4816f15043fd87ff0f7e1da420280bb016e071242bc49b0a061014b2285408fc757648b9920e8fa7125c98647d18342014c0cf47c7849e515a3e2c25d060654849f247c39eb6592ca5647918c7e4dac1ac478786ea58423c2c10b02f91dd602980aa8e7349a4208471590ba1b82387c08d049a0a6a384c655053a128c9d6467f9c0208bc6e846238c4657fa337ce011ba208b41108dfe89e31a9488f4269806a098c13482bb09e10cbe0fa832f062119963c885d68c9309741b8829c8a8f0f142314409903e457c9a985d687ff0b7c34a43c38ce219ba1d1c3d70ba90e76126835886630de40cf432fa6ea1762196c1f511610c8614c829f0de60dc46dc8484862b122424283b708c90b5e45f842f1c910abe09093bb09d50aa613b91f5061109563a1812484a714ec0bb423d84ba195211bc4590ca9089605480c72262099210ac3730d7e49ba109d13705c9082e07b8055015a463c2c691372359077e08595c4832b03bc109413981e2495208ac0572ac502d61a986e502b5004600880b50192031c06081151b0e04e473382a5055a0aa49188223045a39ac73e8e691cf6399473683a70d1a0a0c1734011802233fc7388d3d1cea39f42468e73077a4eba09bc0c72671004608a8d870022399c09b83211cda08fc11c8eab1cd504de05a80c7043500460088e5f016a037c06480c7018204546c38061045248c4111822d1cd639ec7328e6d074e39d473181ab026e1f348c4871f230e2ba40ca8e6f001200148c28793041e13fc424929d1ce104de0088e5f1cc606ac040807f19de04da0cac0b501be032408a8d8715d201d473784390846179402e8e771ce2472c2a4929c827b031c10e4139822a02d410580fa826f02d473a80111cbe037c08a8d870102003c734918113764464737872515d1004609c8141027a04546c38137027200447388525089d00460ef87bf016a04f47318e75027213fc06f81151b0e0044211848f1e4e56f42048e7d1ce617d473d960f1cd20aa46ee81ad0e1e06520efc13d022a361c09b87fb0e3e02d409e8e631cea04e427f80df022a361c1188223045a39ec7328e6d029e39dc21c964915d2150401c8e6f09ba26ec2f28e6923960aa4738848f22de377209ec1151b0e341c05a4139802221bc0a281151b0e0cbc19182d71ccd02d605a81391cce045412a4139822a361c05a82351cca08fc10a8e6c816b04546c38e6b016a04de09e8e66816b39d473580b500de21bc09c81370926123473e8e73056a022c06e4137822a361c1168e6d1cd6077c73d81371cfa0e9c11b41379cd604e405a806f10de04dc739808b0566037209bce6b044a04dc73482a91cea447408a8d8700c208f4040873f0f6646d211ec139026e39a40ea81151b0e08b47368e6b016a01bc11281df1cf621bc05d82b3074e037411b82ed05ca022c73e867d04da39cc31d8252827304dc73481d5055204546c3822d1cda39d488e8e6b016a089403080db0916129424f84a71cf239cc73e813922de06cc72f41398c76020439f873d0f661e14332919b0cfa09b41744137822a361c1168e6d0446399473583a7047902d609b8e71044a077c73d81151b0e21bc73a911d0846123c09c8e7323aa461c3ef80b51cd202248ee8e67062a0abc33e84b3263e26ec32442d7845a39b205ac2d706620b5c1268e71044a04546c38e75027239cc8ea87c10f9e04dc437806d07460ac446f80b523ba195c1be8e7d010e0aac31d87c31cc21c540b4890085af093409c8e731ce204546c38e75084604dc43782d71cce0e8c05a91dd0cae255c73e42d7844a04546c391d50f821dfc0ef8e7b03aa08dc73e919b0566472209cc13905ae0acc17642af855e0bb216bc13710de022c8ee8330827304dc437808b23ba399c73881151b0e088c732813905be49b489f4139822a361c0ef8e7b0d1a39f473a82231cca337c11e8e69027239e416b86f5051e07fc8b595b30bca1224a4042d7822a361c1118e65047a39a409c8e79091e44741128565251639ba11ec2af277904de738822503be39ec06d81370de608f4196823705da39f473a867d05ae3a4c73342d784da122c08a8d87044639941418e690272075416b432d865a0cc618a8e66865b08f43798e92847b04546c39451062a399c9a38e65047208f218ac1151b0e08b411ec3a71cd904de73881151b0e)))) (q (q (ReplayFast.packedGroup 6 0x1c0c48551cf868a242a8e5c70512b147261138df29fcf3f7c7dd85fd1fcd24ce1eb8d169217538c1a489330d9e242c43c89328bab16e430385d4a38b1ae41b595f4a38347046598621185d470630b860d185123fe47f8e572b56430a6d1c5e50c6d23fe6d188ff1c993f467e886e51fb13c061f385891e0146fe2c584fc9ddb145c0ae46e98a9a16ca137c26f0dd13a7674e818b03123bb274ec011030e3a72740d2671a9d09be137818d030e3a028dacb1d06762ee28d6c57b0b06136a8d5cebd031a3e928d4c6f1075523460478010826f013c09b90fa8837106c46850c7a15e431c20b90cc9c2f13ac0908e789c1f383c5d187011749383e38187051869025604a84b4964714dc2d940139c1e004c59145698ad21284aa749319262385a8cccbe10e0a32da8c2c2cb05a62b728b9c48d08d612c404ad1b101293ac6040807d01063ac227dd0db09f513662608bb889af136426b43318b0e0cc226bc4d7006d45be1a28a20a2d30d145da515b891e124c24690bca2b32f7c30f8bec8a2b124c28a515785a6286a8a6c5bd0cb6231244bcdbf1a6617aa369c34f0da6225a898c47f2535447611e84a3256d445e2e4825b0ca1444e1b8825d0535403e25195ae9e6f1234078802523b531460db8367124d30f65fb8c3d07aa3142797d1bf0dc13abe304945e9d371afc9044e899e6e441a73dc1ad03663cba09ec13d21f5049e093819a9cef0204151918891eb020403e8eae917303a40708e9a8fab46ac125420d8b0a1a5424280f70419199616581f30cc90836242820d09010c9e09084bd07ae22e2146c37914620de41468a59064e29147828a4f06e228341ba8a2123c2351c3f8428da01e0de447a8a371e0a293c1938a45097a0dc450682f50de628c429c828d14ba0a4c364848907923b5c2db87d48f971a34ad9428d86f223d451b900f0f9628c452e86171e0a293c20186c9064e291425e8371141a0bd434986591cee47ac2db85bd051a298273bd00f06f223d451b86931e0a293c3648327148a12f41b88a0d05ea4424190829908b20934530920106b11f2e37986f123fe0a3c24485e50d2910fe29c912f0f9610fa47ac3791e0a293c52e86c9064e291425e8371141a0bd473b8a310a720f4447a85b71dad39de1bc8371141a3c145278327148a39ec52c8a5d0d92119c25e82f51d1228c473b83d129322982744c539146139ee1bc8f05149e29741938a45097a0dc450682f506ea28844808d478f3e38c247ac379064e29147828a4f07a214e425e8371141a0bd452e86c91dae18d43eac5bd27822982193c6f30faa55343ea86f3064e154c27b432789de0c9a3eac37906ea28843ea8e7a914f07d430d88de8fab0de41ba88a7146e0dc450682f51e0a293c37988f514aa445c26087d5050a49045308a5d0d9216f42a98d468fab0de445387d514c24f042e085c707e618cc028805d00ae3a223eac379114e28dc1ba8f0506e2283447a8a550de6445c5188a21068a0f2417a8a4f088e444c3ca87d51c620c2423a8a5903d602341f28299082229749a58403205e087c83151138982478c52e48f591ea444c3ca48f594420d148d3811d11e9445eaf792c49d33182c2dc8e98a2271e9c26591a502c6574a6a3c6f3105a201ca068f58914f0dd41bc8a21068a0de44538d4714b1403e1bc8375144239ee3828a629a8f0de41b88a0d05ea07d46a38a63201e29726a3c37903ea0dc450682f51a8e29849a7837906ea28841b88a0d1c621e6c41181f50526440c52e83c90b7218342ec4d478de622c4a628605079239ec34a48a786f2229c455859b1a8e07ec86d85532c29351e1bc83e7114e22ac37989bd0d66351a887d6150d6626f2718c3451c6143de17f91a89a8f13ec2f5812d1a8d43d631a8dcea12f059c4da505f9eca455282bd5e126ba0d0229ac18102fe4b7408c803301b2103c29a43158de60c52827c1b902fd41068e39003a2ae5782146c28d052a17ac96986549fc755fc8d34fcd8daa0ed42d4840e9f93006cafd4fbd9fc6415c10f901c9f43128c22e4f5b8a6e4d627a0c59f26253cf60198021025d3cde83293f89e67059c25f8f27a29a578278fc9e502422b8a782c54d0de64d62771d12b1a65132626492e09d5b4eec8aa4eab81c602522e9cf431e66174c7a04e958d6a07822e5c9270b9605ea749c2f506593a2614c934b019539f65bd8121141539ee14984889cf33d941874e778b8217a47ba90448b5316a49884e75822638aa42fc85f0aed39ce094812d006d36860d48da09ce306a4aca431f81e20c7a660c0f1198123fe21088fe86830d049c94e6f8102584a736c49323e139ae1bb922c9cd3125499a4d6f88d235ba733c58329690af635382bc89e316142784e65891e43d24cdc99b1261398e0758fa09cc30384af2419d85be067272fc5032761099e0c382669c331b54b194183836a060a709c5832a99262e034898a965f122c5974e018482548a6efc33f28d936966d295589bbb10342424dd183fe080c0ec959e9b7301648ad4da181c648926cfc47b25a645646a74d87835e57e2105c2910415359e2c285b49ac306dc9834d57874a1bd26a8c56d22250aee15d864b255922fe2c9880f0ec90b5e16b88bf084e107c20c8e3a85af0b5c6a884330856391a6a8d097087238e216bc2d7213135269f19080857b1ab435a87388437) (q (ReplayFast.packedGroup 6 0x360c25d83ef23f60f5c728ce0f1ca230d461686c30b7245c41c382f91621394666c8f850baa1c044128c210fde059c2749243146204740cf4d8387de2d945af8b6316da2d9c1eb8d1724a22d84859954f0bf719dc89140b18bf602c45fd863127c21c141a88b94816317ec0588b5f1812300c602863127c20ce43828b97069a26ee58282f90a2102c62fd89bb07ae2b840588c1f185a12fc72840b18bf626ec1eb80b11836175441287ef11d614dc896854b181902c64dd861b016217ec4dd8ae107ae0fbc31893f71f0a14dc0b380c30fda208c2ea858714592b861eb8b6316d62d9c85285d49377256c2fd465786a24f822fdd20301625904316960107de2b8429991fb07ae3e1490089bb0bf6195a570c62d2c020fbc8fd83d71f0a193460f89bb96d6059c2c38a2e8c9b47fc1eb8f85216649442fdc167064f1c042c38a30816317ec32686bb0d9e519422e83c50d720bc40588b5d17f62fbc5fa8bf70c0e16e41938a930e0a2e5437a8377144607dc0908d0a864f2fec9df922c8163519422e8021006a1aec4dd8c0116be30246018c050b720c9c05842058e0a3022058ca9518061bd43828b9706ee28940588205011e059c74349bb888626ec60c8c1f1836232c2dc85d5104a1f6423a808d064e2a640478a290e0a57dc5cd43278d764efca7686f51e0a0c9a4ddc443097e26ec57083d71b06412e6168e51a44a14dc06189598fda208c4ac4d8387ae12fc475853728ba030c0b387ed0fce208c8a485d50aba348ea748a2c95c3519422e802100661aec6138ae10e0a2e7454d86f506ee28ac6ce812f01622342570cc27277e360a4ddc4bf16ca2dac5b383d70c0e16e42ea9171104a1b2c3f78ae1018614dc9ab464da40617ec29992012c821934316960107de12fc6918b6b186a30b461389bb0d8616e47c2904b06ae45c2691c62d2c020fbc8fd83d71f0a195c0b38d2299b31c04617465787ae2db45b392511a2e17545b088250daa532c295464d8c961934b20862d2c020fbc25f8657186a30b461389bb1a2e16e43618d73182a45c417893cc8caf18b4b0083ef23f60f5c6b98f85213a42d432b8e51205a17f45b3816724861bd232bc3d71ae648dc0b391d70de917ee66c85fb0d9e195c90dcbfb0e0a4b5c5ca46578cae1b3c90d9231983e1c14911d2d71735486e4ad921b16be30246028a950b7223ac2a58bff09821b2417a81f71d99486e25f83d724362dac5508c2d2446489661685b927ee4d5c3028b1107460be49e152238a6e4e94061521b8d9e4b5c49fc93f0e0a2e7c9ee90a5904a1fbc061853711d5256e3678c270e0a4b5c5ce466b86a2256a32bc6bb277e195437a85b71e0a0de49188327864e30646008c1f181a232c25e8656864f486c91284bf07ae195c5b58c2d145e305417a86c9064d195e911924b0c0e0bd492345fb99b2480c1f792012c0218b48fd96410c7212fc1eb904b21663e14852844524a20d5c37e8657216a16dc2e382ab22e2419484e85fb0cd6579a928c3d716da2d9c68b859f16c1492e3828b9ea48f16e48b887050d922e62691d2431a4519aea2d866aa4871c043828a3106ee2e9291bc70116d9475e14683790e0228ba691cd730de933661268cd91a461aec36795e9277e1bd478291d724632fec916c7051729475e8eb8c1f0e0a2e6a8ebd21b23ae48966048705172d475e25f91d70e0a2dac6168c150d9216e417a8326a3af2d3c5cf91d71731486e6138d838e0a2e72691ccd92436480415c82630b920794b00862d0c9e1bf48f68d231af6156c6c1521ba406486c1ba920107de5904316960123f60f5c7c2816716d6488e3828b4ea4370fbc37a96010c5a48266bd8d7308d235fa901cbfd0e022fea900cc1f23ff1c0461050b3a16642942ad8f84a3f730a43808c2699b30ae41f78cd904c6079c0f286fd23da1aec8ff4cd984b647ec35d93bf0dea33645078705145d47ee1f791fb0d4e193c37e91ffac0218b46bd8d231b0635cc2ad8c19119630028fdc25b223e1bd466c828d23e71c0c50751f1816223a402a80bca3d715fc22c82372be215d28f1cc0b29f230a28e9c57b1249191e2bd859d0d661ab42b886471a01473e22193faa39715f42a889249f7f00648fd4f418afa154c4924f31ac72302a680c59d0dfd25462bf86f4929b0f5c5cb49478b8e572249fc6110c36308a492c59d0b5d23ae31893f687c30f8468048d786d205fa294c5290829073620e9028838f0ddc1d5406b839a02cc0e34069880640c202fc41d1f59006602f833900d601a400c8387067a23aa443c08f050101a61a4805f80be3d044a3801900d20e1c46b8925023a578c49f8887097a0ddc2c39037129a25744a8492580be3cc44928019070e235c1798f41128e0c2c3ce87ef136e259c49f4f418a9a3d02798cf3100d701ac034855702bd3cc61a8801892bb18349e249598c1a4f7248bc4430909242e2bd86f4869f15f4958406f891e1012036c55908b9009e48b830a8033242c8e7801906720d3cacc4019a39e0ce402f91d312ba473c19c805f11ae31cc8e7833900be242c00c80270c0a478c4a3806d03d6080ca13862b0f3625644a8877b05a6434a036d1cf0dca0ce402f890b239601bc036806b0c5625344a881f5041e3efcad38f30a3c7473c3728f40a3bb0de4053829ea3ab06b40e251cf921621f48e79598a3a7) (ReplayFast.packedGroup 6 0x1e443d8824f2bc22a4c19a816714450f6649d86cf0d7619b4a1481bf06630c9c0f382b9803233949b841e78572079c74395e883a3005c05883311802300c0e88c07180a2d7c5cb83d909822ffc34c84bb088e18342cf85bb285219649f88837104250dc9b343d9888e0f642c7855d100e1e6471843d98b7650a432c8ce902ce464c512435985f21b2c416925f106e52120e8cb5f180219b46028cd90b7219b4a14858f05ea19b40e886c915c10cc600b80b106620d641ce83d918360d641ce83d9173630741eb860d259e351c41343d987ae111461584bf079e2cdc58743cf8b720be43658ed7288245c21cecb63088a2da21acc3d70cda20fca148605037e0c9c12682b907320d641ce881d0f4e48721cec3d703ea17721accb6316ce4f7441287ef018614dc375433180322d9460c84bf129e1b3c6118331184a111c2de8359285206fc2c7855d101220e46728643049e4dc454d43598cb22314674858f02ce464c5154331984630643369429064e093419886c90cd50cc633694290b1e2d9425f82f503a20d642db87af0c9e202ca6b4327a482251cad840178162005c5f98b5d17de0c9c1988b94869b16ec41687ab079e0d32198c2f5097e2fd45fe8bf70b721824361833117f220b4389834d0f56216432c838716060e7437f858f24be0f3e31d8358873b1b545f8853b067e1b821a6c82d0e2620dc40e94b319fa093412781eb033a2a4a198cbfd17ee1b0c5fa85b9097e19b41c38b0305f220b43d583310b1e450c92f8a2308860ddc32786a71a290cc61c38b0305f219b437f86ad073a56c2193c70317f90746416925f0f56110c1ac824d2481005e058864d069a0cc400b8c011842232c60d8d1726c6303200bc33112b20c9c6038c0b180a18243618017070e2c1417c8cd90b76111c416884b106e208c321937b25ce093454a81eb0339005e00c8c070b76111c49e89431282196433983f927e211841e783d9106e206c41092e70bfe18040e8893f0982131c00b95a50f920b8c202849b043e1bf48364327897e23ac6198c2f0b760c9c3028d230cb217bc1c392d916262a8c17c910d26f5348e2dd844727e220dc1c38b1305f21b2c41643278b7612fc1eb92cf064e207436086d70e260be458948eb8c3e12fc1eb8d2307f2527419386590a761b5c36a88eb1821348e1eb8c2b0b721b0c8b882f912b70e1c58749598cda25644ad8cd989822b868918bfe92b70e1c58282f91816301430485b9164219b4425882325ce18cc96c81f3152925661c383d7097e25646178b130b720be436591c122e125661c3866d0c3e12fc1eb88eb161a0be436391710b6e193c89184431822094c29d87e728ba45240b38d2321a923ae1eb85b90d86345c8b882f922462c1a198cc1918061c746128c23088e12fc61485bd0d86256432c838711d62c2c17c884b105a1c4c41c88070fce190c86f84e5049e058c0b3811d15360cc45154959888e18f441b8387105a0be4585471d8cda064a1a6c34d06af30843818b9a869b19346668959137612fc1eb8357174a2e845cf8eaf0c1254441a683f886af256c25f83d715c2111c2dd871d259e0fe42c7881d1046196437f914910661b04a3a864306ae212a570c70318650fe622383f892b325644ddcc0b0e062e5a4accccd07ae02c43368959174a2e7c68b912317312566058864d12b2256e38191c092b312fc1eb866d0e0630bc89185b927ba305c40e86c928f523ae614853b0cd7448c607464d81622d945af8b6316da0f5c3268b6916ce0f5c68b860916c21b54193464d96be19b48918b611a2e2d9a102c703169d02c610286cf0162486a2eac019071623941d540b1840a1b3c918864d016208142ea866b0b7611146048705172e30242238c0511d63cd42a5883717fe1304364893f905a0be41c38b04888b111c1eb84bf088a18149fb853701861fb43f3883922924fc4a49855c8cd702c410286cf18621c1496b8ba08c9b256c10245d596d22d945af8b6316d6186c222c3d7088e1c74a4983f8840b480cb2080b107de0812193c44707ae1c74a3e83f8840b5804316820523f60f5c1938c1f186230d461684471a2e0fe460a834d8cb2448a193d1ff19b212fc1eb85d5069a058c0b383271ca10d367c2844503063d2a102cb6916ca2d8c5b58b67088e0f5c32d83f8816319340588bf317f62fbc5fa8bf7097e4802058c9590c9a02c46048c03180a08145cb863127c20d3419c89ba840b0814058c0b10c9a060c57083d70cd6307c60d85d5104a1fbc475853709c605dc25d92fd181919ae326866b097e2b841eb89590c9a412c57083d7127e1932570c95b0c9925663268ae116b919369019641016218b4b00818302c60fbc8fd83d71e9619341eb8c1f185a11149ee464d83060f5c7a58cd907ae058c2ea91ff088b20943f7881d229212fc95280c30abe13a422285050366507cae040b18162193425d895917f62fd45fb92018c621c145ca834d12ba2c0a4acc0b10c9a12ec4ac8c03180a08145cb8631069a257458249598162193457084bb12b60f5c9008c2d244a14dc4ac84e2a4030f5c570863127c20ce445351d7806252a2570cb6515c22d7a852d23716d51936901864d2c81360e0b3808f031d193605896010c5a1acc1f78d8323f60f5c743864d0c9e307c37e90b29d0f1abcaa785692491360e05896010c5a))) (q (ReplayFast.packedGroup 6 0x30a63818a1e95372a6c8d342ff85fe5682612c7010e062f7a611c4bd024239e42724c1d85fa1ae260dd1dd115e3bc402e8e1498330cfc5864c05897e53448d344c98a8a1322600c24d03392ffe1bc80a70b1a0682332c66514492c2e1278b0a97f3015410141e78cda079a5fac68d28512fce367866d285206fc5cdc66d26be0ae25b4c4431a792d9642c86e096c70bcc4374b5d8d7e555a587c61518452c2e22384c102ce4c0c2b144458b421112584c605107d079e0f38326802f259c00b4ae1a34e130454dc167299d20ce40e8833296524962c1892494ef29dc54aca9508d611a475a4a95a0f211bc75c4a93a80e11a42378d9a94ef3aec844846d20f528ae151900493ff0e1c2cb893a93771e94afb495b8712234a4acc1f711bd252e17e8336833f58d4a5040b1836e067a00bc017070602c248bce1912751a8e3808c148ccb28c429d8a268163256435d80b1172e300c00b95050d4616142e8944f25922ffc2c7859d180a2a5460085b91bc6183440e86652292023448b90d48d4702c400b86a3180628944a5895b180d02be07b80ae92b7005c0588c03180a1834b0d838f1609252e5f78b97107e17bc4a58605152a30142dc808f0cc9256605889ba929f0d84193494b8cda0974193942889f718344404019803213ea26bc01909ad251e00c8db8928700647394941803235823fdc0190ff50f0e00c83c2822b006408a493f8032571a49ec01919a90d7600c835c91cb0064472493b80325692289c0190a2523ce00c92c691d70064ab1437f80320dfa17ec01905f9234e00c952891970064a6f430180320c02461c019118521d600c93069043006443a47c9803248d23c8c019227d037600c80dc806f006401b43a38032436a1acc66d04ba1e42058c3590162167c41040b186b2155c6b383590aae4fdc302887d06722cdc05887c9104216741d184bd097e30321d1c3a3160625745fb43a387ae048427487ed0fe2208c3cf83a30d3e0c2a410c5570b6502c63e4835929e64d8c51384bd166e02c44f447c986b253cc5158b3710fa4d8c5858339181e308c17988a30d9a12e61078795062f1e8418b439f906a20aa1acc6a3002e0e7c5ce8ba506b2283c25c81210ba22e644db87f10f3e46f41c78aee86b324345d2835909732e541eb93631732345c5cf439f802e12e41cf87031e624d8c60b84bd071e30bca1f8b128f230c9c37f439f89721a8c00b83730b0e45141ac83ef0e06478c905801906e64514a8286a51a5635c41c9839119ca0e7c1d08d5d1ab205548f74359803218241b990e106b21a94353950b07260e4467295b101ba0da489d46df871e2c4a351c3311c1d1a667df92b68aeb1674ae995190ae919ae3f789b68c9b02bc07b86928b4f00641bb85810cda4d7c37a86a50b4e5694318c2e30d2518063008b948c1316748c9460184a62e622f7c66d1a02191c35786d72b624bbcae944c78b721b24766434da4e215d200bc8e3002d081687288d2802f08146708016816325745164017869a081436786bb002e02c42c286f519ca0deca278445803224142d188750d2619b468692c6873b059c82b434d840a005c2c69150840b0e741028b5f1806302c54a81f706920bd44378c04840b005c1e78017016208141ce84c7088a0d3460c8c21153228a40fb812119ea1e743f789b7181a17462cf944e869b081400b80b1088a0e7426385d118522a8c79881f70699174625f8205002e02c41ce84c7088a17bc1c385d129a60cfc2dc8ead024228b22e8ca670ba227a22f7cd9d06923ab2222c017016208144828444898f2d945b18b6d14ee131c4ff85d183ee04848aa87ed0fe2208c3cf830f06221a7c36f44c791e6111600c83770b1a1bd43528ce52326168c89f93d887b30b7c9a7439d816208141abc63307fd08164dd82050162005c1ec871d199a0e742228356873b1614905839c888b161490584c70e062e842228a7e898f2a8c619844583ee093ca6183c922061a2404684431c36479495343d9802e1614058820506b20f3c1cec39d06ad0f3e2c2920a873b12fc1ce8167024245543f3914922da157a1ced1f314610d6687680a7115e04cc927934f253108161028b6c869b417c67a40b181620cc636786312a05074659b8aee81635904b008e0f002e47ec85281d1184202c455184bf070e2c4c0fb833114623cc40b3900319e90cc600c83890716464c2c785a11e4e058c8b340b186ea0e1c58990e112c230840588a310dde45b479941d1802e383c8fd90a50e02307c0e883871621074625f86c7067e16140e894d30dc23cbc42d85d12565074629b853b26b23052058c0a700323f7406280d92b49005e058801703a20cc41ce8bf917e62d745f78bf5069a0e1c581434d897e2fdc17a860d06b21b2c1a6439d802e02c40e88331073a30045af8c07070e2c141e784c11d3e2ffa1e7c44706b230121cec01701620744198946707de0f641c38019073a111460e85bb0d9e252c1eb86bb1612306c1e7860d041e4f7425d84bd103a570c6068829204e3864ad294ad018e18ec7aa9006888b0f5c222895b097e0f3c61543d998322d9461284bf088e0e1c6118b0b06b316f41ac43318d9e1aec336935f28520e2c19841d1802e02c40e88bf317de2fd425f83d917f216ec59b8b5d16062fdc17c86bb098e1b2c1ac863b2425131e17c86cb0d46) (q (ReplayFast.packedGroup 6 0x14ec5e3417b872e1b5c2bd838f0b3a34041a684a308be15d4019817a8257207c41a92cf29164fc2050c12b01412b7e36186c517911806234846f1d9106960d286012b452b0e2db92be8c034d8c3004a9f83d609fa4dbcb1b0a7a2c12300c9670c0206941ff86db158651ac3818af3153e514c4f386e10242216c3f489b695871b6ca3586bd0e062bcc54f945315ea541437084bd15f62b7c555c92910b126de57989b715e918060d283ff12ce1c0c57c8af326c6180457a4a9f95e614ec57a4129890e3bfc4de8129025a0d72546d1a315c924a62de947a840b2aac55c8ac328fe2a7a0d2c703034a24a40d28205151a0bcc8b08ba0840b1c0c1024929a6c62f2a102c1a5040a24a450e8be3041e259c5df88a30f2a1e846ef4eef8d3a13a2102c70329ea08125eec58726b108161bc81a510be29945ee8bbf18c608145d888af814e440c9758d67115e0edc67f4205834a1b1c1ff8929040934760448d1c834b4d8c0d2456f8ade209a296d3a10a5933665e08ba3176621b45eb494d87a62532630c5bd097e50ea4cbc9971042587c06e41a58e0606925b9c6f324ad2d7e5af853d16e5300e632853d18112e7e51c8a3f0806289250dc78324fa0a7a341cc6118050fa6243859b07d258520d2c6db28d60ffc0d286c712ce5444370885b10c2457c4178a1b0d062eda50dcb9f1146283c8258a1a8c03180400b44d9aa121362222c445289d2e7e5cb902717792a2e1f3834e8d07228c50a41a586920692300c53d28c506960d28a6507fe18041ff86c72a221b8442d915f0b0e40dc1bc82f30d06513c2ce9509109a16f4a2c8a8a8d070bcc1ff86c72a221b8442d915f0d06516454246838fd212f442685bd173e51fc5d746018d8e1af42c38a65206e5444a82837916a62a0c0f88f2e834b06941ff86830d8e1374a8886e110b6207c3f4860125d6457c7e6460189ba44dc96886008d07137436383ff023a544466c41a587fe44ec36381a5221a1a0c697c53d002d1a0e363913b034a1b8442d915f14ca3bba0d2d2eb0142544434191268143161c1bc81a501424bac697855326b646fa893d127177544ee095961b177544de5dd8bc7173a51fc5d65127974e449c5cb510d950a54345e350db87ae0fe286cc70116862f3286ac1f52869429623791d8a0f73c1437a507985962b12836c6350bd9415e1678a84853b0a749db829ea09716f410794ad0c06196420191231429409e2de820f0806180a7e6cfcd28b22a227e6c1f519f92bfe381870115fd3d5e5d3844717713bbe5dd94a315053abe20e8e369d2f03c4a1749ff870627fa222c59d088914562be91c081e703cc28a4e839f9a504a3fdc02d0ff534462488d108277075c09d4d4781e2351a427c0e9109d235e0db88d68b531b542d44e75865639d2384c7090ca11f0e36587c28ee312343b84d9d86ea555242ec2c310b91fee00f87fa827306b409c413b803e04ea4c4c49b131125564aa8eee86530ac41944d47891e57525efc7030e022f7c6628a8e99b30bcc8b186e0913741f48428417211915de2bb845f01b24b6c44d4b6f87aa0f4c5b744d989b22eda615c5872b22042cafb435f85f20d7a177c29105dd30663808cd897ef04844db4a4d8a7629324ccc99922452d9e1798aea967b1b1c3618b3c884b3a5c74184251ead2c36672838b119518a63618628953b016401b485f8b0e40da314c6c50d8e2cb21ffc62910be0ffc2be960d1d5d217e31483ff0d7e217c2c18703223e560242fc6150c5228b454e885f17ee023c75a83ff18562c341798c190d7e1c0c5cf858326c22d9c0f89403049e47e242fc629002e351c1ffc87310be18a4302870307fe56026b0cd61052d366e090937690bf217c31486150e060e0c5cf4c3d87a230f254cc7031779217e36e86290afa217c2c3903706ee3aba42fc629204e0bcc19f857d10e6436401186051b36048445193770f3a0f243f785ed0bce45549508cfb0d661ab41ae8ce500aa00448818d9d2ae6023c42f8a98a04f3ad430a8b0ca00f0be412791469b7715dc96543cb879636ec71c842d1c8d400ea9e8e33085242027eec5531acd3e1635e90e09eab1af47394f4babbe0fc2799c08f0242004242fc57b10bd19ae3fa81210cd61e72630c53d0a7e3182798c379206d3c9e9c081a49e031b143618ef18e062f22773c5a101b93b369c2921f0dfd2d663818b5898531c046144ebbab6648a433b845c9d73015402c81a49d6b0e1c38186292b013abe38195808c4b1c0c3124d21828234820a1c4d502853a7e1f385e68c4b18a43124e898b4a4a0a73cc6050bd939ce2c3913689af135c2b84e518af640da439c6290db621cc30a8c2c8c4b18945d14e31a35a16d270ac3a31b73250cad44d9d8c2a2fda6cdc6151459363e35e85c1285935c610b953f1dcd050e36c81429ac34bb414d48c38bda0f8c4614d4780461814ace83e71e02179c2e289429a7b170c7444bdb97b62eec5e38bdd175a2f4425e88c58b7a2312106c68f041a19649b94d23804618144108694961f0074056489b913612842bb47d18fa202b4afb457d8c3e18a45874577899615f442f810b0aed345e6c786b89a1b0f248964ce9872a03721c6c337071a494a27ec3b527090fa62c484cd0746250c1f484fc97f30a5c5fc829a9807303c29d8c0299b31c0c8ac4cd582160602666c7031799) (ReplayFast.packedGroup 6 0x1304866943b16c944ce1c19123226619643e150cd8982213492f87a32199437e5218c7f1576516404781f10f361e3413f824f07062dea618c54d2af5293623c92030e02293436391eb11461e7c43286e10a7e30c423c92030e0229348f586c711461e7c43286e10f2a452486f4d918b7a364286fc53f0a6e2fec8e98c1f070612fc86f816716d547a625f9224949b47ac52f8a4d13c23f0429f8a2e949b0bcc36391eb0d7a0dd44858a53097e296c10785bd23d250ec32c885922462934a0d47198e321b82912c12129a2228a750c20f03e2023c7504d439a861e6a7e0c6c72afe5162752c66d2b6537e67528fc1231637e218bc20f062e2162909c375206d2bae17a8aeaa3f73edc1859287164925eea3b93fa88f306946e786db017a25ec23c91fa812b039c04a44798b8218d43368965278211e481b470986e2097438446498de60a7a1fec3fd00ae19224bdc8e323f6069405e904b04ba06948fd80bd2096484c0d2824d04b225ec76cc66d1db20edc4b25213834a484c6e786db243717bc31a5213834a02f41f291fb0b8246bc1fe8ebb04b2480c76cc66d1db22592908c9d728b227b28fdc1a523f6484435e90e106f617041b095b0a3f7069405e921123c719b42f791fa8cf31b6c38187011c1e14fc5e04653817a1704a39912b23c619e43298263204d48460d292038db643d2900cd0f0eea031c13551fb92ca1a4ca2893aaa3df14fc06151eb8c0a373c1ff45738af615ca3e5d56d0f954796621808f157936960d98da4a3c756cc4b2826301b64eaa8dfc68d237d4786148809f12794776a379146a1bb18cc348452fa1ba4b74297452d8a5a14aa8e0c70b1c12087c71251bf81f623ca8c2c9d713aa2764a3f89d2a27746145f69185227546f66298ca5088e32d28b6c6fb0b6120ce4198cfca2cf1bec37e82b89e771684410435984ba3cec1ac51639a9e0f2a8accbb517d6111c5ec51478cf219dc06e51438c3632ba177c05505dd44fe99f95529edf08847b7439f888e0e7a89dc2cf152144de1268a47888648a251cca471472130451d439f9e6a0e7c67b4f179e2e32ea280c5010635291e25f84bd148d44ce3808b7aa24f1c14580510d8e022c9286bc70117114336282831a95172a2c59886c9168d2a2e36586cd192d00665458018a18f160cabc50c3958e023c62541e38432435c0f195b09c53181492283fe9bbf31fc2238c409b6338a46d88ddea15f13449e650ab96b61c145c950a798ce31f42018c0aa13338ec8f14eeb8cda3baa21ec43d18b92f8e5f18cb4a0a7195432786792651412e75d83b724513b6e55e8c43011e2912745ce8b1db6004279dc6ad2b613c2e9088f0a9e2f1c145f346538042007c33c867704c6117432a45c78ca2194c2e3845c9e2706dc0bf4eeba4721bfa4bdc7011dd625ec3818cd89e23122402980a9090203249cc4eeb8e021c0c57f8b5917ae287c17c91469dd30eec79d44d38b3e15342694ed9ab92117406c850e9807300c29d853f1829396e62a8c9504a631ea6f2cbc10a762f325acc70116b1079e33681e70dfd191e2ce864723d530f66f2805fa80210bc02f426581ae099461e4e5798662ff42238c20987b06dc1b6485381b60872309ce3b10a6184c61e4e3f8e062bc25f1cb8b049e2b5a2facc8117c62df21e3c6b7078d09a62e382690be9214e309861d18e1106e20d88531c7e42ac20f909c8837431c20d90a70842426271fc42b0832430a687cd0f052d38ee71d8c7707a20f546294e3b87a60f546214da7919e093c4844aa58bba4b9c1eb8c548beb115c32a443d87ae320a21bc3d307aa2a92212c51b1b4e08b421244318bea2c6a137c26f1b4d10b671f842d087a10c421b8e3a9c8322246d3841d1d16004472081891db1394e8bf93af12c936de9ea8f13083a3c5a6d8c42f0846416a183cdb11b6d04fe09f83071e213906774841d1dd538fe2168e3f086610ac72b4e3f9c8210e48554835885e20d271ec6350bd110d601983f4885b38f421a842d085e396a21ace53086a4332716c461291e4972711d5d10d2509be13782230849371e86b95d12b6536f671f8e049a93371c6a48dbd1b9117d60e682271c5a389471484171c4517ce2c1911e8be317c42f985f5210d17c680b85f1204540ae846907d08de3af2813c0bd11d648a2801d0332056105c81d4e5da1223974116903e9c7f405c211901a81a338fc0688e4a9f7f1944329808b1f7d38f685790a7087638f27f0cdfd1ffa108c7fa4fcda7ea088c2178fec9f73016c1fa4f6787de0b5a7a6c5e505ad3b267ef84231fc108062f282009c6f3eec75482732009388682a9053083a3882703cc631936320429c8c32839b0734703420184020fd258bc701162d38361419442847f08fc11c822d1f71381e7038e0c9c673d9c67e4e079c0e105c7044e2d845a07360e6842f084640920e6c1cd2061377e71184171c4923fe07481ca87970f2c47f4d49885e10747a64d01a006340258dcd4916364fbc7194d019c6e42342119084878f1ad41e34c47a5aa4caca14482990521f9a61dc5ab0de92f8e1278abc96374f5c20b8e2c960b4d8c64d4ae587aa527c8f04835883a3e223bbc7770495166e30784ad090f0f4421f446587a2100c21f40199dfe121c1f385892af2122402a80190b3602a4064846522650d361a68bba8aeb311c29d8c3a869b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x255c5c741e3840a078c329892507061c040fa86db0be6102442d941b140a17cc891869b05ea468c437879d0fde396a204c1f522be10248d190d51e3d29be86a8440924b194c10289250e02295c37e8c7918ea292600b8a3d8a7e2c0a502c38b06ea19dc421862f2ba224ec47280cb01ea0a7a492c2050ca60e0c891870121ae295c648866b12ce31d2329c1e30db608141ab44378db618ca0f1c387070610dc10281e303ea1c049be86530b062d0c4928cc510b6482ca0d492594f62b146978f2e8ca7078c38081f50ca6331442d8c6528351a6e5c1853b16f5194e5568a7b12ae2aea21bc6db03c6081421b869b0d8e29bc38e88b1088110de36d82050706078c0fa871d040e10dc662885b0dc214dc9a8896703ea1b6c3198c63124a194a21bc1e30db608144b380170c660fbc21b8fee93e71e4486e4925849e3f3a326c1f716c515d62de8cc283c70e1c10281e307062cf42ba8b4313e60bd450281f12a823cbc3ca85370f4e24943268a49191e2cac8038c84940b2d0c5608ad316861b6c63c8553002e4b54319853d292927ce5a18a7915ce2dfc4edc2f30c9b458400b45758aea4d8c4f989db0c9a1a0c7e0464d958219ac55a457594f22b9c5028fc10a6e4d420f1c20503c60e0c1c3870115aa2e2459f8cb103e20bd43cb939283c7081436d83870cda448c326838303c6346c1d290dc83c70814502820513e6078c2ba49f393e62c7c3358b2a8aeb08144ed8b77154e15d47e049db93b628f4524853b1f812dde5bb866b156a3a846384b7795823a846464a05940a2ddc5bf8d9b8a762c0a2f9c6bf0be5363e09094169a7b4dd44b14cd987a6005a65fc2a729912d7e0fa8b6295bf1f441bf8a4c956f35146a9822319b52aaeb1a939e91370f2c0ab889a925315342d74665903e4acc9ee85dd03e62ada329cb5f0a7654d2298c6db0e06436429e8e0e89af23ac26b42058692081218bc4d912522f92102caab14ca194c55586bd2a0a18242c38f310cca47ac8ef83170bd616c42db96370b1e348442d88590fd2201410287031a7a2b7c26c8cbf28e251ec2ae844716a1081642d87e922be0814381954116ad0c5e555858723be194c35e9505062e1b5c1cb86091e6219948f583c922561e94298926105e216c42da858f0a6e348442d87e9100a336469ec70309b2138c65f4d219e021b8266cd15f0fd2500c1024c6181ce45ca329cdcf1556199435e86db1a2a0dcc1bc8a652436194a4c6c6c50d862632555c9671555317e0299200986f160c7b04aab869219946309637062e30dc1c7866518be31848f5870302f62b7c5df8b53177a136455586e0986f199462f8317186e348469e950698bf199463096370cca31848f58cd90d8a12f4370885b0fd21c0c62f4cd98e06336269ec0bd072a17bc76c4d2187fa02f266ccb031429318618b8c611a420c5c70c84d298c30c5c6c780bd1a6630dc7828a1b028236aa61bcc370cca0c5c630817b0db61c045478e0f01aa30a43818cd917822ecc5eb87ed07a2023c22392cc9a4326642cf85a91a41318661b83170dae05ec672956109a6104c1a486652c6e30dc33291eb0e062b7c26c86e110b61fa462f8bb7172e2a0c5df8bbd08063d5c0f88ff098bf138c2728121141e0f445084c419d0e193a013c121004d30de3328c370d7a0dec4858652986f0e3c18b4bef88061c2e38591c11bed2c3e3598e9495c7504c87184aa8aef36ec9658b49076e15da533c70118052936ab38b0f13751f462c383770fa1275ea9788969377161c61589ba936f05042a68d3c8ccb0e1c18bc349062d11e69ac8c02862f0c5c23c8f55034911e618b8a650cca11e436d83172a1e161c35e833506a6371c05e82e7225651cc7de8f3f00a2054c93d8f27204e031c1b982628ccb1b6c23c8353017a0c5c332961d23c519962e083170cda02f432783b72abe4b4c97c80512b2511e67aa83178692259c23c91eb149a56243328b21062e31044db8c6113ad26de29b9351136d275e53481f11e5e0e0c571431788f229345338c410cca259c18b8b2123d62fbc5208a3f2422275c10785bd0f3607c43bd882f0492180c2138a2497df259c33283170a6e317c5f7853d26a230da62fca4d062e310429b89672b12086423c86db26a2381c558945903e2023c3cd91d30f1a317c4898281088e0b0c6fc431788f2293418b8a679882259cac48c60862f259c3328b2123d61b841798fc1062e2ada332ca670a7614fc332853726a22c1a533ca6712ce2934ac4847918c2366a581c1211605366e33291eb1b362c0c09089eb07a227a2581d28f25221b82533c9670cca293423c91eb017a0f2477183d911d2366c29f89e916063ccc5334d9b9b3a216c370869b0d86366c4fa4d9da2be1fa427584e329c2273a620ca4d12ce5624620847898c30e0c6ce466588f229344b395890cca3106752934f05be1db61c1956c8ccb29344b384790cca4d8c8f586c70dc2216c8af88a30fd256247e0918505be1db40ce46658db614dc29f8c4126a21992620c5370db6228c3ca8c4126a2381a620c53b0a7e14dc9a891d3182231846064a4d92ce47ac3808a4d164a27e4090937d16ca1b8442d915f0fd247ea5b2cb250a7e2c42526c9670e02480c23c91eb0d7a293462090df06ea242c6368ddf16ca31ea632d36318052d961798c7f0d8e083c2de913318ca) (ReplayFast.packedGroup 6 0x2af409089e2898f07d4572423f813e03ea11cc2f5098d08ce119823f239237ba119c233044208e47014a4d82ce4692183cdb7060d290640f94a48c3f0f5430f4a3d82ce521a4f9c7051975279e29c949692b3173484c83d5183628c2417c4bd0a72518230fc4030d9244b48a087ed0b1e20bc30f86fe92ab0e3c5ad49538b1212024a8c6d7071e079a344cc4b0806315a332c09d08a1187e32c8d1288af100c7fc44098f0612221e7c2ff006d02862e686db0c3a069438e83cf004e102405383790c3a06942e680a108ad10266b380270b9a005c36d86370c3e153434483c90aa61024370866510b5115e2c691090912115c94646898d12103444d469782aa4baa22cc58d06e64fb422c461d8c3a0d240138b5d0d2d247e2c68383227243bc05392eb2bee042cab393e70dfa254a22cc4591e1d1a5e01386970b1a254405395f7232606e448f861388a2184c4dd4951804e17344a8950b232616742d085a3137602744ff4951a32616844ff809d1daa5644884845780b6115c1fa491f8b1a029cafb856d22111a5e0138a65004e511c29b81e307061a5c0f585cd2836216c40f915f234617745b78016920300d49da437faa360dfa458c1b92325227e52687d08d2f1b6c2e683570bb307fc0f140278692009a1e1c375078504ae1e485d8804f187444f82f30d8e1a5c09581a5004e22c438087030b0a191c5eb891f12aa13042a98be50b7224048b8879f07923edc08e8ee4923f1c0c3808bc1160614dca8a48b18d2e04ac614489f8d2e04ac57f4697825606942e6866d13e504ae095861d8c3a19ae2e680168afb2da4953412b804e15f42c486bf223e15f40138b430812247c09544098d8a1b1c34b8a6a82571c042be8409004e162445886db0b9a359c29b86e110b604ac32c81928afb0e0c2be84090cd6586c0138445221a2c0c3808b648cd715f4204961b004e111438089f88afb1024b0d80270afa52c40fb82f519fa3c7ca19457d879e15f2204c02712b2102435f8589223d10261c189590812009c2c28701088a31fc52f8b8f0cd62c0c7ad8c9888130e0c01383d90ba21c04601941b0812216a309c585113e447c35386128d5307ac60043c38afe11644a886a90d4e15c494f93e703724dfc1e149818b6e29d24acc0271fba256234bc1f70d2d25664ac80271302279c2c2853726b22ac24f3c70115762c0c4f04981804e1614662870110b64df437084798a6e11e24acc383004e16144ac85b50a6e260422086c70dc2216c8af8cc511462ae24c0c1dd05b6009a4acc02703ba173400b82db1482277c50483d512b10b6ea2785850cda4d3cad685a10c620b6c06e49578f6a476a309c25d223a4bec1bf457d939e2c0c53440278b9a009c2be95cf02f607ac71f82f30e0629ea2bec57d004e184c19f8b168c2705ec0f58b1705e621bc3808c548afb05ec36d835703fd009e381857d0692009c4ab817b0db60d4c3808dd70c262bfc5f2862f1301184e0d281ff03d619b452485ef222e2a9c101805900ba3b4430982f310de2ef46cd8bc88c272bcc6cd8af4804f0d244ab817b0c26009a2b7c2f516cd009e0bd81eb0e0207fc4f2802718f62d142b78aa4804f1c0443792e705e620944138b250fde1e7c1eb802693cb1b6c1ab495792ae187400b495792ce05ec0f58957067e27b41eb93630bba27bc502882492af05ec0f589e512ae279a4f2c9e512af50d43cd882312ae17724f2c9ed07ae237c1c189e4940b1fbc12946138be607fa0bdc7030c260d2475a8a05147a08140bd8a7914312a9e3598c408c272814102817b147a4e8c0d286db154e309457c8a190bde259c5dd84d9173a184c9124aa7840a28140bd8a3d14324e8c53cc96717760d345814a758886093432a4a3d8e062d0c502820502f6286453a83ff06922eec51e8b9c94eb2814102817b184a29263369122943b317c14e417b869205ea4a6c3970dae451c37f85a119d113a61eb84e882f7259c0bd45778aa615da0bdc17b14f23ad450282050e0628445248ba6865b1b5c1cb8b9a82f705ec1c78a7882f7259c381894d14f23ad45028a7505ea0cb45df8a1d02f60f5c0908c0517a929d65ab89fd16a616ec1eb8121065d25363818a791d6a2814102894d03ea29d436b863913362a9c5ac494d940a0dec68d894c94eb336446f494d940a29e475a81f514ea253446f4a7596a60f5c53a4aa7872e19b415c4a7594ea363c4fe4a79869229e253dc86f175d29e630f8a05040a1b6c1a981f50c663f92537c08f088e3b2a1adc7a706b528161a481e293e71b6c0c949578b9a33624aac70321b123f619e90d4899b0cec86a41438066050a1f0c4cd07c117561ba85d48ee303c4681465387621dc210cc34922d1082eb28820a83c70e1c102857d03c608641d386530db618bc6b48e728433086c36d8653040a18bc2be81e304320ddc9c58e6b127616844aa92e48b2f168c8c942198db608142be81e30ca6255c1c1859707160ddc2c389bb1ce64e04a2391930b422b7c07b81c711fa559c31b803104322ada4abc2050afa18240f14925a7a61bfa329c2050afa078c36d86530d371bf48c94653a6aa0e2c8c985a113e5078e1c38653040a24941c1870103c61a6c5a1895710b6506c4588d2f193122c60fa961b15d622c24abc1f5103e457c67e8a6e8d3707d4204885b28362d94b0d8c7f18b2)) (q (ReplayFast.packedGroup 6 0x1e74797831b0ef61d8429b8131049239cc0388a271ace474c0ad8bf1181a04746c146118cd6303c3088c1516de2e6431586568c230b7454b8b731706304216ec2dd182e1a8c5b78b9907b22dbc5cc82dd182e2e3c5b08b731822252460983ff0b7a184416f838b127918463e186590c610b765b78b990cd6303c16e8c1505be2e6a16ecc1105ba304c2de8b8f16c22dcc32d86110f852e6e315869485bb2dbc5cc8b8f07160dd43358c0f16c20bcc5b98c1127261e8c8af87a9061248740f5824d2b660a5c16e91dc971f2dbc1c18b9897071844167820f2a8651625b7c66b181e2dbc3818c1716ff18ac6394b7b859624da5bbc2cf126d2dce093833d160d24de0f8893696df1c1460a4b699fc22d9e6fd8439083e37da5b2cdf31fa6109c7ec45adabde16b25b1c12716890a0e34682832b652d1619e8b12967b07ec0fc8036956b0ce40ac4a79824e51aa4d8d0fd0d25184e08483bb128d18260fa81f1151108ce1198f3e853b017402b829c8bbb18740d242e9a5ce365c2ee41a1a326184c5398a6506ee16341cd88ed03421bd47c28b4103e616842d182db03fe27fc5a682cf018e0ba469b41a191da068404e85a112750686304861306ee16340d081b913763e14a858b408c27182453283770b1a029c0d091930372184a4a1c9b10d6a08f2204c12102ce33d493292a4843f0dc4576837506a651ac1468f0506f21bcc10f840d0826504c55a84110902032406c8b3b00422c640bf816701562a547bd421f9e0a2cc45a38b130806185c1ba835328d6421420486350c662c6459e89431fbe2d14111821f1c5e49f482a49439e0a2cc45a3840306ea51ac1a98617210a2cf44768a790bd641dc2e183d1164e250c5b94b3d852a179475b907708de4202204cb471626185c7828b3108060dd41a9946b210a18cc31a86f3167a0a3c6eb85e520aa405c20482291c5d2cf65898f0516620dd41a9946b0de62d1c2018b3d16af1034a098480967b3f7c59e8b459052405a59ec223043e38bc82a927d0811067e0cf8414965733dcb108fb6963f11bc87c82508733031c0628398962f1234234886895cf1494979436786ce4bfa569c7450f7e142c24d8e0b11192ac602080752c7603a47cc49b7a3ae445242fd30b0566031417645ff8bfe415c5e648299bc2388a371c20f13b910d600e843484cb09940be8c3e885b10b416b86e30e710e765178c2d16222dac1ce8c1e8bff0b4c83c42ffa5aa4cac37f4127824e0e1c59b82fe879f369c4e442ff869237c211ccc4b0a722ff20a1cc0b1c8229120a0c6ad161d049e59b8387024e05041bc823910be2ab20a0c239166e0e1c556833905fe15340a089b7186e050c44b815c85ff2cdc1c38ad3147a185c17f8387166e259c5738ad32cb21b2451e8403024e1b5c1cb8ce5065a208468486930b7a111432c82190bfe20a4a3f42ff870e2cdc4b38ae715a628f4b2c840304722ab40938339157618d430783cf2b1a0f2436b82ff15620862556c34915590f3eac6954b079d2bae35e90ec95cf0d24a9b4adf869253621e7c5e70b860f3a569c34915830d145f34abb8692549a55cce8b1112105c27bce9d09ee3d7a41ac8351bb513de74e8e8f1db90f8e74589a508322222068c0d11ca90bfe1f183eb05fd0f9627b83e512850f3e2f385ed0d5a07ec1e742ff806e552c17f40d181a2108c217909a94f317140fc85ea87471acc8d783a292d330bc29c8c7c89db1b5c35e85df09d9166e612896886bb160c2a98e1507460f9427b41278692049c35e83871572161c59b91df14ca5514a9b835d0432166c8c9860912a228f42c794d91a1251fc8a58f588b370e1c59b952715722994a9b835d0b0e477caa287050b362f9a1aec3871572161c8ef8b372a8a2994a9b8397024e1af498e88e3023228f4a6c8d09014614e41ae839523261994109893c86bb29e4a93863515760f242f385ed25420d7255dc0c30fda1c1485588390f8e2f9a55cd363070e049c35e833915724b7c53c916f2a8a259ca9b88e3071e0dec7c2821912a22aec51e897ba8fe0f444bd4abb868a456255cc387024e2cdc55c916f14f20864047952722760b9c51e8635095a3acc83988e9283239e255ccf85071e0dea09dd5d70276085a55bc0a9003a01544614127870e08e459b8aac8233238c98e86d70d7a25342e08269013a028c76a82fd1dd21ae408c81268b372e945da84030b352ad696a840d08220efc2b84ab1895a10fa556c34517c128f61a483451749258e15e94130bcd252e027814d129513b61f684ed07ca30724aac8eb0909089e1139074847308e41c3858723be2cdcb2c85cd002e0d240fa8a652a6e145457242398b9a005c59b8349070e45bc4b1823912ce0cb4a9b8d090a2a4d8c41796588473258c1a48b37070e173400b9601047254dc09083d503ea2a9211cc349166e0e1ca93870506922cdc1c38b432cb23d04a6c84c10b06154c2d7858f2a4e1734b00801703ea08e410c83d30bba207451e895484731afc13690e1220208e45f3496386922cdc1c385cd002e07d453c89672a6e04841ea8e270a2a258a53dc2e714f52a9671385dc94f7580431b8fda85d30614b00863728960ba47c98a7b1a4e037c04e806b08ce37fc7538767007658f253dd09907de3fba53cc345152129d65308121190129ae63e812114b929a60b191a494bf) (q (ReplayFast.packedGroup 6 0xdd41c38b47137e0abc2c092631a0e175419c82b71f6e1e6c41182e99966004448f960103ea0ba215bc011137e047466b893a855f13746598cbb041a0e1c5a386471b2e0cf4453422583ea0892106ccb306aa0e1c65c820d18fa0abc22182b70992132c3608a8b0a0a13441af4505870e32cc65c820d18fa0adc157844306aa13242658a8b1956111c2e88c56899312fc2648caa899732ec2dd947b103a37aa264c4bb097a325c36a835f9d1254ac2d286ef0af20e2c2e542b7996632e41068c7d056e20dc1c38b4705f232cc0088c2f07aa18cc9ed92d906721964a6286a929650abe6598cb900220abc65d82b7106e4fc432c863325b10ade3cc838711fa2d1a157c20d18fa32cc65c82b719560abc2bd8cb90f5620dc9f886590b3a29a449242b7997212fc15788070ac615740b3858f23262972157c81b056e30ba106ccb300221e1c6558b5d14ba059c8d28387168e1eac3cc88fc81630b3ca2c81f11a85029648b866d0c6100460588a5d002232cca3482af1972029463e8b73288902961578cb9002232cc56c8387168e0bcc058858306be30bc2648c97041a32ac052845889933d8c57484c8841b16ec36684c1297652fc41b8605041a188a1afc01119660abc65c85bb28d22b640588a5d18ae023c1af8cab088e508c1e98c2e86bf02c415783830aed0abe0588387168e0bcc0088cb328d20d7c1578c5686bf259c0088cb328d20e1c5a382f3016231f4535830f0f3a1fbc32385d11956325c4b49154855f259c112c46718fa29ac6cb830f0343389c3ce85db02ef1fbc777401187060d7c65c85c102ee32ac0d08c97098202c452e8387168e2b645c68167044a315c8f8808f002231e42c7855f055e201a008ccab14ba2e340b384c118fa29ac96080110eba1d6466a88970fd6452408491550abe141473f422581620d7c65c81a1192e0e1c5a3833d044909ce13992c086bf05dc6558387168e02c452e8ad909962e340b3835f055e1eaa265cad90342325c0588a5d02ee32ac35e8387168e26e4168836f26c23e142c18c5718fa29ac047844712f651640f8879b0f2a1e743c687d722921d84140827f08e63d640c882a3059e1dc20d0c1771956174462b81a108b30e0c5c641a195b202c452e808f070e2d1c0b391df0b0631f496082af0eb905de2bd8c311e8231f41c38b4705e62b640588a5d192e25a40f88c228163161c1bb8ad9137e05dc3088cb303421e6c3ca878d0f4e132c22c95912272023404e8e1b049a02c48a3865089972b6465c8b6f171e2e320d0c387168e0bcc0d04177a88e3d54a7a8c9714ca31f46598c57070e2d1c56c853702ee1fc43cf9458855f1e64a2c40a595b2093c17984cb0b7651a405287ab106e15f41af422594ba08941e483e718fa25a4157422594ba02f411281eb1956468c0b384c10f2a48648a48a47849a291c2b14b99849a48720d0c1f10612516409381a0971f0bd4ab54459923e0ddc7c28cb328d2047422c82691d3631f42c386f5185e3ee41ea81ff1a7111661bb8f85196651a474d8c7d06fa11645a38cab05e60c3c3ce87ef2b1e2dce1ea8c2e96df4c74a858cb296d703a48bb4b61ab6a18ca5a2c5e507dd2cfe7b38016952f2e545cb8a97141d0afe15f933896231c8c7304b0793f604845934aa598de313c1e88c20954304845524985803600ac455896f130a04bc54bc121027d28be84693272116318475e4a278ada572224ec18b0086040403f8067093a0a9c39d87370e961cac0b680930ab2119c22e49499ea21b947a747c3810248ea3cbcb4d0c3a2cfa384c1891d791b760ff866b1a891a8e75c81fc8cd707d432bc1f115ad185638082dc8c230ddcac5447986360ff6093834916890c6e19c887c85bb0c6c51782dd002e1af47398e0e86370ff42c186110d7e185416e8c351686092470784790f2a1e7c8a48865283614dc8e98c79183e163c260855f02ce0c6a23cc2dd0c2a30d40c284791c1e05ec0f591a307062daa308c2dd186a061423c817b03d63ad458894110f361f5c00b860507fe49141e485c107fa1afc5fd85831c1e447c9b08aa1239e414a1fec2dd186a061423c817b03d61854604812106221e743f78bf7049218443028eb507fe2c4400b85c1248a3dd41e4927907f9184616e8c35030a11e40bd81eb0c2a2c0c29b91d3183e383c1c1861088f31a8c2c2847905ba30d43518c090cd6309c3028eb523d6195c1ff46a38cd6309c16e8c3507ce38a43358c27030a162435e861505ba30d49be8e0f0d464d8400c8b6b023a482c7f146a387ce491416e86348caf491458881eb07920bcc36e8e1688f3185416e8c35181211e4581461585ba30d4093833f162118468d08b6a87fb47a460f431ba6c22daa11bc5c12a42097405e8709046e0ff216ec31b16d60b741c18ba28973083c1a042dd89722a8459b82dc897318446048b3716220cec1798c2d0972228ca768a2e89731b2c25c4611966e2c4418d8b6b0aaa4fdc3028c2d041e0d04550839d86e2346a1a0c33b28b20b2caa1431b8d9e0c6c96b8ba286372cdc588835506760b745508c2d29da0d04517839d0f46472c8af87f518110b7658886cf28b207c416595030f3618143bd90d3185909265b78b9904920e1c58342498c22305c3358c0f05ba2a5c5c78b6118221b2c1798b7316de2e6435e820f03e2516430a87970f36) (ReplayFast.packedGroup 6 0x39dc15d9187021d0aee7ca80f51c0a0f0c0049648821f0f0c80d80f7201603cc811849101be12c42339395096e19f47ca81ad01ea381406480c51a9a101427f850b1e72372c8028e6f102a164c2ac954f08ba1ae401986d7028902e67ca80f51c0a406c1e180df0b3a03dc80580c91a9a0a9c1519023200a192c05c845f0df24e7a05cc0f720160a8c80282a7204603d4087400da03e00342049019077a02e475480f501ee402c15382a320464014807810f813e0aec11940b9a03e00342049019203612441e180b90e5a1ccc39187e50b22402c07c84588173407c006840920320ef406080b91c0a03e48058f95054e0a8c8119005201e192c233912501ca3bcc2bf8fbb1dea043c0ec8a9c8173102480c80b9203612441e180df08421c7c393880f0fca12c423386688b4f15642c945a583123daa210c3c31cc1102680d8491078610243ef87dd0e461eec3e7872b0842402c07b80f908b23aa2210d01b054e0a8c80285a51d52169c21090148b4f1d543b985590ab6061446b8f6a8b4b03d470285a5048640822d2d0230786406c3029207202a010423483b11ade0f7411a883288130f0c80d80df096211ac2348ea9202a03dc80582a70811003680d901f09220f0c0068ea901ea03dc702900b0b4a03cc2c890232032481c58b90148b4b38147ca901b0786037c2ce45918786406c06f84b108ce16422cec0610fbe1f6c3918139000601d22c8c5330786406c6a680f320464e54857840c801b406c80f84910786037c064807d001a3ce403181b30f9a1cfc3ed88190962119c237846b202a406429985590b2213fc94e400d801a3e52204d2072045003603e901b203e12441e180c7081213fc2ce87b502720184000800d1c0a03e4805840d203211ac630844b04da09d413886391f764ab4802459d8786406c06f87db096211ac227c40d2031102680f81ad00fa406c24883c301be113c3e694c10fb61564258846708d61022227c3c3089e25122c0cef50a0b132c80c43c3a0360f0c80e842b202a107c80b8421819243c2204c53320310f0e210901b01920f0c903932b09fe145c204917f203e03d454a8ea91f2a1554394880f1a210f0e21080c9204614141e1457d831a45d458a4505a036124c06f842f1c0a03e407a900b1d523e54342846f29fe1552210d01b01be36f480b80f901ea019c24784170842402c7548f95202a408403e84550e56132481182a70af9132628284c88afb1cdc0d58579829a3ce2282c0f9201603d4754805120363e5422a87290efa15e439987e5091e037c0d684b50cfa14122bcd01b0192119c23590190aef0edc807845f07e6401431c85e525ee3eea22ac0510aaa119c2359019076e11541f884f31de9155677981531de9141602880f51d523e5407c900b0a0a40641db8153029a3bd479c80ff08aa1cb43a4888d0991115622a80d30bca3eea282d01b091e019c07a8ea9203611ac7ca80f92016037c2828fbb008a039413a872f0e6621ac3b587e5220a0b240e545058bca18dc2aa890128a913464b89004899706140c48f6b021625e2264c6fd203d11667308e0488ab0fcc67f84671de63bd2204ce05203636f421783c3a1e240521d0d23928510d7e29d853f04910ba63828c9c856f138c3808a42855f1154242420d8fea1e548a487a7254a44dc9574191897e0484a1e401185d20834008896714d5004656c81f100222f9c15b8c7d15b2083452e82af06221e6c3ce878d0ec206447ee8c568323023c44383a103210ade0088be715b2083452e82af056e0c443cd879d0f1a1fbc1af83a1110e0a0462b808d26c6359c8818c970a6e34321afc20d14ba0abc188879d0fde1d846c6819118ae02342c29103208e0f2429b958f289a167465542b783e22b62106c011056e2e341b9858717ce1c1465d90371966083456c81f703fe18cc28a8d450de90ade15b82e980222f9c10689f2856f00445f389f3055e0adc659946923461e6c3c6882315b200445f38b7b296e32e412695b10b6e2c242eb42b795b20bd4157801117ce0adc5bd940319721e5475287a717310ade0088f16841b08344b38c7d055e26fc32c82b706e21a6c52e866d0ce61bf41c7839319722d1c410812111461e6c3ce85b31a461fbc29b933722aa32cc7288caa856f00444b38c7d17ce0adc0c28587066a3cc40998cb3115e25641f78d2b0742356215bc96718fa29745c6812109ba0abc3fa87950f3a1e9c3f791a502c6059c6558d1f192e25a4a05420d841a1a4a157c0111581083609982d9041a2e340088be7137e0cd452e822510420e5c2d18b470dfe06dc35785731956059c820811d2b5229aa112c0d90b42143a106c01106e2346c63e820d01921a4c09990e11216345462b8cab14ba12fc1ac8ce50b4229e465c86d7005229ac2238b4706a648948448f0907921dd454a420d937e1a4c1c9882080231164008820d0d7a0dd41128a5d1f0a242c2f98c57195631f45358167234a1eac3d787eb0ec2202cac7818f08da4a92112cf55041b0abc112820d19660e1c5a38b5d05d2209c3cf88fc855f00441ec820c844b083400883d914ba0abc5358225195631f41068387168e32cc0b39601067a07d4685840913024862157c5f3002108960088375044a584463e42259966004410689bf055e0f0c62b84dd070e2d1c17c85a704490abe26e8011041a)))) (q (q (ReplayFast.packedGroup 6 0x3d47548047203611bc27f8e650f821f3c3958408801b406c006848f241a405a04bd1c52009004e70283c31cc2043c754400d89fe406c04b901d0a2e146479c80131c0a00347ca4013a02e0f0c06f80f920163e540d5801301e70a9c0ec4097812e14dc00186b10d6e4d047ca80f51d5203e4805805109fe000c35886b70786406c0608d4d0226149480b81471dea0634021929720320edc475898b03ca217414c944713a5025e27f80030786406c0628e051f2a025c79c832b022614947c7901700b63dcc3b588010a82137467981a91ed64ea41b34097a0363e5406f81ab00821d343a487e50ed247dc6c4404189fe000c6c38f531ed5003628b8591202d000e80d800d02da3aa4133901503be000c6a68493091e123481190172032147c291847b2735000e0b68ea90082407404b8e05203603dc805800d000615dc66e400383be13fc13390151f2a025c702800d203603046a6803d007e3bd47dd8003204603cc80b884f1e72149c290861281e7099c903901480070014004800303be13fc0b68ea91f2a406c07b900b001a0f0c15380f3095e1f7c79c91870a4a101480b41df84ce4054020901d012e38140b68ea91f2a406c07b900b00c200341e180df018a03046a68459202e123c2649023054e1a14079831f19ba1f6c79c8003007a00fc3e68dcd1dea3eec0d4810906663dac1dd89470ad6077a264c6fd00191166133901501924a72133c0971c0a05b4754901b01ee402c00683c315621c9c3f281c981e607620b6cf95012e381401d800d0786406cb2487210e4a1c9c395876b0fca36847b5816d202a0724233846b0b4907261e1901b01be0314779809309623bd4246850482db025c702803b0786592439387e50e421cac80d800d018a11bc3b98b171de61602083c4cb1de9025e00683c32036037c06280f51d523e5404b901508de041c0c2818d03123bd47b584cb0f0a40642ac848d12ae1d52083c0f51d52406c04b901508de3e541e180df0ee61cbc399876b0fca12c405d95d8812f025c80b920d0019025e07a8ea900fa3e5407c900b00824074006901b01be025c80a84c908ce11ac80c83b72bde289c2ac8f6b031206a40e4826702da3bd408384588393123c03387570e961d3c3f2873b0eca330416481c88993406c2478f9501ea3aa4020901d001a0f0c6a387df0fba461c3e7872b1de63bd42048009080a141c22cc1471e71102607a8ea91f2a3bcc77a80df018a024c22c818503121564072c7851ed5025e7ca80f51d52406c2378d470fbe461c3dd95bf2b723ce40a38ef4808300340208ea90812025c0729014893b1bf42f840e5a03611bc7ca80f920160f0c37e90230aaa39b204bc4091f2a03e480580411d5201f480d8097202e123c033800d01be032402880e508ce11ac80c83b72bde289c1f885591ed613cc0d48ef504ce12743a590230e7615fc51540e5881203e480580411d52406c04b9017091e0f0c06f85cb1f76039439987e51cda12cc8118687099240822e5c40901f2402c1e1901b002e179481086870d2a0b722aac7dd0e561552204c00d012e405c0208f9504033aa4702901b091e0f0c06f84090ed21f7c100901509623684233846b0b4f3dac2d2d5f32031116606f80c51de6024c73485808403123c23784b08083025c00683c301be03d407b8e052016010480a805708b208cc03a8243007a408477a84f3168a027c1004459a036025c80b848f0786037c39387e508b212da2c8c4ff0a32213c79c4459801a03dc80585772035010607b900b01ea381480d90170786037c02080750e4e1f9422c85778d0a076222cd01b091e0f0c06f84b6857706540ecc6fd2045043e07b89b28173406424684b0812f4bc4006d01f001a405c05c8ea91f2a043c03e8067203612441e180df019206b404b87710272462439b87db08121dfc2588e0508ce11ac23780f92032405480580510d0e15dc8104097821e406c24883c30576381407c900b0546401422c87df0fba461c3e7872b012e40641d9846b2b7a1f4c224850b1ed6156479c83690305025e80d80df018e192c2bf80e51f7607649568cd304da0da42d280968aff119c237900f076e405222cc3c32036037c25884b708d619f46e59018857706b480d84910786037c06484090fbe204c258846708d611bc80c90150b4e4eaa087d01b09220f0c06f9023021e402c07c8e0505764064235857f09610aee811810f201603e47028f9500ce0f0c80d82bb08b2219c2bfc4090fbd1166087900b1f2a06b407c8e05203612441e180df0192197c58f901508121f7c40984b10b26119c210c559275510261e18b10857738147ca807d20360f0c09c871f1cc1043e03e806720360f0c15386850ee23e5205cc00d202e019c80f83c3203603dc8058f9501724064041810f20460a9c3428770821f40641d98f9501ee402c07a8e0500ce406c80f83c30cb20aec08790148577010458b84690fbe1f7479b8e01046a1eec3e782a307ba20cc6b7410fa032020c7ca80f72016019c80d83c30192031c087900505461dc433e867b2452005a087c05701ee03d4119828b12e217944d940b99f2a06b407b900b00ce406c24883c301be02e438f87270e461efc3f28e77021e12c40799005075a119c807902281733e540d680f72016019c80d84910786037c05c84b701e619f48118dcb200a) (q (ReplayFast.packedGroup 6 0x381205cc04501e5014e02280b90176405c0858053203215942d9410b8176405c022901d083e406a05dc0b90b0a13d41da95b680a7004c00080b922623aa42bd8045203a12540298e05028e3ce47ca80e3017606247b581b70f09014e24a8013000202e48988ea91cc21c9c3f2901b01da014c08b84b081c3011480e84391cc21c9c3f287250ed6038400984b10922123480f90191df207247b540b9808a16d204bd27b1c09014e009901b00021dd4022901d01da10e402d4045812e0114029901509e60ed4adb85852cc5014e80d809702a6381405c8491091a407cb0c9018808b406c00080130eea161404b80450a8a13cc69240458002004c3ba8585012e054c7028045202a120405c84912c32407a022c00100261dd42338053012e0ed469983f5006203f4084810b1e7201147b540978002004c0a98e05202e406c6de848f01da02e480a84f30332119c25887df0e46025c73095fd1d523eec85485850bca0a5490a8632833302e480a80ed0026000494d95b71d520edc73090190e4e11ac9e840b980260244b1d91cd10d1004e0098ea90332353468a405b88ce11ec05c4013830a004c80a805b1c0a3e5480d81d900770384730803b0e4a407c3b591d483b3161c2da9193244236f20b7d01b1c0a10e46de851d203902ee0d589390a0e04543b2405b8026016c80a40138026038c7ca4013802640740a981851c0a3c1c80d401382de3ce405d80131ed610cc73087250ed607266d08f94832b14cc29540bb82de3ce40c280bb202e10640ca804702da004a05dcf9502de3ce402381851a9a02ec23380930e5e1dac0e281ad203e14942528ae71cea0ccca5040bb9f2a021c02381850002065404987290e5e1ed43b581c5017606b480f84a5273a25043e49019135235aa0cac46f203505be0c2816f0e5e1dcc80d416f830a1dac49c8f9482db3984070924c82bf2f243068bc6826b1d9416381ca825f0a8406e411788d63aa208ac7bf0e8a101400a8134807703c401d8e610e421c94395876b01264c3c6d084670b4d044e0d680f10fbe1f842ce87230ed63984afe88ff1d520b1c7dd918f2015041e9498d8681e701c40af40e5800206543e49022812f40841fd8e05230e1c8c73080751d5200244d9866f109217c415a820a81230004233846f0eea3aa202dc05b000243ea022c1af076a45fc208840f20ca481c729901909fe036c245901f1b0e156c3a387510f9e05bc226835504d626a2020c001247d004e0a38e04801b039c7428092800711bc3de4001801a3aa407a8e0501ee402c000901f1f2a406c1e180df00264014001828b0465004e03081ad092202041518e6f0ee21dac16981ca8007000c06381e506ca098a006c001203e3e540d6901b09220f0c06f804109621f843b581c500263bd47ca800d018a06140c480e48083406c23780412029004e80d8001203e3e5424883c301be010c0c68013202a0104a6a80928083003480d80c908ce11ac9d59018801b000c2ac800d00021adc2b9400d801a06146288002801b00347ca401388de53543b9400d8002407c0d680df038a000480f81ad2036124445f4007901e164a000c0030786037c0068f95021e000480a80131c0a2ac4392876b038a000480a83c30026381455887270fca406c0038ea901ee07248054007800240541e180131c0a2ac438f87b5000e3e54001901b018a06240838f6b2032045c0be85590ea9004e00380011f2a000c06280f51d52004c0c4818d1ed63bd408b817d009a04bc0a98b48800f000480a83c320360614003818500024054001800d1f2a043c1e180df1c0a46745584013800240541e1901b000f03e407a900b1d5211bc3b987330fca39b40ec4001800600347ca810f2036037c0098e0501f203d4028900b1d5201f4000901d2442405c033848f000e01140a98ef50336010c02080910e5203cc3e640459f2a004c702805101ea3aa4000901d000e488407c900b001a000c1e1901b01be03140638e7518a23ce47b5816b08aa408424e8a2c800f06140c4818d1ed63bd4279903c8003004c70280f51d5203e48058003001a3e5408783c32036037c0628045030a06240838f6b20320104493848d18c20d541b58001000e396480240458026381407a8ea9000600347ca810f203657643b787e5012e01141da83b7202e40642358d46812f406c7ca8003001a043caec87670e56004c70280f51d5203e480580df1f86024c04b846b076e4062087c1ab1cea3ce2022c0f51d52000c35886b70182353402280431f763bd4086898a802701c4087801302bd041e0c6810680273e540878f39035601c403080032036037c9109017091e080407b80572016004c3918e77200a0794089808300fe40647b581170229044e0388f952442405c10080f7201601840878f390356406c247805700261c8c15d401380e2000c119801303b61cc2087c00d1cea000a04bc003018e0304136827504e23eec80281db00ba0c04131404180061ad435886b7018e35341368271012d003680d84ff001a40540878e052c761c7c3df87451cca405c29280411e71043e006901509fe0f0c06f80f901ea043c8058ea91f2a405c28b8525203a3ce40d5857d1dea0134089872d0e5e1d243ff876b1b0e150449c8f6b09ba061481e4113a0361dcc9398185031209c47b5900506d22242087c00d202a) (ReplayFast.packedGroup 6 0x15b40c18111094206e40458001270211848a386988017406c0b68ea9203a110c0098ef50076077c7ca81ad016e03c40e287690ede1d243f295c11e7206d4088800b202a11ec08388670086022c00080dd03b6117a005c0f1035a07143b787e50ed21d0c3b2808b0886004c77a80010856483c433800b001e010c097813883bf05b4754901b0076012c80e84910116004c77a8001030a353c233847b202a0124270842b03be12c43ef91870e921eec3ff8e5f2b820f6c1ef8543202e3ce41d68027093e4a0429482fd0719077e80d80f11f29076e0259381006e0b0488b40b780263bd41d683b7077a405480b84e10832140c05b41a789c2106442b416f8f4a02b48a392b682db004c77a800380063e52092c0131dea000e0c68002822f1e0c7544043a032128c34090228077004c0b0400d8b060fba001c1db001a26cc006900b03b63814001816d00ba004c77a804301fe3ce42f2811710aa09b413884d0801b076c0098ef5008603fc79c8003001a0494136803b1b7a05bc1da944b082900ee0ed803b1c0905b60ed800d03be049670280131dea010c07f8f390006215408bcdbd02de504a021c003001a406c0098ef50086045c80e81a7076e041c0ed8e0502da398442a84670e421d0409284dd245e077e136808d000208cca8b8e3683b7072400141d9876e1fe42994107883e041c80b41a7822e000c0098ef50086406c80e901908d6069c0e48e04834f10e40b641178006406c07380131dea010c0d38e05022e4064235930f02da1cb46de87430e924884092901f09ba06640204117834e38140018117081a36f401dcf95203600ec00141a78a6e000c1e4901b01ce004c77a80511f2a053479c81a7202e076480c83b70356010c388942f08ce1e020ecc48f00c6039c021807d08d60ecc0498d950e5a1ca43a4870d0f6a2c5417b844b0a1214342df8ed6834f3e540a68f390356406c0098ef503be103480c846b0e21000e80d80e7202a3c1c3b98e050e5e1dac001842b203a05347ca801592723ce2001d01b202a3c1c70280131dea010c04b901d0006137426f8015034e405c0ef8040834f1dcc39687bb230e1ca4237807d00ce076c1d78e6504a20f7438386c903de181c17b9190802b004c77a80ff0af1000e3b9872d0e86039c0218003002a049204bc7730e5a1d0c07384e1241e0054001400da036039c0098ef50086069c80e800d202a10ac270877300061cb400a8254801b069c80e867d2036004c77a80430002076480c846b091a003421c809683b307641da81a7203a19f480d80131dea010c08381e5203e12440068cdd08ce381429980510ff107960ec81a70026489c0ae41d9834e407433e901b00263bd40219017083e123c006846b20320edc7ca848f00263bd4021841f001a11ac80c846701ce33043f0876b038a36840d68f6b144e407a0d3c67d2036039c0098ef50086069c0ec84ff03be405c0ed9015022e3e540a690191e7211ac58a92930125076e24781da83bf039c0098ef50086145c28e901f1e72066407f87470e561d043b98093024a405423384dd00a2485a0ecc67d2036039c0098ef50086076480b840d203211ac24694ff0125076633e901b00263bd4021848f03b240540edc46f082e00320ecc1a70393000493d41a78cfa406c07380131dea010c7028f07202a069c730816d0e4e11ac3f29019022e103480b848f096d069e80d8e051e0e405433e80e71b7a041c1da9019165e4c3c23594fe8333004c77a84ff0a3a596c79c4131826200040098198826315249694117876e13fc0098ef5022e041cb0c851d203e3ce40d995590e8e446439587251cc238140288f950a9234b47794117a036045c70285490261045e08b8f9500263bd40c6803a833311ec94d8f1d25a504c69698ea9022e0edc80b848f09fe004c77a805107e2119c098901d1f2a3bcc8d88d468263004c77a814d1f2a3ce477981ab022a1ca208bc3b709fe405c0098ef5083e36f480e80511b3e15241f88ea91f2a05342338ef31e721cb43a48b14820f00040838117012d041e000901f026249ec0834131876e103409885330ab2159c80d84ff00263bd424881991b4a3ce20ccc0130a3a05bc954805107e104c620684ff0002119c23d8ea902623ce493d816e8263004c77a81b32ab21d1c3958ef31f29041e702840d09fe004c77a803d1ed604c4233847b203605bc75480e71e72062c08380928263103468f8532822f586480e84392035042e236871081e7397ca44920e81c33ce405dc0ff111902e6281850b0af24072020d41300810246233846b07e2015c754405380263bd40de81b91e723e547b581871271010680d9015008202440d390152036004c77a840d203211a47ca87111d52165c74040418082405480d8f9500a602467028045089d014e2068579202a406c80c8469091a020c07880131dea000403181ab0e223aa40428e81030a24e48bb87670ede0a843e787e501ba35bc25a84a70cba408a022d63b239a2c5a020c0131dea405480d8001203a010479c80ff1f2a16cc0d587e3031a061c7548f6b03723c8c2da4041a88e16cc7ca90152036407421580131dea13840b08a25037a004c77a8001031a061c7548f6b009602ac79195bb0901004e009804500a640540208f390212406c04892e9028e38140708ce31d51010609880b90082))) (q (ReplayFast.packedGroup 6 0x29ea005c38314f1001e17a8d92800729dc1078b1880033e540098ef50002001c0d6901b024a03c4754803d202a0054233929b030a07143b487490006405c00580e08007406c0928ea9007a4054000801508ce4a6c02b80ad06f2000c80c83b501220fcc2c59036802b0494754801500c200ea00ac007203603c40019019092e06b40418015027247643b291f6802b0494754803d202a001c80d80f10006406424b81ad00823ce4021800b240e408c15382ab2016401402982110cfa061425a94db0389002e80d9017002a36f420f800a802b000c80c83b30e46461c80d80f100263bd403780152a663812021c1251d5200f480a8057010a001c80d80f1035a163c001901900263bd400087690fbe07140e59105030a061c16480a922623dac80582870522044496e84d703d215c2020c007203603c40d680412016012c33e80532046010c3a4876923ed010e0098ef501fe00f480a8043000d014e15081251d5200f480a8057000235341559005265e0a1c23f8d5705d5012e0098ef501fe00f480a8007203603c40019019092e12d43ef8749162a223427f9413202d01060098ef501fe00f480a8007203603c40019019092e06b40418cbf2046010425a87df0e92010e58a888d09fe13f480b404180263bd407f803d202a001c80d80f1035a0b240e592070ed2405c3a4888c807b0494754901b00064064022803a802b02e4003400b829a4072003c0032032001c246901a800f001c80e901f000640640098ef50002406c09280f11d5202143e490230016381401e80450872592466e90150e3e1c9c34280570efa1f94805805b015a4cbc177826d200a3eec0e9919a8017049408b4007a03e001c0058125022e36f2005c0131dea407c0208e05007a03a403a87270fca1c7c3918015000e405c80d81251d52015c0058f39035606fc021400ba03e00540928ea900ae021480d800b0492001c80b8003203212541d980131dea0104702803d01d201d438f87bf080e1b2439387e50e46019c29b8083000235340de80430352043c7b5811125e61f241999023077617dc01b81cf0e0e040c08291d10989010e0428003203212541d987bf080e019c04180010f9a0a8407280dd201612a481187c30cbe401402584b28083072400a403b8f06381200ad015000640640039017092a004c77a901b01e211a402284b11c0a1f743f0872b0ed63bcc7548e81030a053400a400b800e405c001901900263bd427f85192b7a040479c40078026145c91084a5082a0efc76880408007000c0b68ea88007001c23e8d4d20f600ec0098ef51f2a010c7b58187035201fc001800b2036022c0008053054206fc06e4053891e019c07891768087001c23e8d4d032e002c000808b000606e406e856d0722413a001c0072036000c80a8417091e3e540788467203e010c0d681c5096206143ef8113230e02dc702400b800e406c0019015082e123c7ca80f108ce004c77a84a108a6407c02181ad038a12c40c281870fb63dac56992dd1e71001e7ca8003202a004c77a8001203603c400580d90916128480f8043035a07140c281871a9e02ac7b58e05003a58ec0be871f0ab2001a005d01b1f2a000c80a800b00263bd4079805309fe145c28c90171e72123c20b92330203446c58a4053807603cc0058d4d00a638146a7938106f230ea029d01b00064054b1d87250ed6123c03380f31f2a03c404580131dea000402980dd054204047b5856d144e11840198021078a05ba080c07f0352061c5b540f39f2a406c0788003202a407c0d68043038a072c0c28d4f1c0a10bc089917c80871d94021803b000640543b487232c7638148c3901f016f02e4732404b88ce4cba021c4ff0006405400587bf0e8a399480b85170332407a01dc40d202d000e0098ef50076000c754403b80ae000423d80ab268a0edcb0e83f08017004c0b68ea90076012c021800b202a11ec0ec400b816e010c0b68ea90076012c0058f6b203a004c77a8001015611ec772901b202a10ac27080f30a8213fc02040f380263bd408087fd0e82060c907404382da3aa401d804b0086407c80e80131dea000480b850301e602ac233847b2036405473287b72b7103ce021901f203a405c28180131dea002c7b5810102da3aa40c280f3202a04c480d81070491010e021816d1d5204bc05380131dea407423d901509c2406c2158ee500163dac51280131dea060e0c38f94825f05b4754804308f6405480d8467000204bc05b80a8825f004c77a901d09c20124215804b00aa38147dd963b0e421ee40fa83de8087004c77a8043202a12840058f6b02da3aa480e812f0042012c22e8e050ab210cc7388f94825f010c80a816d1d52000405580b7830a3e540098ef5203a002c7b5810103521f8c80d404382da3aa40008d4d268a1594875929a801f04040c3875323f9002e0b68ea901160004005901f094215b40dc80dd001e061477c817f0062007401980a91aa2095c1b887c905663dc45fc400fa03640740b68ea90016407c250856d275a40540098ef509c201240078f391d2e3e52007c00b203e05b475495bb2a9205b4754800b203e3e542b68183022212849d690150372000404580dd20364074025800f08ce010c6a8825f0f923efa021c42b00263bd42708049075a0ef41ed90170f761f7c6a3400f82da3aa4025800b203e) (q (ReplayFast.packedGroup 6 0x258472088aa819f021408340c18d6a566c2e285c30772030401b88b71f965772060c11b029e00f69ed81fc803b033c05486b50b8a007401e85ed03f6016402a8043018217146b880ad0a9a0af405481190a8e000c34a83a7079605647158425024e29dc51140cf8152000c05685570d6a171400e803d0bda07ec02c8055008603040f5854d057a04642a3855314f2033c1e58a970e0603ca067c02d01521cd489440c183020d8c1324043805a464a01ec02d232602b42ab811900ba081400880570b86154cadb854d057a02a42a385c50006010c0ac92dd1ae209bc01e40438232017410280570b8602b42a995b7003a15341dc8557000600b405486bd0b621a541948011057a151c01e826f036e582a01eca6114aa28dc51880430c2e00f2057d5690bd102b601685b2800700b408c86bd000602b42f485ed0d6a1ab40288c7924c102b600190fd0d29021e7be87091f49000e0168119015218ac3c180870bca460c4d890fd026e03042d885b32a8e4d8c3798157029a4cac1d58a7900061b5c19b83c71295000e0d280030021021e3158119040a00443c1802d0b62259c2d991930de6054c2a68157010e49ec50d927d2256504c06283ab2c1629e428d804313c607c47ef4087805a16c437985b302ae053408c8967232618ac1028011015255843c186bd0bd6261435986ad0282570c0018b0d14f1000e0018000805b168c043802d22cd021e5bf86fd015a00442cf80af023202a42c780871896322c64d88c512ce4592043c0a90232163c057859f015a021c0088105019e03f42de810f19863084568861716f6588c5c3838f1675043e2de8bfd155e185c5bd962316e20e3c58c40fd8b3e4b5405481190b1e02bc0568087002204142d180cf005a1af46198adb0806185c0f882cb210e43247fd906b06a617944d882ef06260e5416b838f029e03f2082cbeb17b22f3c2ba8bb4819f021c53c40cd825e1a52056c02d0dfa02b43494087805a04bc9ec402d8b3e00b41c383832cbd00b6066801b005a0464043957503fa04e2043c0cd14f21bf42c78119010e04e49c5881103d6043a043c58f0232033c1b88086819f1af40678335005e1054042801b01120464054948f02610336060801b02321af431593f727c216ac2a886f528121a54acd83a9020902be32c9409015e03340168217015204ec1c7838306a60694476800b0002083c4df413b815e507409d95dd2ae904ee05780cf0b3e50740178659082a021400d8089023202a4a47858f0d7a3f2c19a8a79010e04c637a8d1b1a1e16ac34783f1130a04c46d64087851e0814043410f86ea0de453c80870e06043a043c02f019e10540428087137e268c4c98961051a242426084031d1a2a6a09cc0cd005a085c01780cf082a030400d90fb040a26fc4c98bef12c102be2cf81830cb25074056813928121a3c00881190152523c96a85a10b46208453c81950b6a02bc2fe80012bae20a415884ed027502be53c86590022046405486bd0cfa42047d1907f22b603c40419159015e5414ab89043055618ec03c89c3195a2e4456d87b303e2465439f40af810603c40578eb708d6316c4b58a370cc607048ec4195a5aa004408c85870b0616ac057816d000217f4840907f1d6e420c23582391885060e2cf81390cb25074056940906a60c4c19c811901521af496a81bf05660c8c19285a105720e3c69391b901fa2db45d28c3302df2dec55140fd8b42037406f896702de0614a23815503361e9407e912b187a35240d59181236624e20b7c96706f61bd42d5815b1dc60b5a0b6c2b1027504e6097941c826343f47a640ad815a168c79d40ad8232081487e82ef0152523c35e812f034a1b5c34785e5254245ac8329123071e559c05685ab206e0dec0cd894709de136a056c5b505ae511c2c18cfb015904be2d085a30f21049619e8b4a8233513c05488e308a21614ad685a1088a241408c86930f2203dc92d41198dfa513a08bc5bd2719044e03291d8821f23c444291a11239041e08381a50e060e3c49641078046233c45589c912de29bc4d14105851e48f2081d56109562b8c15e85ea816f170c2f540a9a69e170405b95850d7a161437a81030526082c07b82130bd60fac0544103816e1704ac2858528de0abc08195ad01b9040e05b858522060f9c9a786bd0dea51bc06282e105c6292475281032a0a0464985410386c20dea080ca45149e28dc0218486816f02dc9a740f394622db48d08c2081cb45ac8dd8dd481c3392c24b8e44816f02dc16f80e10d1a0394ad9801f0ed9039698a82df0816170435e80e525f2160c6ab40b7a62a170405b80e101ca17ac1db896707e1039634695b3050646ea070d3150b82179c4b3889c816f038498a85ef016e0d64a2840e1803a007c98a85c12ade1af4070893f0bd21a343e595b3050a242c11280b681c317042f585e705061f2a05cc167041902de2e0845d2756102c98282830bd502b63818a9681571bc4355836c8123412c714408b8b0a53f203ac3751f0901be2e0823d03f207ec181845b006d016e1e48e2880a71b6c093861d068d012e24480a92796254a021ca4f080628c2020d013032900f622390ba802b10e47eb401380261c040098c2500262a3c53c8013002a07fc662870310b6506c29b803b26b214c46f2403b8b0a161c0bd40159832004e89d81ff0cd6) (ReplayFast.packedGroup 6 0xc01680e10d1a01e42d880b30de6358414b80df0bca30f40688db1039a06b42ca82a5017d02ce016801d0c56033c012811901c206141fd8003015216cc059838f072e17d41e791bf0242585c474830681670044201854d0165038600884030dfe448c36b80b3a14e459459883d1244901860168b2280bf007431580110152033c0168c211866302c2de8b6300be28c40908b23097e455475687e716da50ec36f405f803a18ac0548c330d7a0182014c0cf023200743158011004a00b405486bd005230846198c0b1cae2d8c2de84bf0c8620dc41d87eb1016158c92c81b100be26248aa8121146201862c3950516c23cc45b6816f1749017e59180c2805300743158011004a02a42018b05003a18ac00880250806033c0168119015216f40148daf088e448c55286590c7e16cc8c988370a6e1fac02f4029803a18ac00885bd004a100c0678119000602a4321883710761fac3ec8029082e10741e8847318ce023470c8461152500a601280cf003a18ac0148011080600b48c9805f01864d8c633405f98de13ac52a4029883e10642384025805a0074012805f0b66464c08c80cf005245fc31580a90a9a10442099413006a00cc01080d902064ee44c7817d14f23cf40308a770a3628443818a3680c30074012802d00be16cc2a68411015200a408c8413020600d401093b901b618ac1a9838f0449017e3498029805a1ba49954025805a046405480250916118486590d1091a4302012c01d0c5600a400880cf000600b408c80a9004a1a3407385b300be020c72b80611b6201e40688431039a03840a7815504520a941078dc9034636ca03cc2bf2b1254fa030c5e528e654fc385405f80060074012868d023202a4aa390631c8a03ac114902e804b033c00e802d023202a433e85b10d2605b4012805f00f2018405980e1217243048718ed3213501e6818902f01da3b4c871902480c301e403085e521c6088c7f8406180c23eb47d380ed1da501e61569051217a3834ab0406181d2018403c8ed3216e558423184611c1a0bbc01980d91d8623d4b05917703123e2203cd0952ac2118c2308e0d05de00cc06c8ebf11ea582c8bb81891efd017e0128119019e1a4c0b68003005a02a433e8de71c96393c7228e471c120384ab090e301e201941568e0d05de38e46cc88f52149009608c80cf0d2605b40169193000619f404180251bce392c7278e471c1203840788065055a476423584691b3238e407b929a804b02a408c801d0c5600a472b80cf0d2605b4001802d004a034481a85e504463fda012c01d0232033c349816d015218ac0148e5700be01e401685b30a9a464c00180e10049017e02f8f970bca211203cd039218a088c2178ffb0bca427a012c62b1cae01cc01e869302da181401282ad0556073480485e50bbe44ac10888d7112e09ba012c0611b5e020c33e80250e7a1cec3b287db102e205447f85930736156c03c8667088e310c25a843f0dfe20d482686d725dd03ae11a88471fe1039e0738de701de3892073c0eb01d23e7a070c6bd035a06c40d98f5d1e5a0444ab3950525b900a601480e1003a046410285e5005a19f407d80e70d260afc079905b04524092079ce6321a203cc7698f7681e740bc022903081cf00a4070801d023208142f280a90d1a38349a380e720a240bc81880452049039e33e801d023208142f280e100521a340548e0d05de22e4079802d01f606b407340fba13642e402290c081e7017c7d58fa71f363ecc3298fac81cf00b4014801d0d1a039c0708119040a0bbc45c80a91c1a3ac403085e50cfa1f343ed80f300be12dc7d640f381c201840148119040a0bbc0548e0d1d6200b400e868d01ce22e43e687650e0623fa073d15b21a24302014c01d0232081401680a92a8e118c230868d006a008406d80d9277200a428740e1803a046410285e5000600b40548de71c9638e40d680e12a8e118c2308e470d1a38341779347006a008406d80c91c9e38746cc8e0927720b94155804708de0194136887081c3000c6f3802d1c9606b400e8119040a179471c80a90cfa3914070808301e61a3470682ef268e391c7278e1d1b322a4c70480e70556044a079c02d00060384722801d023208142f28e391c96379c33e8e2501de391c3498469057e12d470487db00ca0a9401240cf805a31e2060c50b0af902b62c192bc807b298452a8447146d008e17180fa803b1a3c37c8119015a154c00e85e7015e51cc06080ad003a008c08c85530772155c35e86b9063a0d4a011c01d0bce046405685530bd20ee42a681192256000c35e80431b7e056473a86b8803b02b42a981190b8a0074acd80230b0e3cc40fe40238b8a02b400e8003007a008c96e81590182155c1a981b7071e05fa060c5530232566c9dc8694807b02b42a98119003a566c2e28155007a02b40aa814902321af435a8553003a49842a682bd0152030458781a4818302b408e85530232566c0f5854d0aae14dc0019165079628f46e98c0a804702b42a98119003a566c0f586bd0d6a49842a682bd015217142e185b70772155c29b80030182008c01b90f7034a004454580cf181630845188ba503222c4a067d1631c82050c51b89fb149e0f44044c2f313cd008e15e85470d6a008c07981a5131a049c690885b22be069409380230112033c7978311224223e443f40f3810a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c144bf40ad846a029c454807f00fa02b4406876312ce4b044c140a780fe020ca798587014e1e248a487a711c6387c4d08907254a0dcc4638982814f53cc05388cd015624d403e80812576272c00189c11359029e47194f3014e25b4041807d1342071c40487d72a4226b423a83d312bd029e10b94f300fa02040538aeb135a05d44d081c7101220e495589c704ba33ac19a417582ea2ffa10bd4f3120e53cc70f87af101608d40e3d4f3015b01fc04192a5015905e64719466815733840e388a90156271c0bc89ad0006272c11288cd042e260c03f807d01024b043af878d1072190413e4217838e22a411288cd0156271c0bc89ad0d7a01fc041807d0102160c9b089072c4a1eb43c687d71072085c13f8ac30c8508960bc89ad0d7a01fc041837512162684112880b045a02b62b18561130613042c780ad132108960bc89ad0006272c05589c7010220eca2b82d082f302ac11289c68157071c45480ab119a01fc03e808102f20dbc4838e1f0f5a1ebc3c687d70ec2386c96089ad1306085c54f80bc82f302ac4668179038e22a403f808300fa1bd448585831342200c4c1417980fa020435f86bd130626b4116878f1c3502ae0e388a900fa02041ba85f3130608b43d78e1f120e0974119890b015633ac0bc8ce302423412119c8a900fe020c03e8803134108b60e388a900fe01f43b092c0838f01ec03f8083038e08b44e385f32a3a260c3538233120e387c3d7880b254a08d647189a08467447412e837e845b3d544d68225a55620f43d88e1f0706241a0f9c07d010237b20e3c8cd1eaa26b42c3837703e608940e3833900fe020437a81ff1a6a486468c8369120d08967aa89ad119a07cc1bb807d01020b0c13d878b1036257c68d89c51305085e1e4808300fa020470d89ad27f60f9c4b6421383ee4862108c8e31235083616588868417097436a85fb0b8e0e4c37e852f0082250a104c0350b92096c100c6511f4219520f7c1f515a907a620f89a483cb34f4a5141df87ea015c14f41db9fea3fb420b8ffc83b33bec77e842b1ded06860fa83d703420c320e9c29f009e37420e7d0bf219e17f481d41cd8a72502a0e5c411082600d442941c9859e221a0e2c15d02c24bcc3c189a4838337647c684231f0d06fea0d93f310b504b64b39637025a1a0c1c385dc825b000c533404b8b120f8400c83e7025a2d2402541bd91e603741598692837316a46aa41b78dca4d420d9c68d05660e820d8c9ef13d627b423289f48353049c1a48b3083470bcc8db41998b7223f40fa860d2711065e2e681f503fe3fe20cac3d502ef04840fa8311065e05dc3ce4191a21e08120c4c127067a2bca0c1ce25201a4a2411686e51c41060629c861e82df049c8da406fa8de01ba0b6c33d170502969af80a482b319f42cd414996b242aa0a1c8e32acd050609393a2827718a4545413984123f32042c08523c104c644d841a825f168c8b34125a09e14d208cc379132d044e0909096821f1854083c003002d0416173906682073b246fa40fd8b8200841f691af1d7602f4994905301b6117207dc1f7049e4d0c8d140f39d220e12078c127067a2d32037c06f046d03be3ea91a281db0b3c075c1f10faa500a074c1f5059633143bb40e787a618840fa941511f903860fa8a4081a30cf41078000819f3cbc5ac40bfa186293a059c5531e7902a631a85e680f32574649406188ce05ea02fc4a52621010e76a894c805b1614964402986fa1872012c6cd0321008e0938124803b04848f2400391c6010c08c8029040a00941fd801d000600b40548079017e45aca0c846300be0e1c1c581dd004627fc8df84aa80bf02a400e802900f2010c08c82050c5602fc950818100c2033c67d941900be179401283fb0c0a000c0d28a79016639045818c06817f02a400e802900f2017c3158119040a07ac0678605017e069453c80b300c22c0c5bc91a118d502fe08c8029040a017c054801d03d618141c393db08820ce4363943500c255fa02fc061003a00a40678605017e1b0c02f80d116420d2458140d1824e0e1c5818a98817f02a400e802900f2046410281eb019e1814381805f017e049c1c386e110b6457c8d18b0316a502fe054802d005201e401283fb02320694489965f071602fc2558512817f02a401481a5005a00741c580792cbe0464102804303d6033c30286730e6a232c19c86e110b6457c8d194111e3e0c4203cc38f0706069202fc01d023200a410285e503d6009406786050006010c03c80b3017e14fc0688a3513ea0f441a486c727fe017a068c01d0c0a00a408c820503d6010c00180cf004a179403c80b3017e16f40548029034a010c08c820503d6007430283490d8614fc3708f2f01a20e0c50140d190b61fa442c84bf018650ec1e889ea817f28a451689e9097e3642059c043003a046401482050bca0094001802d0dae0e1c42386ff0d1a47cc093806707f636c461e8b1b01a207346f482a50646126c0d693631a9245dc285889280f30fec5128a33147e28ec5cf86c30b7a111c89183490cb20b5c31e85370e29017e51691ef14a100a6012801d0c5604640148bfd26c61a22014c01d0c560044012805f080600b401493632326293a014c01d0c560044012805f080600a409393632cad00a60c28025003a18ac0088029049a017c20084030102033c08c806707f6) (ReplayFast.packedGroup 6 0x24dc5ba40db820e0b72069c127067e2ce2060c70317ad02eea1a8a8c812f031c06488d280ef0c840bd406b8e0a2f62033c06123fd018e09081a280c31c143679222809b0b3c1698a86808f1c145e840398e0a2f12004c20f0c2e03840fa8cde800b1e0c75e8039018a032406f80f9211a4164026807700ce051c03080291f4a3d0c0d580631d7a00140c280870f0a45fc2ac908b091a11ac00487670fba1cdc8e182c9220900263e7872b08920024755400583563f0c49c8005008e1da483e874919e24a72033c03900ee01347d280f901be1e0c75e8f0d012e46ac6e1872f0ed6019c49c8f4280cf3af47868dc30e5e1dac846814d211e57640d6909124ea489c83e842b145d01368428039211a123c7d280f920b2037c3c18077009a423c20f8067028e3d0c283831f0356045409a40679f4a416475e8f0d012e46ac6e1872f0e661dac3f2806b05a63302026c029007201dc846848f00ce3e9407c905901be1e0c75e814d02a63d0c78681ab009a424404b8dc30e521f3437e82a72125025e82c8ebd00c309b413a88d923763f92026c1ab018100e601487831d7a43ec8c1927b009a3f9483e8f0d012e424401c9085093602ec396876900c2423c0a68f431cf63e948d580ff0a16038c0698dc303861e4c82c826d07360a841724061875e069a01cc097212243ec026803924f6460c3c180db03da41f4786908f09c23af47d291ab035a1c447e1810b08ce0184136908b0a661bb41a78eda81b7025c84890fb009a3c3493d907d0042007c3c18ebd2356153420a840d01b6422c8468f151ef907b687d802103da103a04bd0fb009a008404b9085243e149477640978f0643ec026809723563c320f6d0fb009a1e0c0cd818521f649ec00f878301b6421404bc097211902ee8c387491cbe423c0a680bb1e85025e014927b20fa0ebc03390fb009a3c348c18fe500721e0c75e846f0ee6105c39680970f76423c1ee814d0ba607b407f870c81b7122c06d907d1d7a127c253908b211a40ac1d887730e521ed422586391b6a0da413542138d9e004436b835301e3086c06840a78d9e1b5c5a68011041e03c436086fb014e068a108c6cf02da0042105c9fb13c605b453141f396622b1c0b68c9c83c715bc18441c7990e034459441a9824e0cf459d40ad867243fc445854f01590646093833d15d90626093833d163105d619e81a8815b0cf419c8a7927c21814093834503122bd457e882f15f102ae63b8ca526f22d02053cc79232d020e05380c30fce452492c858f2326029c0558082814f029c65740ab81861fb43eb80ab14c6526c51840ab81861fb43eb927702ce0e0c5c9949b16d9029e05387d729363082053c7ed09c6030c93584eb29ea2952041c4dd0102030c25f87ed0fce1fc43f7883922921e7c92c858f010632f455d80a70c7a196489186ff193a1b5c4288b4c814f1a7c1859193232d020e04080c30fda1f5ca4d8e0e81034c645ec407f8b0e57dc45889ba80fb027c9c74029814e1c0c014406f80de1f12014c07f010202ac03e8029010606440f98383243223ea041c0a7010602aa03dc53b0dc100a603d807d014e02ac0c8861d11c21b1c0f981eb00520ffc370853702ea04b203dc07d014e02ac0c8861d03e607ac056807b05b6078a0c8c387015502b603e80ad134e07d405680a7015601f44d3861d024e01fc040921906fa240a03ec003005201f4053820b23d602ac0f180ad11c62674308941b114214dc0e3819112fd082e03e86bd015a238c055807f010207ac001899d04160dbc90c89028417346c68a897f038e22820f9c0a70686238203ec349014d00a605580ad00fa238c42d802903d6457c1c380a70c3a50444704029900a1ea405380291c86020e1c3861c8053029c014836f014e01fc0418995254a25dc74d8b5d02f501f642d915f0eb60e1c00188e700fa5164464407d814e0cfc03f807d28223edc0f5811d040a2bac77f88a1258225fa0bac03b26b102b638080a68157029c0558701125d02ae05680a700fe020c0558883000624840ba81a511aa028448781f31166587448a821114925444a2e41f380fa020470d91f5294505d60ba80ad0006248403f8081071e0cb44778213116505d600189210156220c03f8083125607cc95588b3107658744058915254a0842055c07f010202b40ba80ab000607d44904175830a029c0138003124102b60538127067e2352055d219071e23ba053c0a70156085c46a8175116601f4040945903e247e2053c0a702ea02b438288c90006230459b88ad05a21334306879b10462202053c1f10596085c053807f00fa020413b878f0ec24b04105896711b5085e59b80ac814f02b40538217166e21ea10bc0a702ea21dc055888304170cec179807d01020b2c0f882a8838f01fc041807d100505d64b380ad11c6029c03f8083010205d43ae875f0eb21e6441c91490f4e071c95285610ac6163c34e84c11c3e50a44b988f70cb2152c045820b0c8a25f20e3c0ad11c6029c0558895123625d409091c7166e23720bac8e3014e01fc03e81c702ea22549608974838f029c055807f00fa220c960891482eb02b4053807f01062cdc0ba888f10f64a944038799099a22640018705114105d6056855700fe020c0ba940f0ac105d60568b37100e1e640e388db099a25dc0018174838f01fc03e92c082eb)) (q (ReplayFast.packedGroup 6 0x2edc6238068811703845e08bbd15e6022c0b68a8281172bac50981ad17861aec5de8b9715e6086c47190e10b0a022c1078bb906e22d5c5db8b531e26100c0b38f6c835b0384a8341a79776013457980e117820bcc28840e180062eec0fa80e11786069c579807b10b6207c0018bbb29ee2ef20d3c0e1178601340018bbb16be2ef2070cb9700062eec59b8bbd15e61b2c07087a3034301348a9419793de28544ec81471495016602c92b4830b45ac95084da83032a045418a8528fe29fa03dc07b070e3ad409381811a42060e00186db0e3a04b20c0c6d900f63394269407b870e0e3c03d87030e023ad4093941b11c614dc5eb818116862f74a83811318510606298951280f71c0c75a8127070e06049b18b550d8a01ea0c0c96716a505d635e89d682df44aca398304805300a465f414d805245da09cc0290e0d045601487368217373c28a40bb817618ca082d07d1d5e4212081c3d703ea01340d0869f0d42176c99d84e881d31e9c8a48167148e4aba071c1f12ac9036e1d183e509f1035e090905f061d013618d833d14f2238c02640ad83e20722026c04d279e02b49b18174815b01342d98479009a0ce406b84ff024e511c9e780ad069227ec0e2811d12ce2c9c0e687e70fe613042c7915d0021035e9e7812708f214f429c92e9164d01362ab83fd06920cf40268605024e154c2a68b2702ea035c2638b4081af013405dc0030c69013602683490672035c9ed94210cd62d8c093833d1682188405d40d7809a0ce49f084792c020cf41a48127168207d405dc5530a9a2c9c5728174809b15341a4833d017650841c18b6302ea1af4093800301ae2d3402686270b561bec2d09213206e067c53983a500220b3c2019068817702ec06bc127043502eea1080bb0692004205dd42102ea02b42c78537024e0ce4068834908f2185c2a98b2707060e2c57682f5232627ec0bf81671ede308a026c0bb045e08840269000817740fc11d824504823f1c70890fd202102b605680d7068633840d440ad824e035c67083491675013619c8e5d207e43f411340098b9a02b40ff81f50012045467080ad2aea45e4a2880670c42013405d81bd01f2040c06bc127067a0d1457b40bb8d9e02ec37281bd01f22da205dc6e701ae065a026c009015a3384a2880670c4201341618115188e3a0c20780e9006a0084aa580bb0672036c41f867f0da23fbc17d83d501c5036e3728ea31f8a04e46fe40bba1fe4f8428b8bf4809b002467080ad00ce04542e6853727ee43fc346833903fe55d4a289179285206f407b80f916ce311c741840f22fe149407483c109060c74327804d016a209c08e8dc4801302ec00481b72699002608280ad03ea036c033860b00124b9c413879f0b9a07fc6708c47029a0ce4a518af702162ca20a6c067188e041410d80ad03ea17340ff80db19c21b3c0e3888b08063f7c0c0816e82170b2c2018fd2820b1bac05d86e510f9002605d80db015a019c36780090dd61b94445934d1566060455f4009817602b46708a87068a07d42e681ff01b616e4033860b043629b407080d10d960024107882b0dca180c2138fc48177045441f806701b6182c67080ad03ea02ec413879f020a2a1ca2c942b15ed041605681f527c20ce403380db0c16045441f80bb104e1e7c2e681ff1fb60c2417880e91ff2100ca1882cb157d03a636786bb0372311a06dc0db19c202b403385cd17a62b2c0fb81ff068a03a41658fdb002a3f4206dc62100cd035e7ff8157084637fa05dccfd194e378c56640ad822a111406d80ad017606dca1840bb822a036c05680f10d9e33942e686bb0176155c96483710b0634746238b3f1042035a078c6cf0b4616cc37295028177036c0568339022a2fcc0338b370175036e08a835127b502ee0fa804d26ea02ea06bc78303a502b687f81150d9e019c2e680db015a035c1ac83971dd5036e9f0811501e24d7c1ac934f036620840938e1928ca222c06d40f1a1fe019c2e680ad815a519c445854f01b7019c2e683ef188e2c6c3c18a77188a30e49d98c4c809b529402683d31899013699194a5194d011e38280f0807300e46708115008e03c201ccce101e21b3c2ab8879166e540c19c8c470436042c01c80db009a041403394391596181417981f101da01c494485e516c904160788ce101b6013459b855704361b3ca81887900ce2cd4536840303e204147e985390bca2c7470981510305036e59b80db00ce155c59b821b0e0a2f4c1078403206614e45dc83e9029a2eaa09ac403041e0b4c806410b988e338407882e72a4200e436785571ace259c59b821b10f20ce4033810b0a7204d458e8c390806083c0a6c4ad2061042e3678b372a06181443c855712ce086c19c8067026a100c819806708060ce41078b1d13e204840e68f190fe205443cf810b04460c4209ac067166a294463488a3024222f2085ce490dca3932078cb371672042c5eb835101e232a2085c13518da155c08541478c2e12e2085c10b16724fdc3028ca90d96083c1a08acf03460484a768a52826b2ce408a8ca3133e1b3c35d806711163b3c19c8bd7298e1814654821b0d96083c1a08acf1686322462384030b064b240d1811d0732217c73390c71c2649ec38584cf167904562e683308217049c19d8b3881b71c1457b406780ce036a07fc67505b21a42071cab318d6) (q (ReplayFast.packedGroup 6 0x2ce471909d07aa32dc65281591ce64d8452c8b8b0242059c78d8cd51f15029e36786d500ee004400b90f32c0201e42c28b57014e1a94870840309e243b414681211e3605540598fb9210a42741ea8aac80f31b3c36a88e322ca004436b80791661029e29c9494800f029c06584f10b0a1b5c04380070d9e0334b0090f3002e004436a85b125aa19ac0ff845703e5033636b8087000e1b3c06581930dee513a065c6d7010e001c00b86cf0022027c47186d522ca01dc3609099019602265a080891925029e36786d50dae01dc471808722ca001c008809f0d82005c05383d50197182c8b882f3088220bc59840a79682324c6528be105e6009429c8a5929d24e9a043c03b0349001e00186cf0022001c65e85bd0d9e000c47186d50022459436b8b4d28761e54043945915b9021e0019521014d001e0038087019a3e1436786d511c6459400886d701962cec539952109e20a341b88b0714f2425c57640cb8b7a1b0406540cd8dae1b3c2208adb09e2084a043c6cf010e1b5c220800715b6548453a80110d82008c10781a2810f1b3c47186d522ca004436b86c10b7a021c065c2f3109a20ac67b408791c62cec0438b18800f238c36786d522ca004436b86c10422110459d865b010e2c647c291270d9e00442de86d70c220dbc4fd800715d9021e32d85bd1b8220dc416870505ea2c041c18aec80ef1b3c36b80cb000601dc0438011164e320c0b68abc810f032c001808680ef032c0018077010f00eca8340778196548400188e30dae1b5436786ad002245946378b271906291406680751886013403b839f16fa32040748795010e50d2066c6cf0196000ca5e40cb91c61b3c36b86d5015200448b28b2712ba31da054c03b0115027e2dc85bd1969021e0f58e3c80ef0e0c109404b86a6034201dd36300ee012c36d80bb11c6000c90980752a42160c01d81fb070621cc1c58387010e07e4aa98055015207ac4b18629013e0f2c23c40a983d61af42f18ee322560fc40b795df29221b040a28ab5013f04b40d9408787721af42e092451eea412c0b7814e80b31b542cf852c80ab1e0c87e959e809703342e88077009606e41c38077013e1ad4359805511c6033430880a9009604a409683831e260ffc35e86db03ba18a4ae1800320da18d41e488c302360d24370805910b628e43f482b680b3021c55b918b01ee032a02ac0cd0b0a01dc066861111c602a40258129013e05d478885b511c601dc0668611009604a46998109013e05d42ef86b51e7a442c35e815502a60784ae1866e809702a403b80cd0c22027c35e805500320164277804a80ab01dc066809f0d7a238c4db81fd07d6015488140a9870e0e0c03b80a90006480a054c0cd00ee02a447186bd013e03642e889b681b301dc2e08003019a1b6c06c40a9819a01dc00185c10db602a406cc6351d3d02a603b85c1013e1af447180d300ee170406c905300061b6c26a893f0151036603b85c1013e1af495186b8819b027c03b86bd11c608141c18387019a17048298e871556445489a8eba819b03342a992e9019b01dc00188e307060e1c10281eb01fa032406c889f26c6033207ec383070e01dc001820503d6027c35e88e3133226dc06683770b0e1a8a066d37d0199039607e80e481a74a844db81852a61027e1c181c500ee027c10281eb00061b5c36a86c10d5e238c0ee80d3003e00840e18db91d760332069c077013e081435688e301a645ac8dd8200837f160c2a985ad25c1034e0e286d700ee027c10281eb00061b5436088e312ce033609687010ade06fc06680d3067e035c59241bf825a0ffc0df8f2f1cf907167aa8076838701dc04f820507124ca20d9c1b30dc106e636d80bb0bd1033619f89f8813f16148b6407780ee238c9aa809f0b2e464c2d0838312b5027e03b935511c60d242ec838b07120e0c4dd9193013a3b9a03bc38300ee0e1c30e80cd06ea027c74d81b922461a0a0dcc349019a027c1ba8e9b070e187436d81c52c021c0452b8b0318e9027e03b83870c3a033436d81c52c02448c04f83490371027e2f9868280ef1b6c0e29601019a0dd421b82c100ee19ec0648387094e027c74d81c307561be419c8017026249ecb2e95df28aa077a0e1c6db2c02005c1a483a70385027e16081c500ee19ec1c384a70db6580421b801702f6027c87e8349108214dc0dc40778716033433b807702f6027c4c388e4813f1b6c0e29601019a0dd41d58339070e1bf459181b880ef19dc066838b06ea0b044718e9b038e239406e823f25f6027c1c386f90c9601dc24194552c8e577a0e3c3751a3906e60bd81eb037107164f280cd870607141c3843703ba03341a4944f0bb107161a483870c3a005c47186db0e021e5c52b8ca315aa0bcc1c18b8922c232445a1811318e9070e0028d008373506c0d9c85b0e02457c0f1414fa3da259201bc5c30b82563459e8037053a17b2073d15f0fe9021e043814f134903860d98c8d01c2092459b8557165a039c6b38c4881c300440708ef0836703845e480030e0a3252070cce101c1069e090937881c3038464681f500220384646861d00f6216c8af8127034d03860708010834f468c1be8b8081c31c040018c9481171c0c034c0e12c862cdc5de81a701c22f045cb808b174e12b40d68bc3177a2bcc367821b041e0344a8186e526a206b45e18bbd172e) (ReplayFast.packedGroup 6 0x5c00182dd00f2492a000c07719c201dc00b800305ba1c1447180610d9e243423c807d172a021c577821b2a061b2c0b6820f073e000453f8ba10dca53b41048a0f012e018e0318068812f160c06d4087966e01da03ec077002e000c16e870503a201dc00b80030b0a0b7438288e300c21b3c23c86bb062605b4107821b2a0629fc00086e529da4b245078b4f07d2044c034407999c201de08781071c1e041c23c82dd00ee28c403c8aa312ce302c00b88e31842044c5b6836f06fa3e145898bfd011e02c203cc07907062db203cc077146211e400b88e3242630842c190970242302a03bcf55002d014e1bc838112790106020805306f2451404b8077010e3ad409385871e6201e436d8007002e01f431b809b21da0fbc2c391df1e62005c09382ff0261026e2c391df1e62005c0038d810d2e055c1f78cdb1ae6107417f8d76812f00ec020807900a6025c2c390eb1e621b6c3168d7c812f161c7989604810f14dc5ee812c80fb161c798800700fa35a487683ef071e161c8ef839706f2238c9cb82ff0f06041203ec5871e6218da03bc38f072e238c04b894c80a71c0403c80530076238c060405380a653d4020405380fa021c471800700ee1c04054805301361af42e080d300f200ec36d8abb26fa02f460183c90e31026e0548079007601f404d8c2480a701e401d807d00a601f404388e3000e1af42e080d323d501de03e8079015201dc380809b80761b6c55d8ccd01421c0c5478aff1766528c7b2825280ef0104048807900ed024635e950480fb0e3c03e408b8632157a03ec701007601e403e808b00f6216c8af812701960812045c04129ea01e401d86db029201f4471807926fa00ec03d885b22be21640938041000e469c08e80a301161c0c18b80d4811751bc35e894d0b8209a404e82fd2326345c0cd407d807601ec42d8eb5024e2f7c03cc04111c600ec001807d00f6218441c808b0e0601e4482838f133623c449188b512224dec48e40798076001c020807d00f6216c045870300d2218c3f788592292218441c8395072e3ad467280030b0e238c36d94f5232603740c184d90b1e138c272805b00f20474048809b0abe058c0cd80f70d2619645ed90e516a22a049c18bb0813700eca38409182e60dcc6948bd081170e541cb800719ca000c2c3837902320cd468e813301ba3ae404d89f680fb1b6c044808680f30e3c9a7895101ee1bc49cb405b91c6022433240418076022c03e800300f201ec42d8eb50692016c01d80410e06286466289d0808301042e8807d00f23ad41a48183160501f6059807980f2009c04383490076238c3818c25035a2be450c8bd1149204841a6937880f30d2401d88e30db6000c70787010e062bfc614950717ae048429f937880830d24020838f0076238c03c80a900fa000c057407d804e05ec0f58703014d01e6043803b11c6292433c95070e021c0c57f8c29034e2f5a020c17b00b6238c01d80cd22460b049948079019e010475a802701223092020c0cd00b601e406785fb0b3e05ec0f5803b11c6001c03e879f10ca01eca0d918d0a6e06ec020910720a5033e01d808700f6216ca838c2901ce2d6203cc0cd2246292403c8086819b05ec02d88e3019a000c0ff40cd8076033475a80af8db602bca8340cd8076033442d9513283503360bd81eb22be01f2065c1eb00fb468c5ac405b80fa016c059c07b10b6457c093803b0db6541c61487f5071e052203ec00300fa24144c3817a80fb016c1ca800719ca0cb41cb88e310420374349807d00f305ec0f5807b10b6457c75a812700760e3c37e85b30a6e1c0c03491a3160627f202dc007010e016c9af866d025e1bfa02dc02700b601de01d8c2480b700ec04380031b8e1b6c1a987010e062bfc0688be4800f001c03b88e30dae1b5436786c10d4a01e401d805b0166000c06590e706be03340f591eb017a0f24067885b0fd2030c38080c0819f1b843808aba819b189457f833f019d032e36786d50dae238c03b8079007602cc00180ae81671a9402d8079007601dc47186d70daa02cc87680270282032c29d870317a22be40d38a188197009cb2940b380b601e401d86d70daa02ccb2980790dae016c059870300762a244ed8af881670d24050405b80b601e403b86d70daa1a94065833502f607ac05940cb80b601e401d80770dae1b54381860901671c0c01d80a701662bc457a893315f502ce381833f05e65044437879d175e281407040a78076238c5d68bd115f250443ce87ef10da005a029cc250e021c0c5478aff00a619345f2405b80f200ec03b88e30d9e1b5c36a86c10d4a000c10281eb01665414065870116b2029c2e78abb09c6016c79740cb80f200ec00186d52a2502ce03c8003007601dc47186cf0dae1b54057cc290e021c0ca898aff02422aec9bc8bd6814f1fc43cf941115fd01e636780a7000e01e400186ad0c6a3dd437c864e814f161403c8f85000e000c36786ad21ea18d405780a70ca21bdc2d840a7851246ea03cc6cf000e01e4044c66d01761a3a03cc0790d9e004403b86d70daa005c87996010806029c84c83ef225e42743f6932b0396208c85a902d27ba17e404440a780f21b3c00880170806580487980770daa1a942c28b57014e02cc00984350b0a1b540038b5708ce1a941cd8e7326c234cc1348fb11e360fd491580571d8d)))) (q (q (ReplayFast.packedGroup 6 0x38432d85510b06238c2d780090b1e3704462883709761a843cc8be91ccd00660738003179a00545e5803b142a03740348019023a038459580fc80772f2c0738003179a2baca778a8516ee2d5200ac015142a03744b38068802b011c01d8b55008e2bac54280e705ea07c48d1879d0fde238c00a8c7301c22bac5428003179a24642f28ed502da253457a401580062f3400080e10c1e2a140f885c1137a02f403484d90792138c17385ff002a03b2023c0f3142a039ca7680e501ce1b3c0798047142a170447194ef019e44d48b5820081cb039c0798047142a587410a85c120a6519447180e4808f011c07380bd142a51cca7688e329de44d482540f381e6011e07380e100062f3448c86d315ea05b454288e3008d03ce06e806881cf259c0208bce80f72f1c0fa804d01c2039c5e7886f05e62bd403d885b103e13ea073c0db01c22f1c07380690aa203cc08e8da90976257407ec6d315e903ce5e3815f03ea013467680e081cf038425f895d166e2bd206ec12109ba01044718bcf0012044c5aa80dd06221e6c3ce877b0fde4554ac7853727ee181400080e1166e10cca8f8af481bb07ac471800903ea07c45e38a85000608dc016838f179a03845e58ba9073e2bd206dc8e30011005e00b8f4a81b3005c07940d5802e43aa069c0170859033e00b89b6819b005c0cf40cb802e2542060c017227d02ce00b81e6815f005c39c40a9802e39ca053c0170669028e00b90e08143005caf4409d802e580a04bc01724c1025600b933c810f005c1dd4081802e447a03fc0170de901be00b92c880cf0bec0374063806a00bc1ae405b8cda1bfa013c01721d9002601394f30011009e004802714ca0102013c01700c602045c382f500b6329456881f7004e313c03383d300fe06a4a6288df161232b203fc027189e016c65283d3170e00246578619095a3de446f808d00fe2b7a040c00900d7005ca824063866a002202dc003195e01ac7aa80088077005c8734027804e29940044027800e00242c689a3004e32bc01ccce5289e56b402d81bc804f005c004870521d22f62004c03b004e002401c8080808f154c04b403f895a000201cc009008e00e2004c0030cfa00e402680270012329459b8557012a0bcc64f820f0d96019c43e86cf04364fdc6728617028e06dc2098ac9007e2fcc2018ca1206616f4301882b1062213438d85008013019c00489670c42009c52a804d032a31ba01cc02700762f6459b8af70072000c5e8819917a500e601d802717b22cdc57b8a17009a2f4c365820f00722d0c031402780820d24043802700f63ad442d8fdd02f607ac8af881f27e60c2408e869f0256384a04bc209012d025659980031671021e381803b17a2000c98b402d802e00b201dc38712ce00ec0438ce1012a329452a8c6f0cfa450c0d4817707aa019a04acce1010e2cec52a803b012a2b44a2c80b10f3a023404787ef189e000404e8c6f024207342e88c8a813b1624abe409599c2021c03a8c4f00ce2cec52a81a90be631bc1e8922526c64592043c701007501161ea8000807700ec0228ce1194a338459d819900210116670803b000632ba01fcc850006322200fc9670081005e000803f002e007c35e86bb0d26011404a96552c0235cc2158d7e808b005c00f8693000200fc35e86bb2caa58046bb841f1afd00fe35e86bb007e011476f96011b01011600b801f0d2500fe76f8017003e1a4401f86bd0d76055c8d4960114f235a200bc03f003e1bc402280170f060a7a022d647007d005e01f804502ae005cb148d40808b01140434095807e1af435f9630810f1bbc04380951abe4bc42d84095807e00046b186ef0d7a1afc20b8d5d07de01441fa85b1076e362c24240879ac6359404a80871abd02569038d5d08560002043cd63083e000203cc0411c7501860208c66808b007c37883ab00f100fe00f803f1dbe1a5201fc03f0d7a1aec02280610d7a1aec1218229010d011600f86bd007e1aec6a580450c6e356a030cccb008a0182043c6371aa5005e35e86bb0d7e005a01fc01f0d7a1bc435d86bf0c5e58049a5803f1a8a0a5c00b403f803e1af437881d7007d01f6211800080c318dc66d4045803e08c41158cce807f2fe40ff401f8142007c01f964d0d7a1aec99586331aee336c3c190fd0139007e01f80012c9a1af435d86330a2a336c6c280f924fa43ec6b9801f00420b542088d531aee17f420c80111b020d240ab8d68807f593401f840d0dde01140518ddc808b018476f964d007e103403e86bd0d761afc1f780452c0204cc55440459af635fc0228d7280c33b7cb26803f081a1af435d86bf08ce0fbc03081332c024822030c6bf0d76000476f80710d7a119c1f781ff00c20234664866b069205ec04386ef0de253ac946403f80fa000435e86bb0d7e029c6ba8d6d08760fbc6bb84670c6e19f4099868d03fe35e469d8061092600fc04a40a780021af435d86bf084610a46bf8637026607fc00b8d3e814738d424040619dbe00040518d7f19f21e0cb2e8cdb1c6a0182051c0010d7a1aec08583ff0cd6339c69f878329f501f676f826d01421afc020807c81431af435d8514813b000437786bd0d7e35fc66d84171ae60fbc21a87fb00a2255204dc0412131021e6b48d630876334203ec6bd0d761b7203cc6bb14f101862178d72802f010433540018002) (q (ReplayFast.packedGroup 6 0x2832024c01f149d011e00f8a448047007c0238beb0046259c02483831721011e1a2804f071e007c1a2804714c22d2c0288c8114ea228c3ce87ef11c600248aa958f0a6e4c6c00f8003005e0f5c6b38c5a80a3007c5a58345009e238c5a185830012326c2608705197a000c037802f15b6481404f8010809f007c5c889670093007c4718009008e29840898c80808f007c024804717d6184405388e300d6013c3e8889f02e2050a027c01f11c601240238beb000632f40538adb00d603144dd808d070e02c45a54047803e011c024c01f0092013c62d858711c62724a2795ad0b4219940de404f803e01ac5c8804d014e2b6c01781f723461e743f794f514ca326c640947f0001012600f8cbd0e0a02a45f5404780064c6a020c2590ce2171a01dc627000100d61e880008067161c04040318a720002017c031155a238c004803514b2259c01d8b8b005e0e3c5a0402f806a29640188be111c60024556896700762e2c0178ad7006631dc62988a30f361e3432b820c807306fc8f3403594ca01ac00388e3006600c40ac8cb719ca029c84c83ef016646f41038be308c24122019c9af0b0a00cc5328007007200c48cc403394b200c44718009155a3f7401d8b8b18ee04842c285b50a6e0e3c0554031806200cc52c858d06ee01fa019c0310b0a00cc8ef8c9280670e0c5c588e30012059c17a804115ae259c63b8121000214e40e680d70fce1fc43d3876304e64aba018c38718a6010456b803314b2023c0188035196d01060178b8b11c602a40048a59009a259c01dc11318ed00d60588b40806300d41c38b4100622b5c01d80a5192500ee179804d28061e543d086cd0342004201ac031196a00ec649838317162f8c0198a59009a00d40084033873600ca01ac6c90b7a0bd456b89ab0cae500c49b811701c61e6c3ca82c5059a19840b281670f1a20e4a3d811504fe190c26187cf011e1122018c38307b232d4040803b0c72011c020819d2aa6030401880352359011e2c180068083010431980fe8083238c4d7917b0082296416f8375053600041c38b8b00123c4c0b3838b127a021406480f5237a551c06681c080830b7c1c5805280770e6c1c18b8b00662964471800902ce0bd44718009070e2d0400886cb0b7a46943d5882d168612fc63b403381522f82017c371135e0e0c5568159196e238c68d80a7001231dc52c8121071e04bc5a08b2326f100ae1b780a2805304844da401b8082320a00cc585010100362ab800c801f015c00b400d803600cc01a8029005e1bac010805921fe4f3c00c80f11a62238ca79817d0d9e021c17893f70c0a0ce400789671ace34cc47480b500e249f409e8001001a000c0158197008e00ec4e889e1026a277201dc0ed14b6051c50f402b89ee07a4444401b8052006487f935129e603c44b38d6707e2014401d4019805616cc00c801a80571b3c015936305fd00ae02a802b00ba013a015c5b3009200ac2d090ff01e206f407c93d880bb003c9e7805d0c1207c438281ee80bb359c2da85870b0616cc2c7859f11c601749e7800f270243fc02a8009000617ac0a885b700ca2cdc0b181f10632022c40387eb03021c1456294bb14e10176007805511c6002451c807b09ce000c05e81f100b901ee02a804e8093003c2da85871ace4e0487f80f100aa582c0a8804900ca02dc273804f809e0002032c3e30001012647185b50b0616cc2cf84db1ace43fc078960b0b1e161c379800f27020154000815107c60124273804f83b6013c7f584191fe5013e20f842b1fd101264718a3921fe4fdc000800f00e201543028339279e00243678003017a17ac35a85c5012a552c03d804900ba2cdc027804705f203aa02ec9df13aa27848a689dc80ab4fdc00786cf254245ac0ff85e5005216cc00d859f1c620272027c04f05960b3c50f404f8dc6273a007c00f0aae00a62d980198b3e311a007c00f0032155c9fb801b00ba179448080288093281c5008a0b229a2822014cd670b6a160c1fb401b85ae0002007c0190aae43fc9fb8605279e09b447186cf026e013c6b385b50b6603c42c385830b3e353c0678203000617842f282ff000243f48c1805502ea2cdc0a580c701be025c1aa911301b21bf40bc8ab9003601ec032800f0052107c2158fa71e8a3dfc75f816b1b8500a68ad804921463b048308f831e9242c423581af0051012620b86011d8a3ebc4a481ab0e21003e03d8049001e073c838915714b501260328f81215a42847d48f47035e0ab424c814c801f106402484e11f12003c7d6407b80f6400a04bd3cf073101ee03d9029083240c203dc41f08564092023c9eb13f212b40d8401b83b204fc4f5820f146900662ab8019003603e406285b3288e167c623803b800216d42c18d6705ae44ac7718d3102b5006e00c82b30d9e155c9e790ff27ee0bb4078800319ca06dc22288211f920bfc000801b21f60b5a00cc0190c92454200cc55721fe4544379829701e2006443a85a10b6500662ab91510b0a160c2c38d4f0132006401d815a803316cc2cf90ff1a9e1b3c671810d003100ee2d9859f21fe1b3c73a80198002025c069400d9ace00342da4015809a01ec01d806900322ea40738003179a00545e5817911c603740048a150002111ca76862707a22a1417385ff03e2417483785e51fa900ee00c8ba9002a2f2c0738003179a) (ReplayFast.packedGroup 6 0x7ac084805f061e565c3ca80cf02761c4a00bcf211e52156c770400f803e0044026800119dd00263e38010800b021c02c8ae1018100064b38ce100020024002801902420292002c0010006259c0548ce101c603cc167812103e20014058800f050100164b38ce10012000409080a50b0a00142a68061000602a407180f3059e14dc01d808d031a062c00b85b10b1e0074403913d01b500760f887990ef21fdc02d806300fa4fa200bc1f100763ed47c88da322050026000800312ce02a467080e3001203cc0478121015a02c4007c78b01da1e641be805700a90026000896719c2013409080db070601540b3919f0152259c6708001070e03b400180e303d607d400f86350135000606d80a919c2259c0238123023e031c002854d0a6e000c071803b0012022c00c80f3059e07c4015804f00ae02643cd879d00021dec3c687ef00ee0a0413c80c303aa024c06f81390e510026071803b08ce00fc0208010800b259c0548ce10006038c01d804d023a00240238123000a0d2c07680ef0b6a1614045803f006a0e0c0278079003e03c400e80af0b0a0e9c1368007001e07ac0fd9435233e005c3cd81691f3a1f5c7e1847681e3011c0458035009e01e400f803f009a0b0c1678085001e07aca1a879b0f2a1f5c3d384770e1e4872007c00720da003c32440ef823a259c0548ce1009a000c071803b001200141a58375003b03d4008400599c218d40024009809a0474004815d02c21e0c28d8111036a582c2da400999c2000c31a80a912ce33841a580ed00120134077801d242602bc09094350f2a1e9c1c18a4d00a900761a580a912ce3384076800301c603cc6b3801d016103be054896719c20d2c07680090006038c0f5809b03e203ca04dcdcf0046259c00c9213015e0484052839f002100264b380a919c2000c071803b009a047400f8637000a0d2c0fa8008800b00140b040098006259c0548ce101c6007c31b803b009a03b400481ff0032026c17995008013259c0548ce10006038c01d811d1f26061c0c68f691d4e1e0c0ad81b502224bccb0595eb001224a2039cf251e061a14795400180e60002075c6170001037e1e6800081a7186400040cb8ab205fa059c5590f4900262cc8008815f15ec0044099809a03ba044c04d1d25020e0268b7680f301344534077809a091a031c04d04950086010806280b70134a014057809a5502020c0f100ed0076136801c80730134288402f88360002014c2f505e6015a012c4030001000e47180410006359c05189050b0a154c0038ce52b5a0c540de80f727b2513a001c967007200340018097004a0e0c0324025801a00e405280250116238c00480fd022500960068039000602a404b4003801a000c00f8039004a02740fb804100460e6c10c8029011601ac07d806480530034052802301a65112012c00d0006007c02080230b7600e44718009005e029c2228219012e022c014859f0132016c0528113004a01941c7809e80b70034222803909ba01e2014c0a711c600342228039011600bc10c8009020201940b3802918f20292020c00d011100e6471800d08ce259c0038ce5008219b401c8aa70b8e00bc1c180a08083259c003800d0006007c47180090046111c02d80df00821bfc2c7855d100e206c0008e990021010600688e30012008c2238003003e19649f880410021016e00680230006007c8918001022a004432c860b1c65010641b881b020900e6233803900821ab400393c11a3500e63368a4908ce238c00180cb0072001c02d80b3064e0e441b28261043a02bc0088a7903fe03ac1a98fe68073119c4718d1b0072016c4a780b28073119c471866d154e00e2020c8e306b20cb47758ce5008101e64b380a4807b043c04180010b9a238c52491231686174400480230cb2004403c860b07f238cc05294c3154214dc5ee803c8107020c524810f800217345a188e3021a0024008960107aa4f7441287ef0186563c29b8bdd021e038a041c11501061744083408380022d0c08683d52246196447180090046111c86d80830c3214dc5ee810a822b008c0f580010b9a238c8918b4300121964008860b022a174403c83f903ee027208ac0010022182c891865911c600245a186d50b3e008c2e68f05014e040405181251c5a01e41f79321216609343468296821f1c1406b410d80d21c1400d410b91c6002425f8abb01c6021c602922502920e3c0294107812a1c1404b41059d320002080c1010d2a000c319410180060dc41c981011a3a2082080cce51a36001a017c00306ad007e00f802e8107007c04140ff803e064207ec01f031103e600f82e881eb007c10540bf803e02fa00ec01f003903ce00f8a5e807b007c01e40f1803e0402076c01f160d004600f801081d7007c33540e7803e087a072c01f2b0d038e00f919681c3007c21e40df803e459206ec01f2275036600f828c81af007c66340d3803e53e2067c01f29c9033600f9110818f007c45240c5803e2732060c01f193902de00f8b84816b007c5ad40ab803e2fb2052c01f1885027e00f8b18813b007c5574099803e312a04bc01f1769025600f8c5c8117007c51b4087803e298a042c01f13c501ee00f8b0080e3007c56e406f803e2a42032c01f16e1017600f8a7c80b3007c5c94057803e2bb202ac01f16f9014e00f8b4c80a3007c510404f803e))) (q (ReplayFast.packedGroup 6 0x2600091a70f3a1fbc25e804a800700241368003002a006c00c80048013002400a800301c601c402681f106221e743f78009002a000c071801b01b6003c8aa8031018100563828009000601a402880d701b6003c25f801d002a007c0729154803f036c25f80050fe21fbc3cf885100f6049c3fa8311029200b401040158d3e00c427287f10f3e29e41854009800a01ac0018149003e00540938003004a468c3cd879d10721fbc08689310e0a009c06d94f500de039406183c9008600240114025803e029c382802183e201ba00fc003000a01ac02c8027000601c400d8005018a005409382f5003e468c3ca879d29ea1e9c3f780c1006244b41e480432ad6008a00fc00303e201c200ac06b00c2000c00280150036008400f802700a602ac038803d284a036c00e879d097e00c402288ba8043014c55d800500522bac03880db29ea007401886cd1d5a047401081eb2346467c3cd81630f1a066c04680dd0501008625f80210fce030c1e485eb017a16dc785802280431e9ca3d956b243a57842db8023049a058c2f593eb24510056001810d000a0184382802729ea01ec03780e5004a29e4002807b29ea005436680db097e009c037802900560f2401081eb23461e54a3d85b70176179a010c5eb017a16dc0118021109500ae27187f10f3e015a012c01f009a034c02281e48033000c2c280810146036c55d80d902260332009c055006e4552008c04d234600dc188400f8ba20012005c1130091001e0158005800600140058b43000e01048ef400780060014005859f012a036c00380010066464c0388087149a4ae46c1400b8006001404a80db000e0bd406084c1002201c400980870016023c0b38b0b0002063c011875901d2003a009c003000a009404a40118066029c005c00500062aec06d84c1000e0bd40438167212e038c2a985830b5e163c8a740058006004c00280130016001c01180110032007a008c003020e54840118011000e036c2238f35107a1ec43828a4d00a1006630d80888027002c00980190046020c0034013809a003c00580230026001c00091a70f36008641c80088027000406d80070006027402f91a7088e1e6c3ca909710724524042863d0d3a53a42ae400b809a002c009802f01b2001c17a801101b6000c01a81130072007ca37894d0192043406d800706aa000c01090f500da411201ac00705ea0d4c0088039003e371c06880e6805f000c03f8d1b0075004e019800b8016001c00091a70f2a004400783871eaa1e9c06d80070006293407a400b8016001c17a83550006004c083870500be01bc017860501ba016c3cd8717007e1a2a017c5c101b6373c922905329e21082009c0030025002e003835500060dec0098003005e40da003c007006a002c001810700160274001809506fa027c0b680108017018c0058003009e01c40f8806b010e221c3c587990622259c071404f8e0a013c1c1806e809f07c4027406380060e0c06e404f802205b4382800b009e1e6c1888001071e01ea027c00310461e346f180ad003e024407a837d00a100d6003806500ba07c40018059059e03fc0a480db00020c443cd878d015a0a04027808d0b0e0e2cafb8c2b0165001e001806700c6001c019c0030009001e1ce80db000601ac1c78371004601fc0398447021a00cc03a879d107601dc32c8007100e1fac01a4077888e18f434f800b061501d60358003071e0dc403f803300e604343f78035806a563a019c00301c600cc0764007800e448c37f80cf28f101ce00180950066027a033c00300ce0dc41c1839d007601fa033c00300c70014030c003029100ce2c28032804b036c0128a650035009603580590b0e018c03082f500ce156c2da80350a6e153406080110d9200948a04067897e01642af858f0b5e14dc2a680c1006a44b41ad87e680c701ac02c8587100e1e6406a805700e10186a74925880bf004438284670cb20d5432d802312ca56cc02f80610dae1bfc2b480a080c301bc0b6807a80bf196432d80232b6609344b284432246036c1c38f5501ea119c0b38681255e1eb43d787d7101611cc2b184c1017d012e01884e4806702bc1798033003e00bc0258023012e01a422384bf002216f49428f348067041c057810d097e161c1eb87050066035c01180d3294d012e38280418b0e0254043801b1576038c0579097097e05241c78053006a489201dc033005e007c2c38705003603840854033805e007c2c380970b06035c0818068805f160c01780330b82161c003817500a2035c04b80b5007647c4468806e8077170403392b72ba200ec03d4033805e170401981490e0a019c95b80532ba200ee0258010806f013c0908054806717042c38583000e05d48f88705012a021c07188d100e100be53c80af0b06161c01780330e0a0142019c0af0b0602e4086402f810e02e400d401d81f2005200cc70500dd005e9b180ce800b004431a80eb001e01d41ba80330002036c68d8007003200141c186ff0716032c00b84a3260a01b2002c01901b600cc000859f0b4616841c18375000a23941c38842800b163c1d583390dfa01cc0024019801e0dd468d80072426563403a803302ea3cf42e080190b3e16ac766802f0706178c50e4019801e00cc1ba8d1b000e05d42e085b701b6563403a8001070e0e0c37f884300520e2450e80370cf6) (q (ReplayFast.packedGroup 1 0x1fc43cf801900ba07c40084001809a000400a8003001e036c004800a800300540018047000a000406d8017289e163c54d40198066000a00ac0a90005) (ReplayFast.packedGroup 0 0x344b380db00060054003800100aa003c05b80310026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38219 : (runProg 6 (evenMask 217) (s38219,get4 s38219 0) p38219).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h26 h64 h76 h80 h84 h90 h95 h100 h104 h112 h115 h118 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u31 := (R u95 Z1553 95)
  have u48 := (R u112 Z2454 112)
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
  have good : Claims4 f s38219 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3729,Z7564,(R u1 Z3 1)⟩,⟨(R Z913 u84 84),Z4968,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1771,(R Z5664 u100 100),Z1771,Z1771⟩,⟨Z2635,Z6806,Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4070,(R Z7749 u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5236,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5784,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u64 Z2886 64),Z6918,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4408,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z5441,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2193,Z6114,Z2193,Z2193⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7123 u104 104),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z650,Z4580,Z650,Z650⟩,⟨(R u95 Z1582 95),(R Z5554 u115 115),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R u126 Z2384 126),Z6694,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3521,(R Z7372 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3778,Z7595,(R u65 Z23 65)⟩,⟨(R u20 Z972 20),Z4989,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1824,(R Z5685 u100 100),Z1824,Z1824⟩,⟨(R u20 Z2682 20),Z6829,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z290,Z4111,(R Z7803 u104 104),Z290⟩,⟨Z1129,(R Z5255 u100 100),Z1129,Z1129⟩,⟨(R u71 Z2018 71),Z5824,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),Z6946,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u26 Z459 26),Z4447,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u95 Z1372 95),(R Z5468 u115 115),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2228,(R Z6274 u104 104),Z2228,Z2228⟩,⟨Z3352,Z7161,Z3352,Z3352⟩⟩,⟨⟨(R Z702 u80 80),Z4643,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u64 Z1626 64),(R Z5594 u100 100),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u127 (R u112 Z2435 112) 127),Z6729,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3572,(R (R Z7439 u80 80) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,Z7633,(R u1 Z39 1)⟩,⟨(R u20 Z988 20),Z5017,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1842,Z5714,Z1842,Z1842⟩,⟨(R (R Z2743 u54 54) u61 61),Z6861,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),Z4231,(R Z7824 u104 104),(R u71 Z318 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5279,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u57 Z2095 57),Z5958,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3018,Z7012,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z529 76),(R Z4475 u100 100),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u20 Z1399 20),Z5497,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6386,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3413,Z7249,Z3413,Z3413⟩⟩,⟨⟨Z761,Z4712,Z761,Z761⟩,⟨(R u65 Z1701 65),Z5614,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2538 121),Z6751,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3644,Z7495,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3862,Z7708,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1067,Z5052,Z1067,Z1067⟩,⟨Z1921,Z5755,Z1921,Z1921⟩,⟨Z2837,Z6885,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z335 7),Z4347,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1224,(R Z5419 u100 100),Z1224,Z1224⟩,⟨Z2151,Z6034,Z2151,Z2151⟩,⟨(R Z3095 u58 58),Z7066,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z4508 u100 100),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u95 Z1475 95),(R Z5523 u100 100),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6546,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3456,(R Z7303 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z851 65),Z4934,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,Z5641,Z1743,Z1743⟩,⟨Z2590,(R Z6782 u80 80),Z2590,Z2590⟩,⟨Z3692,(R Z7526 u104 104),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3738,Z7571,(R u1 Z7 1)⟩,⟨Z917,Z4975,Z917,Z917⟩,⟨Z1790,(R Z5669 u100 100),Z1790,Z1790⟩,⟨Z2668,Z6811,Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4076 u100 100),(R Z7754 u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1107,Z5241,Z1107,Z1107⟩,⟨(R (R Z1976 u104 104) u118 118),Z5793,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u64 Z2898 64),Z6922,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4416,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u26 Z1310 26) u30 30) u58 58),(R Z5446 u100 100),(R (R (R u26 Z1310 26) u30 30) u58 58),(R (R (R u26 Z1310 26) u30 30) u58 58)⟩,⟨Z2204,Z6138,Z2204,Z2204⟩,⟨Z3318,Z7131,Z3318,Z3318⟩⟩,⟨⟨Z654,(R Z4602 u115 115),Z654,Z654⟩,⟨(R u127 (R u95 Z1588 95) 127),Z5574,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R u126 Z2391 126),Z6715,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3527,(R Z7378 u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3784,(R Z7607 u104 104),(R u65 Z27 65)⟩,⟨(R u20 Z976 20),(R Z4994 u100 100),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1828,(R Z5696 u100 100),Z1828,Z1828⟩,⟨(R u20 Z2686 20),(R Z6834 u104 104),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z294,Z4115,(R Z7809 u104 104),Z294⟩,⟨(R u7 Z1141 7),(R Z5263 u115 115),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),(R Z5829 u115 115),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2952 121),Z6961,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4454,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1376,Z5473,Z1376,Z1376⟩,⟨Z2235,(R Z6310 u80 80),Z2235,Z2235⟩,⟨Z3372,Z7170,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z707 7),Z4684,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1643,Z5599,Z1643,Z1643⟩,⟨(R u127 Z2444 127),(R Z6733 u80 80),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3591,(R (R Z7463 u80 80) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,Z7661,(R u1 Z44 1)⟩,⟨(R u20 Z994 20),Z5023,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1893,(R Z5720 u115 115),Z1893,Z1893⟩,⟨Z2758,Z6865,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z322 71),Z4243,Z7832,(R u71 Z322 71)⟩,⟨Z1191,Z5286,Z1191,Z1191⟩,⟨(R u121 Z2112 121),Z5974,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3032 57),Z7023,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4480 u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u26 (R u20 Z1409 20) 26),Z5503,(R u26 (R u20 Z1409 20) 26),(R u26 (R u20 Z1409 20) 26)⟩,⟨(R u76 Z2272 76),Z6402,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3425,Z7268,Z3425,Z3425⟩⟩,⟨⟨(R Z782 u48 48),Z4716,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1712,(R Z5620 u115 115),Z1712,Z1712⟩,⟨(R u121 Z2551 121),Z6757,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3651,Z7499,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3868,Z7716,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1074,Z5212,Z1074,Z1074⟩,⟨Z1925,(R Z5763 u115 115),Z1925,Z1925⟩,⟨(R Z2850 u63 63),Z6889,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4360,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1231 u84 84),Z5427,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6050,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3119 u128 128),(R Z7074 u80 80),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z615,Z4544,Z615,Z615⟩,⟨(R u95 Z1487 95),(R Z5528 u100 100),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2332,Z6562,Z2332,Z2332⟩,⟨Z3471,Z7318,Z3471,Z3471⟩⟩,⟨⟨Z859,(R Z4954 u100 100),Z859,Z859⟩,⟨Z1756,Z5647,Z1756,Z1756⟩,⟨(R Z2608 u118 118),(R (R Z6788 u80 80) u104 104),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3708,Z7539,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3752,Z7585,(R u1 Z13 1)⟩,⟨Z928,Z4980,Z928,Z928⟩,⟨(R (R Z1815 u100 100) u115 115),(R (R Z5675 u100 100) u115 115),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u20 Z2673 20),Z6815,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z268,Z4086,Z7766,Z268⟩,⟨Z1114,Z5245,Z1114,Z1114⟩,⟨(R u7 Z1986 7),Z5804,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2926 u118 118) u128 128),Z6928,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4428,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u26 Z1314 26) u30 30) u58 58),(R Z5451 u100 100),(R (R (R u26 Z1314 26) u30 30) u58 58),(R (R (R u26 Z1314 26) u30 30) u58 58)⟩,⟨Z2212,Z6182,Z2212,Z2212⟩,⟨Z3326,Z7146,Z3326,Z3326⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4615,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u127 (R u95 Z1594 95) 127),Z5582,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R Z2423 u48 48),Z6719,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3534,(R (R Z7406 u80 80) u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3792,(R Z7613 u104 104),(R u65 Z31 65)⟩,⟨(R u20 Z980 20),(R Z5000 u100 100),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1832,(R Z5702 u100 100),Z1832,Z1832⟩,⟨(R (R (R Z2715 u84 84) u100 100) u115 115),Z6842,(R (R (R Z2715 u84 84) u100 100) u115 115),(R (R (R Z2715 u84 84) u100 100) u115 115)⟩⟩,⟨⟨Z298,Z4200,Z7814,Z298⟩,⟨(R u71 Z1161 71),Z5268,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2052 u48 48),(R Z5854 u115 115),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2957 121),Z6976,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,Z4460,Z493,Z493⟩,⟨(R u95 Z1385 95),Z5479,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2239,(R Z6334 u80 80),Z2239,Z2239⟩,⟨Z3378,Z7202,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z720 7),(R Z4695 u115 115),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),Z5604,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),Z6740,(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128)⟩,⟨Z3596,(R Z7472 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3839,Z7672,(R u65 Z65 65)⟩,⟨Z1044,(R Z5031 u115 115),Z1044,Z1044⟩,⟨Z1898,(R Z5738 u115 115),Z1898,Z1898⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6869 u104 104),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),Z4316,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1197,Z5290,Z1197,Z1197⟩,⟨(R u121 Z2121 121),Z5990,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3047 121),Z7054,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4494 u100 100) u115 115),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u76 Z1439 76),Z5510,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u112 Z2280 112),(R Z6430 u104 104),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3443,Z7276,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z814 1),Z4924,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1723,Z5626,Z1723,Z1723⟩,⟨Z2570,Z6766,Z2570,Z2570⟩,⟨Z3665,Z7512,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,Z3923,(R Z7723 u104 104),Z141⟩,⟨Z1079,Z5219,Z1079,Z1079⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5774 u115 115),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2855,Z6894,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z343 7),Z4372,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,Z5432,Z1235,Z1235⟩,⟨Z2173,Z6074,Z2173,Z2173⟩,⟨(R u126 Z3206 126),Z7088,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z626,Z4554,Z626,Z626⟩,⟨(R u126 Z1535 126),Z5540,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2342 u125 125),Z6614,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3501,Z7333,Z3501,Z3501⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z4958,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R Z1760 u100 100),(R Z5654 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2619,Z6794,Z2619,Z2619⟩,⟨Z3715,Z7546,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3757,Z7591,(R u65 Z19 65)⟩,⟨(R (R Z967 u84 84) u115 115),Z4985,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z1820,(R Z5681 u100 100),Z1820,Z1820⟩,⟨Z2678,Z6819,Z2678,Z2678⟩⟩,⟨⟨Z285,Z4099,Z7799,Z285⟩,⟨(R Z1125 u118 118),(R Z5250 u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1993 7),Z5811,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),(R Z6938 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4436,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1364 u31 31),Z5462,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2222,Z6238,Z2222,Z2222⟩,⟨Z3337,Z7154,Z3337,Z3337⟩⟩,⟨⟨Z695,(R Z4631 u115 115),Z695,Z695⟩,⟨(R u95 Z1600 95),(R Z5589 u100 100),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u112 Z2428 112),Z6724,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3566,(R (R Z7418 u80 80) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z35,Z3806,Z7617,Z35⟩,⟨(R u20 Z984 20),Z5012,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1836,Z5709,Z1836,Z1836⟩,⟨Z2719,Z6856,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z314 7),Z4212,Z7820,(R u7 Z314 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5273,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R Z2056 u48 48),(R Z5864 u115 115),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6995,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z519,(R Z4469 u100 100),Z519,Z519⟩,⟨Z1394,Z5485,Z1394,Z1394⟩,⟨Z2244,Z6370,Z2244,Z2244⟩,⟨Z3385,Z7217,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z746 71),(R Z4701 u115 115),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),Z5609,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),Z6745,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3633,Z7490,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,Z7695,(R u65 Z69 65)⟩,⟨Z1053,Z5045,Z1053,Z1053⟩,⟨Z1905,Z5747,Z1905,Z1905⟩,⟨Z2825,(R Z6877 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z331 71),Z4328,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1212,(R Z5305 u115 115),Z1212,Z1212⟩,⟨(R u121 Z2128 121),(R Z6010 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3060 121),Z7060,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4502 u100 100),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5518,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2295,Z6502,Z2295,Z2295⟩,⟨Z3451,(R Z7297 u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z843 65),Z4928,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1731,Z5630,Z1731,Z1731⟩,⟨(R Z2584 u58 58),Z6773,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3677,Z7518,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4056,Z7742,(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5229,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1955,(R Z5779 u115 115),Z1955,Z1955⟩,⟨(R u127 Z2866 127),Z6898,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4384,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),Z5437,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2185,Z6094,Z2185,Z2185⟩,⟨(R u127 (R u95 Z3255 95) 127),Z7100,(R u127 (R u95 Z3255 95) 127),(R u127 (R u95 Z3255 95) 127)⟩⟩,⟨⟨Z644,(R Z4570 u115 115),Z644,Z644⟩,⟨(R u126 Z1546 126),Z5547,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2347 u125 125),Z6650,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3510,Z7356,Z3510,Z3510⟩⟩,⟨⟨Z897,Z4963,Z897,Z897⟩,⟨(R Z1764 u100 100),(R Z5659 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2626,Z6800,Z2626,Z2626⟩,⟨Z3722,Z7550,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,Z7567,(R u1 Z4 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4971,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1773,(R Z5666 u100 100),Z1773,Z1773⟩,⟨Z2637,Z6807,Z2637,Z2637⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4071,Z7750,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,Z5237,Z1103,Z1103⟩,⟨(R (R Z1973 u104 104) u118 118),Z5786,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u64 Z2887 64),Z6919,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u1 Z395 1),Z4411,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1280 121),(R Z5443 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,Z6118,Z2194,Z2194⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7126,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z651,Z4583,Z651,Z651⟩,⟨(R u127 (R u95 Z1583 95) 127),Z5556,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6702,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3522,Z7373,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3780,Z7596,(R u65 Z24 65)⟩,⟨(R u20 Z973 20),(R Z4991 u100 100),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1825,(R (R Z5693 u100 100) u115 115),Z1825,Z1825⟩,⟨Z2683,Z6831,Z2683,Z2683⟩⟩,⟨⟨Z291,Z4112,Z7804,Z291⟩,⟨(R u7 Z1132 7),(R Z5256 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),Z5825,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6948,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u26 Z460 26),Z4448,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u95 Z1373 95),Z5469,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2232,Z6286,Z2232,Z2232⟩,⟨Z3353,(R Z7163 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z703,Z4644,Z703,Z703⟩,⟨(R u95 Z1633 95),(R Z5595 u100 100),(R u95 Z1633 95),(R u95 Z1633 95)⟩,⟨(R u127 (R u112 Z2437 112) 127),Z6730,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,⟨Z3574,(R Z7446 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3824,Z7645,(R u1 Z40 1)⟩,⟨(R u20 Z989 20),Z5018,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1871,Z5715,Z1871,Z1871⟩,⟨(R (R Z2744 u54 54) u61 61),Z6862,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4235 u115 115),(R Z7825 u104 104),(R u71 Z319 71)⟩,⟨Z1182,Z5281,Z1182,Z1182⟩,⟨(R u57 Z2097 57),Z5962,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3020 57),(R Z7017 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z535,(R Z4476 u100 100),Z535,Z535⟩,⟨(R u20 Z1403 20),(R Z5499 u115 115),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R Z2268 u12 12) u48 48),Z6390,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨Z3415,Z7255,Z3415,Z3415⟩⟩,⟨⟨(R Z779 u12 12),Z4713,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1703 65),Z5615,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),Z6753,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3645,(R Z7496 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3863,Z7712,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1070,Z5054,Z1070,Z1070⟩,⟨Z1922,Z5757,Z1922,Z1922⟩,⟨Z2838,(R Z6886 u80 80),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z336 7),Z4354,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1228,Z5421,Z1228,Z1228⟩,⟨(R (R Z2157 u46 46) u58 58),Z6038,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3106,(R Z7068 u80 80),Z3106,Z3106⟩⟩,⟨⟨Z599,Z4524,Z599,Z599⟩,⟨(R u95 Z1476 95),(R Z5524 u100 100),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6550 u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3458,Z7308,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z853 65),Z4935,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1744,(R Z5643 u115 115),Z1744,Z1744⟩,⟨Z2596,(R Z6783 u80 80),Z2596,Z2596⟩,⟨Z3694,Z7527,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3739,Z7578,(R u1 Z9 1)⟩,⟨(R u20 Z919 20),Z4976,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1791,(R Z5670 u100 100),Z1791,Z1791⟩,⟨Z2669,Z6812,Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4080,Z7757,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,(R Z5242 u115 115),Z1108,Z1108⟩,⟨Z1977,Z5794,Z1977,Z1977⟩,⟨(R Z2901 u54 54),Z6924,(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4422 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u26 Z1311 26) u30 30) u58 58),(R Z5448 u100 100),(R (R (R u26 Z1311 26) u30 30) u58 58),(R (R (R u26 Z1311 26) u30 30) u58 58)⟩,⟨Z2207,(R Z6150 u104 104),Z2207,Z2207⟩,⟨Z3319,(R Z7132 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z657,(R Z4603 u115 115),Z657,Z657⟩,⟨(R u127 (R u95 Z1589 95) 127),Z5575,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R u126 Z2393 126),(R Z6716 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3530,Z7381,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3786,Z7608,(R u65 Z28 65)⟩,⟨(R u20 Z977 20),(R Z4996 u100 100),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1829,(R (R Z5698 u100 100) u115 115),Z1829,Z1829⟩,⟨Z2703,Z6837,Z2703,Z2703⟩⟩,⟨⟨Z295,Z4116,(R Z7810 u104 104),Z295⟩,⟨(R u7 Z1145 7),Z5264,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2024 u104 104),(R Z5830 u115 115),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2953 121),Z6964,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4455,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u95 Z1379 95),Z5475,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2236,(R Z6318 u80 80),Z2236,Z2236⟩,⟨Z3373,Z7172,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z710 7),Z4685,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5600,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u112 Z2481 112),Z6735,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3593,(R Z7468 u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,Z7665,(R u65 Z62 65)⟩,⟨(R u20 Z996 20),(R Z5024 u115 115),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1894,Z5723,Z1894,Z1894⟩,⟨Z2761,Z6866,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z324 71),Z4246,(R Z7834 u104 104),(R u71 Z324 71)⟩,⟨(R u20 Z1193 20),(R Z5287 u115 115),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2115 121),Z5978,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3033 57),Z7025,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4484 u100 100),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u76 Z1426 76),Z5504,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u112 Z2274 112),Z6406,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3427,Z7270,Z3427,Z3427⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z4723,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1713,Z5621,Z1713,Z1713⟩,⟨(R Z2556 u115 115),(R Z6759 u104 104),(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨Z3653,Z7501,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,Z7717,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1075,Z5213,Z1075,Z1075⟩,⟨Z1928,Z5764,Z1928,Z1928⟩,⟨(R Z2851 u63 63),Z6890,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4362,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1232,Z5428,Z1232,Z1232⟩,⟨(R (R Z2162 u46 46) u58 58),Z6054,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),(R Z7075 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z620,Z4545,Z620,Z620⟩,⟨Z1490,(R Z5529 u100 100),Z1490,Z1490⟩,⟨Z2334,Z6566,Z2334,Z2334⟩,⟨Z3472,Z7322,Z3472,Z3472⟩⟩,⟨⟨Z864,Z4955,Z864,Z864⟩,⟨Z1757,Z5648,Z1757,Z1757⟩,⟨(R Z2611 u118 118),(R Z6790 u80 80),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3710,(R Z7541 u104 104),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3753,Z7586,(R u1 Z14 1)⟩,⟨Z943,Z4981,Z943,Z943⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z5676 u100 100),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨Z2674,Z6816,Z2674,Z2674⟩⟩,⟨⟨Z269,Z4087,Z7768,Z269⟩,⟨Z1116,(R Z5247 u100 100),Z1116,Z1116⟩,⟨(R u7 Z1987 7),Z5805,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z6932 u80 80),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4430,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R Z5452 u100 100),Z1341,Z1341⟩,⟨Z2213,Z6194,Z2213,Z2213⟩,⟨Z3327,(R Z7147 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z683,Z4616,Z683,Z683⟩,⟨(R u127 (R u95 Z1595 95) 127),Z5584,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R (R Z2425 u48 48) u63 63),Z6720,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3550,(R Z7409 u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,Z7614,(R u65 Z32 65)⟩,⟨(R u20 Z981 20),Z5002,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1833,(R Z5703 u100 100),Z1833,Z1833⟩,⟨(R (R (R Z2716 u84 84) u100 100) u115 115),(R Z6843 u104 104),(R (R (R Z2716 u84 84) u100 100) u115 115),(R (R (R Z2716 u84 84) u100 100) u115 115)⟩⟩,⟨⟨(R u7 Z304 7),Z4203,Z7815,(R u7 Z304 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5269,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2053,(R Z5855 u115 115),Z2053,Z2053⟩,⟨(R u121 Z2961 121),(R Z6987 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4462,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u95 Z1386 95),Z5482,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2240,Z6350,Z2240,Z2240⟩,⟨Z3380,Z7205,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z723 7),(R Z4696 u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),Z5605,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),Z6741,(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128)⟩,⟨Z3613,(R Z7473 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3840,Z7689,(R u65 Z66 65)⟩,⟨Z1046,Z5033,Z1046,Z1046⟩,⟨Z1899,Z5741,Z1899,Z1899⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6874 u104 104),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),Z4318,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u20 Z1200 20),(R Z5298 u115 115),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u121 Z2123 121),Z5998,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3048 121),Z7055,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4495 u100 100) u115 115),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5511,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u112 (R u76 Z2281 76) 112),Z6442,(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,⟨Z3445,(R Z7285 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z817 1),(R Z4925 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1724,(R Z5627 u115 115),Z1724,Z1724⟩,⟨Z2576,Z6769,Z2576,Z2576⟩,⟨Z3670,Z7515,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3931,(R Z7725 u104 104),(R u20 Z160 20)⟩,⟨Z1082,Z5220,Z1082,Z1082⟩,⟨(R (R Z1948 u46 46) u54 54),Z5775,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u127 Z2859 127),Z6895,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4376 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5433,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2177,Z6078,Z2177,Z2177⟩,⟨(R u126 Z3209 126),(R Z7090 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z628,Z4555,Z628,Z628⟩,⟨(R u126 Z1536 126),Z5542,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2344 u125 125),Z6622,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3503,Z7346,Z3503,Z3503⟩⟩,⟨⟨(R u20 Z877 20),Z4960,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1761 u100 100),(R Z5655 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2620,Z6795,Z2620,Z2620⟩,⟨Z3716,(R Z7547 u104 104),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R Z7592 u104 104),(R u65 Z20 65)⟩,⟨(R (R Z968 u84 84) u115 115),(R Z4986 u115 115),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨Z1821,(R (R Z5682 u100 100) u115 115),Z1821,Z1821⟩,⟨(R u20 Z2679 20),Z6821,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨Z287,(R Z4102 u115 115),Z7800,Z287⟩,⟨(R Z1126 u118 118),(R Z5252 u100 100),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1995 7),Z5812,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),(R Z6939 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z436,Z4439,Z436,Z436⟩,⟨Z1365,Z5464,Z1365,Z1365⟩,⟨Z2223,Z6242,Z2223,Z2223⟩,⟨Z3339,Z7156,Z3339,Z3339⟩⟩,⟨⟨(R Z699 u80 80),Z4636,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1606,(R Z5590 u100 100),Z1606,Z1606⟩,⟨(R u112 Z2429 112),Z6725,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3568,(R Z7427 u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3808,(R Z7623 u104 104),(R u1 Z36 1)⟩,⟨(R u20 Z985 20),Z5013,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1837,Z5711,Z1837,Z1837⟩,⟨Z2735,(R Z6858 u104 104),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z315 7),Z4216,Z7821,(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),Z5274,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,(R Z5866 u115 115),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6996 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4472 u100 100),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u26 Z1395 26),Z5486,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2245,Z6374,Z2245,Z2245⟩,⟨Z3386,Z7220,Z3386,Z3386⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4702 u115 115),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u65 Z1695 65),Z5611,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2512 57),Z6746,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3635,Z7491,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,Z7705,(R u65 Z70 65)⟩,⟨Z1056,(R Z5048 u115 115),Z1056,Z1056⟩,⟨Z1914,Z5748,Z1914,Z1914⟩,⟨Z2826,Z6879,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z332 71),Z4331,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1217,Z5308,Z1217,Z1217⟩,⟨Z2131,Z6022,Z2131,Z2131⟩,⟨Z3071,Z7061,Z3071,Z3071⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4504 u100 100),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5519,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2310,Z6526,Z2310,Z2310⟩,⟨Z3452,(R Z7299 u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z845 65),Z4931,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1734,(R Z5638 u115 115),Z1734,Z1734⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6774 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3689,Z7520,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z194,Z4063,(R Z7743 u104 104),Z194⟩,⟨(R Z1099 u54 54),Z5232,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1957,(R Z5780 u115 115),Z1957,Z1957⟩,⟨(R Z2874 u115 115),Z6899,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4399,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u121 Z1274 121),(R Z5438 u115 115),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2187,Z6098,Z2187,Z2187⟩,⟨(R u127 (R u95 Z3256 95) 127),(R Z7102 u104 104),(R u127 (R u95 Z3256 95) 127),(R u127 (R u95 Z3256 95) 127)⟩⟩,⟨⟨Z646,(R Z4571 u115 115),Z646,Z646⟩,⟨(R Z1547 u90 90),Z5548,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6666,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3512,(R Z7357 u104 104),Z3512,Z3512⟩⟩,⟨⟨Z909,Z4964,Z909,Z909⟩,⟨Z1765,(R Z5660 u100 100),Z1765,Z1765⟩,⟨Z2630,(R Z6801 u104 104),Z2630,Z2630⟩,⟨Z3725,Z7551,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,Z7568,(R u1 Z5 1)⟩,⟨(R Z915 u90 90),Z4973,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1787,(R (R Z5667 u100 100) u115 115),Z1787,Z1787⟩,⟨Z2666,Z6808,Z2666,Z2666⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4072,Z7752,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1104,Z5238,Z1104,Z1104⟩,⟨(R (R Z1974 u104 104) u118 118),Z5790,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2888,Z6920,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z396 1),Z4412,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1282 u90 90),(R Z5444 u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2196,Z6122,Z2196,Z2196⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7129,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z652,Z4584,Z652,Z652⟩,⟨(R u95 Z1585 95),Z5557,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6710,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3524,Z7375,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3782,Z7605,(R u65 Z25 65)⟩,⟨(R u20 Z974 20),(R Z4992 u100 100),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1826,(R Z5694 u100 100),Z1826,Z1826⟩,⟨(R u20 Z2684 20),Z6832,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z292,Z4113,Z7806,Z292⟩,⟨(R u7 Z1135 7),Z5258,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),Z5826,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2949 121),Z6953,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4451 u115 115),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u95 Z1374 95),Z5470,(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨Z2233,(R Z6294 u80 80),Z2233,Z2233⟩,⟨Z3355,(R Z7165 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R Z704 u80 80),(R Z4676 u115 115),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u95 Z1634 95),(R Z5596 u100 100),(R u95 Z1634 95),(R u95 Z1634 95)⟩,⟨(R u127 Z2439 127),Z6731,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3579,(R Z7451 u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3825,Z7646,(R u1 Z41 1)⟩,⟨(R u20 Z990 20),Z5019,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1873,Z5717,Z1873,Z1873⟩,⟨(R Z2745 u61 61),Z6863,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4236 u115 115),(R Z7826 u104 104),(R u71 Z320 71)⟩,⟨(R u20 Z1183 20),Z5282,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u57 Z2099 57),Z5966,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3021 57),Z7018,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z545,(R Z4477 u100 100),Z545,Z545⟩,⟨(R u26 (R u20 Z1405 20) 26),(R Z5500 u115 115),(R u26 (R u20 Z1405 20) 26),(R u26 (R u20 Z1405 20) 26)⟩,⟨(R u112 Z2269 112),Z6394,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3422,Z7265,Z3422,Z3422⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z4714,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u65 Z1704 65),Z5617,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),Z6754,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3647,Z7497,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3864,(R Z7713 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1072,Z5209,Z1072,Z1072⟩,⟨Z1923,Z5758,Z1923,Z1923⟩,⟨Z2848,Z6887,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z337 7),Z4356,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1229 u84 84),Z5423,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6042 u80 80),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3117,(R Z7069 u80 80),Z3117,Z3117⟩⟩,⟨⟨Z602,(R Z4535 u115 115),Z602,Z602⟩,⟨(R u95 Z1484 95),(R Z5526 u100 100),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2323,Z6554,Z2323,Z2323⟩,⟨Z3469,Z7309,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z854 65),Z4952,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1746,(R Z5644 u115 115),Z1746,Z1746⟩,⟨Z2602,(R Z6785 u80 80),Z2602,Z2602⟩,⟨Z3696,Z7529,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3741,Z7581,(R u1 Z11 1)⟩,⟨(R u20 Z922 20),Z4977,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1813 u100 100),(R Z5672 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u20 Z2670 20),(R Z6813 u104 104),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z247,Z4082,(R Z7761 u104 104),Z247⟩,⟨Z1110,Z5243,Z1110,Z1110⟩,⟨(R u7 Z1981 7),(R Z5802 u115 115),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2911,Z6925,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z421 65),(R Z4424 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u26 Z1312 26) u58 58),(R (R Z5449 u100 100) u115 115),(R (R u26 Z1312 26) u58 58),(R (R u26 Z1312 26) u58 58)⟩,⟨Z2209,Z6162,Z2209,Z2209⟩,⟨Z3321,Z7135,Z3321,Z3321⟩⟩,⟨⟨Z663,(R Z4604 u115 115),Z663,Z663⟩,⟨(R u95 Z1590 95),(R Z5579 u115 115),(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R u126 Z2394 126),Z6717,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3531,(R Z7383 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3787,Z7610,(R u65 Z29 65)⟩,⟨(R u20 Z978 20),(R (R Z4997 u100 100) u115 115),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1830,(R (R Z5699 u100 100) u115 115),Z1830,Z1830⟩,⟨(R (R Z2713 u100 100) u115 115),Z6840,(R (R Z2713 u100 100) u115 115),(R (R Z2713 u100 100) u115 115)⟩⟩,⟨⟨Z296,Z4195,(R Z7811 u104 104),Z296⟩,⟨(R u7 Z1148 7),Z5265,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2042,Z5833,Z2042,Z2042⟩,⟨(R u121 Z2955 121),Z6972,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4456,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1381,(R Z5476 u115 115),Z1381,Z1381⟩,⟨Z2237,(R Z6322 u80 80),Z2237,Z2237⟩,⟨Z3375,(R Z7195 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z714 7),Z4687,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z5602,Z1659,Z1659⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),Z6737,(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,⟨Z3594,(R (R Z7469 u80 80) u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,(R Z7668 u104 104),(R u65 Z63 65)⟩,⟨Z1023,Z5026,Z1023,Z1023⟩,⟨Z1895,(R Z5727 u115 115),Z1895,Z1895⟩,⟨Z2764,Z6867,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z325 71),Z4247,(R Z7844 u104 104),(R u71 Z325 71)⟩,⟨(R u20 Z1194 20),Z5288,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u121 Z2117 121),Z5982,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3034 57),Z7046,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4490 u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1427,Z5506,Z1427,Z1427⟩,⟨(R u112 (R u76 Z2275 76) 112),Z6410,(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,⟨Z3430,(R Z7273 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),Z4724,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1714,Z5622,Z1714,Z1714⟩,⟨Z2560,Z6762,Z2560,Z2560⟩,⟨Z3661,Z7502,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,Z7720,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,Z5214,Z1076,Z1076⟩,⟨Z1931,Z5765,Z1931,Z1931⟩,⟨(R u127 Z2853 127),Z6891,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4364,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1233 u84 84),Z5429,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2164,Z6062,Z2164,Z2164⟩,⟨(R Z3123 u128 128),(R (R Z7077 u80 80) u104 104),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z621,Z4547,Z621,Z621⟩,⟨(R Z1498 u125 125),(R Z5530 u100 100),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2336,Z6602,Z2336,Z2336⟩,⟨Z3473,Z7325,Z3473,Z3473⟩⟩,⟨⟨(R u20 Z868 20),Z4956,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1758,Z5650,Z1758,Z1758⟩,⟨(R Z2612 u118 118),(R Z6791 u80 80),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3712,Z7542,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,Z7589,(R u1 Z16 1)⟩,⟨(R Z964 u84 84),Z4982,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1817 u115 115),(R Z5677 u100 100),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u20 Z2675 20),Z6817,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z270,Z4091,Z7797,Z270⟩,⟨Z1119,(R Z5248 u100 100),Z1119,Z1119⟩,⟨(R u7 Z1990 7),(R Z5808 u115 115),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2930 u104 104) u118 118) u128 128),(R Z6933 u80 80),(R (R (R Z2930 u104 104) u118 118) u128 128),(R (R (R Z2930 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4431,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1349,Z5460,Z1349,Z1349⟩,⟨Z2217,Z6206,Z2217,Z2217⟩,⟨Z3328,Z7152,Z3328,Z3328⟩⟩,⟨⟨Z684,Z4627,Z684,Z684⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z5587 u100 100),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R (R Z2426 u48 48) u63 63),Z6721,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3563,(R Z7413 u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,Z7615,(R u65 Z33 65)⟩,⟨(R u20 Z982 20),(R Z5007 u115 115),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1834,(R Z5705 u100 100),Z1834,Z1834⟩,⟨(R (R (R Z2717 u84 84) u100 100) u115 115),Z6845,(R (R (R Z2717 u84 84) u100 100) u115 115),(R (R (R Z2717 u84 84) u100 100) u115 115)⟩⟩,⟨⟨(R u7 Z305 7),Z4204,Z7817,(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),Z5271,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2054 u48 48),Z5858,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z2962 121),Z6993,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4463,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1387,(R Z5483 u115 115),Z1387,Z1387⟩,⟨Z2241,Z6354,Z2241,Z2241⟩,⟨Z3382,Z7207,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z742 71),(R Z4699 u115 115),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),Z5606,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),Z6742,(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128)⟩,⟨Z3620,(R (R Z7481 u80 80) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3841,Z7690,(R u65 Z67 65)⟩,⟨Z1049,Z5034,Z1049,Z1049⟩,⟨Z1900,(R Z5744 u115 115),Z1900,Z1900⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6875 u104 104),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4319,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1206,Z5300,Z1206,Z1206⟩,⟨(R u121 Z2125 121),Z6002,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7057,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4496 u100 100) u115 115),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1447,Z5512,Z1447,Z1447⟩,⟨(R u76 Z2284 76),Z6446,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3446,(R Z7293 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z823 1),Z4926,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,Z5628,Z1726,Z1726⟩,⟨(R (R Z2581 u54 54) u58 58),Z6771,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3671,Z7516,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z3955 u115 115),Z7730,(R Z163 u12 12)⟩,⟨Z1088,Z5222,Z1088,Z1088⟩,⟨(R (R Z1949 u46 46) u54 54),Z5776,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u127 Z2860 127),(R Z6896 u104 104),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4380,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5434,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2180,(R Z6082 u104 104),Z2180,Z2180⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7097,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z635,Z4559,Z635,Z635⟩,⟨(R u126 Z1541 126),Z5543,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2345 u125 125),(R Z6634 u104 104),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3505,Z7354,Z3505,Z3505⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z4961 u115 115),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R Z1762 u100 100),(R Z5657 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2623,Z6796,Z2623,Z2623⟩,⟨Z3718,Z7548,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,Z7593,(R u65 Z21 65)⟩,⟨(R Z969 u115 115),Z4987,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1822,(R Z5683 u100 100),Z1822,Z1822⟩,⟨Z2680,Z6822,Z2680,Z2680⟩⟩,⟨⟨Z288,(R Z4104 u115 115),Z7801,Z288⟩,⟨(R Z1127 u118 118),(R (R Z5253 u100 100) u115 115),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1996 7),Z5814,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),(R (R Z6941 u80 80) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z440,Z4440,Z440,Z440⟩,⟨(R u95 Z1368 95),Z5465,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2224,Z6254,Z2224,Z2224⟩,⟨Z3341,Z7157,Z3341,Z3341⟩⟩,⟨⟨(R Z700 u80 80),Z4639,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1623,(R Z5592 u100 100),Z1623,Z1623⟩,⟨(R u127 (R u112 Z2430 112) 127),(R Z6726 u104 104),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3569,(R Z7436 u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3809,(R Z7625 u104 104),(R u1 Z37 1)⟩,⟨(R u20 Z986 20),Z5015,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1838,(R Z5712 u115 115),Z1838,Z1838⟩,⟨(R (R Z2740 u54 54) u61 61),Z6859,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),Z4220,Z7822,(R u7 Z316 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5275,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u57 Z2086 57),Z5869,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6999,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4473 u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u26 (R u20 Z1396 20) 26),(R Z5494 u115 115),(R u26 (R u20 Z1396 20) 26),(R u26 (R u20 Z1396 20) 26)⟩,⟨Z2250,Z6378,Z2250,Z2250⟩,⟨Z3388,(R Z7222 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z749 71),(R Z4703 u115 115),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1698 65),(R Z5612 u115 115),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),Z6747,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3641,Z7493,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,Z7706,(R u65 Z71 65)⟩,⟨Z1058,(R Z5049 u115 115),Z1058,Z1058⟩,⟨Z1919,Z5750,Z1919,Z1919⟩,⟨Z2829,Z6881,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z333 71),Z4339,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1222,Z5310,Z1222,Z1222⟩,⟨Z2136,Z6026,Z2136,Z2136⟩,⟨(R u64 Z3088 64),(R Z7063 u104 104),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4506 u100 100),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5521 u100 100),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6538,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3454,(R Z7300 u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z847 65),(R Z4932 u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1735,Z5639,Z1735,Z1735⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6779 u80 80),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3690,Z7523,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4064,Z7746,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5233,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1959,(R Z5781 u115 115),Z1959,Z1959⟩,⟨Z2878,Z6900,Z2878,Z2878⟩⟩,⟨⟨Z387,(R Z4403 u115 115),Z387,Z387⟩,⟨(R u121 Z1276 121),Z5439,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2188,Z6106,Z2188,Z2188⟩,⟨(R u127 (R u95 Z3257 95) 127),Z7103,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨Z647,Z4575,Z647,Z647⟩,⟨(R u95 Z1580 95),Z5549,(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R u126 Z2380 126),(R Z6674 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3517,Z7360,Z3517,Z3517⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4966,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1767,(R Z5661 u100 100),Z1767,Z1767⟩,⟨Z2632,Z6802,Z2632,Z2632⟩,⟨Z3726,(R Z7557 u104 104),Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3737,Z7570,(R u1 Z6 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4974 u115 115),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1788,(R Z5668 u100 100),Z1788,Z1788⟩,⟨Z2667,Z6810,Z2667,Z2667⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4074 u100 100),Z7753,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,Z5239,Z1105,Z1105⟩,⟨(R Z1975 u118 118),(R Z5791 u115 115),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2897,Z6921,Z2897,Z2897⟩⟩,⟨⟨(R u1 Z398 1),Z4415,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u26 Z1302 26),(R Z5445 u100 100),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2198,Z6130,Z2198,Z2198⟩,⟨Z3317,Z7130,Z3317,Z3317⟩⟩,⟨⟨Z653,Z4600,Z653,Z653⟩,⟨(R u127 (R u95 Z1586 95) 127),Z5564,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6713,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3525,Z7377,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3783,Z7606,(R u65 Z26 65)⟩,⟨(R u20 Z975 20),(R Z4993 u100 100),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1827,(R Z5695 u100 100),Z1827,Z1827⟩,⟨(R u20 Z2685 20),Z6833,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨Z293,Z4114,(R Z7808 u104 104),Z293⟩,⟨(R u7 Z1139 7),Z5262,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),(R Z5828 u115 115),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2951 121),Z6957,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4452 u115 115),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1375,Z5471,Z1375,Z1375⟩,⟨Z2234,(R Z6298 u80 80),Z2234,Z2234⟩,⟨Z3359,(R Z7166 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z705,Z4683,Z705,Z705⟩,⟨(R u95 Z1637 95),Z5598,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u127 Z2441 127),Z6732,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3589,(R Z7461 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,Z7650,(R u1 Z42 1)⟩,⟨(R u20 Z992 20),Z5021,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1879,Z5719,Z1879,Z1879⟩,⟨Z2757,(R Z6864 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z321 71),Z4240,Z7828,(R u71 Z321 71)⟩,⟨(R u20 Z1187 20),Z5283,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u57 Z2102 57),(R Z5970 u80 80),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3022 57),Z7020,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4478 u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u26 Z1407 26),(R Z5501 u115 115),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2271,Z6398,Z2271,Z2271⟩,⟨Z3424,(R Z7267 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R (R Z781 u12 12) u48 48),Z4715,(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨Z1706,Z5619,Z1706,Z1706⟩,⟨(R u121 Z2550 121),Z6756,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3649,Z7498,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3866,Z7714,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1073,(R Z5210 u100 100),Z1073,Z1073⟩,⟨Z1924,Z5759,Z1924,Z1924⟩,⟨(R Z2849 u63 63),Z6888,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z338 7),Z4359,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1230 u84 84),Z5425,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2160 u58 58),Z6046,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R Z3118 u128 128),(R Z7072 u80 80),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z609,Z4540,Z609,Z609⟩,⟨(R u95 Z1485 95),(R (R Z5527 u100 100) u115 115),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2330,Z6558,Z2330,Z2330⟩,⟨Z3470,Z7310,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z856 65),Z4953,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1755,(R Z5645 u115 115),Z1755,Z1755⟩,⟨(R Z2607 u118 118),(R Z6786 u80 80),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3707,Z7530,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3750,(R Z7583 u104 104),(R u1 Z12 1)⟩,⟨(R u20 Z926 20),(R Z4979 u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5674 u100 100),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2672,Z6814,Z2672,Z2672⟩⟩,⟨⟨Z267,Z4083,Z7764,Z267⟩,⟨Z1113,Z5244,Z1113,Z1113⟩,⟨(R u7 Z1984 7),Z5803,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2925 u104 104) u118 118) u128 128),(R Z6927 u104 104),(R (R (R Z2925 u104 104) u118 118) u128 128),(R (R (R Z2925 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4427,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),(R Z5450 u100 100),(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨Z2210,Z6178,Z2210,Z2210⟩,⟨Z3324,Z7145,Z3324,Z3324⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4614,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5581,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨Z2401,Z6718,Z2401,Z2401⟩,⟨Z3533,(R Z7404 u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3789,Z7612,(R u65 Z30 65)⟩,⟨(R u20 Z979 20),(R Z4999 u100 100),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1831,(R (R Z5700 u100 100) u115 115),Z1831,Z1831⟩,⟨(R (R Z2714 u84 84) u115 115),Z6841,(R (R Z2714 u84 84) u115 115),(R (R Z2714 u84 84) u115 115)⟩⟩,⟨⟨Z297,Z4196,Z7813,Z297⟩,⟨(R u71 Z1158 71),Z5266,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2049,Z5835,Z2049,Z2049⟩,⟨(R u121 Z2956 121),Z6975,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z491 u90 90),Z4459,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u95 Z1384 95),Z5477,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2238,(R (R Z6330 u80 80) u104 104),Z2238,Z2238⟩,⟨Z3376,(R Z7200 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z716 7),Z4688,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z5603 u115 115),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z6738,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3595,(R Z7470 u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3837,Z7671,(R u65 Z64 65)⟩,⟨Z1032,Z5027,Z1032,Z1032⟩,⟨Z1897,Z5730,Z1897,Z1897⟩,⟨(R (R Z2766 u118 118) u125 125),Z6868,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z4248,(R Z7845 u104 104),(R u71 Z326 71)⟩,⟨(R u20 Z1195 20),Z5289,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u121 Z2119 121),Z5986,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7048 u104 104),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4492 u100 100),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u76 Z1430 76),(R Z5509 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2278 76),Z6422,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3441,Z7274,Z3441,Z3441⟩⟩,⟨⟨Z811,Z4922,Z811,Z811⟩,⟨Z1718,Z5623,Z1718,Z1718⟩,⟨Z2563,(R Z6764 u80 80),Z2563,Z2563⟩,⟨Z3663,Z7510,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3899,Z7721,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,Z5216,Z1077,Z1077⟩,⟨Z1937,Z5766,Z1937,Z1937⟩,⟨Z2854,Z6893,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z342 7),Z4371,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1234 u84 84),(R Z5431 u100 100),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2166,Z6070,Z2166,Z2166⟩,⟨(R u126 Z3205 126),(R Z7078 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z625,Z4548,Z625,Z625⟩,⟨(R u126 Z1530 126),Z5532,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2339,(R Z6610 u104 104),Z2339,Z2339⟩,⟨Z3475,Z7330,Z3475,Z3475⟩⟩,⟨⟨(R u26 Z873 26),Z4957,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1759 u100 100),(R Z5653 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2618,Z6793,Z2618,Z2618⟩,⟨Z3713,Z7544,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,Z7590,(R u1 Z18 1)⟩,⟨(R (R Z966 u84 84) u115 115),Z4983,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z1819,(R Z5678 u100 100),Z1819,Z1819⟩,⟨(R u20 Z2676 20),Z6818,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z271,Z4092,(R Z7798 u104 104),Z271⟩,⟨(R Z1124 u118 118),(R Z5249 u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1992 7),(R Z5809 u115 115),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),(R Z6936 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4434,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1363 u31 31),Z5461,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2220,(R Z6234 u80 80),Z2220,Z2220⟩,⟨Z3335,(R Z7153 u104 104),Z3335,Z3335⟩⟩,⟨⟨Z686,Z4628,Z686,Z686⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z5588 u100 100),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R Z2427 u63 63),Z6723,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3564,(R Z7416 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3805,Z7616,(R u65 Z34 65)⟩,⟨(R u20 Z983 20),Z5010,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1835,Z5708,Z1835,Z1835⟩,⟨(R (R Z2718 u84 84) u100 100),Z6846,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4208 u100 100),(R Z7818 u104 104),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),(R Z5272 u115 115),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2055 u48 48),Z5860,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2963 121),Z6994,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4464,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1391,Z5484,Z1391,Z1391⟩,⟨Z2242,Z6358,Z2242,Z2242⟩,⟨Z3384,(R Z7210 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4700 u115 115),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u65 Z1692 65),Z5608,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,(R Z6743 u104 104),Z2507,Z2507⟩,⟨Z3632,Z7489,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,Z7693,(R u65 Z68 65)⟩,⟨Z1051,Z5044,Z1051,Z1051⟩,⟨Z1903,(R Z5745 u115 115),Z1903,Z1903⟩,⟨(R Z2771 u125 125),(R Z6876 u104 104),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4322 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1210,Z5301,Z1210,Z1210⟩,⟨(R u121 Z2126 121),Z6006,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7058,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4500 u100 100),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1464,Z5517,Z1464,Z1464⟩,⟨(R u112 (R u76 Z2287 76) 112),Z6454,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨Z3449,(R Z7294 u80 80),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z840 65),Z4927,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,Z5629,Z1729,Z1729⟩,⟨(R (R Z2582 u54 54) u58 58),Z6772,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3675,(R Z7517 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4055,Z7741,(R u76 Z178 76)⟩,⟨(R Z1097 u30 30),(R Z5223 u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5777,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u127 Z2865 127),Z6897,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4383,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5435,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2183,Z6090,Z2183,Z2183⟩,⟨(R u127 Z3254 127),Z7099,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z641,Z4567,Z641,Z641⟩,⟨(R u126 Z1542 126),Z5545,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2346 u125 125),Z6646,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3509,Z7355,Z3509,Z3509⟩⟩,⟨⟨(R u26 Z882 26),Z4962,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1763,(R (R Z5658 u100 100) u115 115),Z1763,Z1763⟩,⟨Z2625,Z6799,Z2625,Z2625⟩,⟨Z3719,Z7549,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,Z7594,(R u65 Z22 65)⟩,⟨(R u20 Z971 20),Z4988,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1823,(R Z5684 u100 100),Z1823,Z1823⟩,⟨(R u20 Z2681 20),(R Z6824 u104 104),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z289,Z4108,Z7802,Z289⟩,⟨(R Z1128 u118 118),(R Z5254 u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2016 71),(R Z5823 u115 115),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),(R Z6942 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u26 Z450 26),Z4446,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1369,Z5467,Z1369,Z1369⟩,⟨Z2226,Z6266,Z2226,Z2226⟩,⟨Z3351,(R Z7158 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z701 u80 80),Z4640,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u64 Z1625 64),(R (R Z5593 u100 100) u115 115),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u127 (R u112 Z2433 112) 127),Z6728,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,⟨Z3570,(R Z7437 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3821,Z7630,(R u1 Z38 1)⟩,⟨(R u20 Z987 20),(R Z5016 u115 115),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1839,Z5713,Z1839,Z1839⟩,⟨(R (R Z2741 u54 54) u61 61),Z6860,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),Z4224,(R Z7823 u104 104),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),Z5277,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),Z5954,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7009,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4474 u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u26 Z1398 26),Z5496,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2256,(R Z6382 u104 104),Z2256,Z2256⟩,⟨Z3390,Z7241,Z3390,Z3390⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z4704 u115 115),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u65 Z1700 65),Z5613,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2525 57),Z6750,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3642,Z7494,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,Z3861,(R Z7707 u104 104),Z88⟩,⟨Z1064,Z5051,Z1064,Z1064⟩,⟨Z1920,Z5753,Z1920,Z1920⟩,⟨Z2832,Z6884,Z2832,Z2832⟩⟩,⟨⟨Z334,Z4340,Z334,Z334⟩,⟨Z1223,Z5418,Z1223,Z1223⟩,⟨Z2145,Z6030,Z2145,Z2145⟩,⟨(R u64 Z3089 64),Z7064,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4507 u100 100),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5522 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6542,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3455,(R (R Z7302 u80 80) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z849 65),Z4933,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1738,Z5640,Z1738,Z1738⟩,⟨Z2589,(R Z6780 u80 80),Z2589,Z2589⟩,⟨Z3691,Z7524,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4068,Z7748,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5235 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1968,Z5783,Z1968,Z1968⟩,⟨Z2884,Z6901,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z389 1),(R Z4404 u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),Z5440,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,(R Z6110 u80 80),Z2189,Z2189⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7121,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z649,Z4579,Z649,Z649⟩,⟨(R u95 Z1581 95),Z5553,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u126 Z2382 126),(R Z6682 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3519,Z7370,Z3519,Z3519⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4967 u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1770,(R Z5663 u100 100),Z1770,Z1770⟩,⟨Z2634,Z6804,Z2634,Z2634⟩,⟨Z3727,(R Z7559 u104 104),Z3727,Z3727⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38219 ok38219)
