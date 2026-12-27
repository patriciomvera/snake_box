import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s39418 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15436144742) (lf 909828289731313684) (lf 90117)) (node (lf 58827831861283) (lf 15301640288) (lf 58827831861283) (lf 58827831861283)) (node (lf 102762974726248130400632852) (lf 981890278326222912) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056315) (lf 1130512369530224682) (lf 2056315) (lf 2056315))) (node (node (lf 9740205138888510980100) (lf 116557561364552) (lf 8191264178321450680342) (lf 9740205138888510980100)) (node (lf 12282388643) (lf 8412670155297269645356) (lf 12282388643) (lf 12282388643)) (node (lf 1126021967331868826) (lf 9372062998708729348180) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3277079) (lf 1103503968992739416) (lf 3277079) (lf 3277079))) (node (node (lf 116558232961156) (lf 3892740120) (lf 828759099465662500) (lf 116558232961156)) (node (lf 140200686117039) (lf 6443155508) (lf 140200686117039) (lf 140200686117039)) (node (lf 65427989127207) (lf 1103490769484300296) (lf 65427989127207) (lf 65427989127207)) (node (lf 3211591) (lf 7305676339897124077576) (lf 3211591) (lf 3211591))) (node (node (lf 12819112095) (lf 16643981364) (lf 7453367408067613327408) (lf 12819112095)) (node (lf 56630151028807) (lf 954868679756480570) (lf 56630151028807) (lf 56630151028807)) (node (lf 1908913) (lf 1130534358420930582) (lf 1908913) (lf 1908913)) (node (lf 3187075) (lf 6272613637970259607564) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335429) (lf 1026915282369413164) (lf 8781559987581718446100) (lf 1335429)) (node (lf 59926403964965) (lf 864785690750517292) (lf 59926403964965) (lf 59926403964965)) (node (lf 65427317907527) (lf 1144019866924957760) (lf 65427317907527) (lf 65427317907527)) (node (lf 69826975096895) (lf 1130534360165761072) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1663115) (lf 136348502523990) (lf 909828290133966874) (lf 1663115)) (node (lf 105015777091763) (lf 1116987273641721900) (lf 105015777091763) (lf 105015777091763)) (node (lf 105785658228184424664121374) (lf 1117012562409160794) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162407) (lf 6493920521460625080328) (lf 3162407) (lf 3162407))) (node (node (lf 13745439023113) (lf 1116998268757737496) (lf 7969903257133114802212) (lf 13745439023113)) (node (lf 106115691421881) (lf 1117019159478976564) (lf 106115691421881) (lf 106115691421881)) (node (lf 135805726941351) (lf 1130491476795719692) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490133) (lf 7969849198544423469064) (lf 3490133) (lf 3490133))) (node (node (lf 12953329823) (lf 704570) (lf 891820490707484740) (lf 12953329823)) (node (lf 57730333745223) (lf 139646433034298) (lf 57730333745223) (lf 57730333745223)) (node (lf 2007251) (lf 1130534358689366042) (lf 2007251) (lf 2007251)) (node (lf 9060401163) (lf 8560081960708442816524) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 2483101701) (lf 119856096297012) (lf 7231862349700968775702) (lf 2483101701)) (node (lf 846773498580123788) (lf 864785690750566444) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 53332287332425) (lf 119853881704520) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227907) (lf 1130511271360757822) (lf 3227907) (lf 3227907))) (node (node (lf 9961593097067841011718) (lf 139646433230859) (lf 7969759139746015428640) (lf 9961593097067841011718)) (node (lf 9076653868811560468630) (lf 119852807700532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859683) (lf 1117019159478976608) (lf 1859683) (lf 1859683)) (node (lf 3244337) (lf 7010438362724686807048) (lf 3244337) (lf 3244337))) (node (node (lf 10671579283) (lf 125351037239320) (lf 7453376409769309945894) (lf 10671579283)) (node (lf 5033730115) (lf 8043645207327418089526) (lf 5033730115) (lf 5033730115)) (node (lf 16712016101) (lf 1130485979774369812) (lf 16712016101) (lf 16712016101)) (node (lf 3514795) (lf 8781623031379431981064) (lf 3514795) (lf 3514795))) (node (node (lf 8338730055520019054755) (lf 136352327729216) (lf 1071978769453793374) (lf 8338730055520019054755)) (node (lf 99740291233317385788735498) (lf 1117012562409111610) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958517) (lf 1130525562998865952) (lf 958517) (lf 958517)) (node (lf 139647037456408) (lf 828744804740546580) (lf 139647037456408) (lf 139647037456408)))) (node (node (node (lf 13221798021) (lf 119856096297018) (lf 882806692101259286) (lf 13221798021)) (node (lf 1369129474381414416) (lf 8486367059599694495788) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1794139) (lf 116554675699796) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 1044942873542066244) (lf 3178765) (lf 3178765))) (node (node (lf 1812127763) (lf 704536) (lf 8560181050895361425440) (lf 1812127763)) (node (lf 1581245) (lf 116553870278708) (lf 1581245) (lf 1581245)) (node (lf 107598678076773038304280644) (lf 1130480481410842632) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473723) (lf 7453205256490795139080) (lf 3473723) (lf 3473723))) (node (node (lf 103364831690892) (lf 125355869110316) (lf 7453367404769078444074) (lf 103364831690892)) (node (lf 46734143692867) (lf 1144014369366655030) (lf 46734143692867) (lf 46734143692867)) (node (lf 69826438324327) (lf 1130493676490096662) (lf 69826438324327) (lf 69826438324327)) (node (lf 3285391) (lf 8191020978444014092300) (lf 3285391) (lf 3285391))) (node (node (lf 1324087979878400006) (lf 14227947604) (lf 7969903275824812474438) (lf 1324087979878400006)) (node (lf 6107603027) (lf 954868679756546112) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 1130500274633703462) (lf 16712130791) (lf 16712130791)) (node (lf 1105992) (lf 6272640663966070390804) (lf 1105992) (lf 1105992))))) (node (node (node (node (lf 286727) (lf 16644104312) (lf 7453340371076686266388) (lf 286727)) (node (lf 10994736881380117200906) (lf 17046683744) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 119311307530437) (lf 9371927879724791709760) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007675) (lf 1103509463463952426) (lf 1007675) (lf 1007675))) (node (node (lf 9195012228) (lf 125353654517832) (lf 8560262110191096102934) (lf 9195012228)) (node (lf 11363716796102272647188) (lf 981879282807259180) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6241869909) (lf 1144034160575987798) (lf 6241869909) (lf 6241869909)) (node (lf 3162395) (lf 1130534363252768862) (lf 3162395) (lf 3162395))) (node (node (lf 47832446984211) (lf 6442876952) (lf 855785095276511268) (lf 47832446984211)) (node (lf 864796144030826654) (lf 139646433148980) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61029808136231) (lf 972852294155173896) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342663) (lf 7231916385199915925512) (lf 3342663) (lf 3342663))) (node (node (lf 14966579355) (lf 12214403126) (lf 7969885249331675054128) (lf 14966579355)) (node (lf 98530627489893313900199942) (lf 1026926274868150330) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974931) (lf 1130496975293464602) (lf 974931) (lf 974931)) (node (lf 3416479) (lf 828752500785184780) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335431) (lf 1116987273641295879) (lf 7453178242589612261398) (lf 1335431)) (node (lf 11068532857727317475340) (lf 94564442865708) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 103367511432038939215052822) (lf 1035944469373550664) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14093884496544902398014) (lf 138001998348358) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 9887652990688889487364) (lf 1026940571136852058) (lf 7453376403172240179226) (lf 9887652990688889487364)) (node (lf 105015777091735) (lf 9371972904725949218860) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967062686) (lf 9371972930014716657754) (lf 14967062686) (lf 14967062686)) (node (lf 3309863) (lf 7453151213295266594824) (lf 3309863) (lf 3309863))) (node (node (lf 48929945346057) (lf 125351037042712) (lf 8560289139485441769508) (lf 48929945346057)) (node (lf 106115691323553) (lf 1144050653250650164) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870068535266394278) (lf 1130500272888872972) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490135) (lf 8191237149027105013768) (lf 3490135) (lf 3490135))) (node (node (lf 2885984291) (lf 15435874362) (lf 1044942878038360132) (lf 2885984291)) (node (lf 48933166948361) (lf 1035944469373550650) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023635) (lf 1130500274231050272) (lf 2023635) (lf 2023635)) (node (lf 9060286488) (lf 909828289194442764) (lf 9060286488) (lf 9060286488)))) (node (node (node (lf 4630618117) (lf 136348502523956) (lf 7453232285785140805654) (lf 4630618117)) (node (lf 11879702695) (lf 94564442914860) (lf 11879702695) (lf 11879702695)) (node (lf 48933972287513) (lf 7114326088) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293443) (lf 909831586588475454) (lf 3293443) (lf 3293443))) (node (node (lf 1433735) (lf 1144040758250029158) (lf 855785095008075808) (lf 1433735)) (node (lf 136352328261814) (lf 7114014772) (lf 136352328261814) (lf 136352328261814)) (node (lf 6913024067) (lf 1117018059967381604) (lf 6913024067) (lf 6913024067)) (node (lf 3391797) (lf 7969669054559328321544) (lf 3391797) (lf 3391797))) (node (node (lf 10805797013) (lf 1035953265466703896) (lf 8191264187117543702566) (lf 10805797013)) (node (lf 5570650179) (lf 9371810780636921724982) (lf 5570650179) (lf 5570650179)) (node (lf 61030076801099) (lf 1130496974890811412) (lf 61030076801099) (lf 61030076801099)) (node (lf 3424613) (lf 5682263784414951669772) (lf 3424613) (lf 3424613))) (node (node (lf 55528894275589) (lf 14630469704) (lf 7969885257028256448574) (lf 55528894275589)) (node (lf 1663117) (lf 7114326074) (lf 1663117) (lf 1663117)) (node (lf 2023543) (lf 1130496975964553252) (lf 2023543) (lf 2023543)) (node (lf 11543863340) (lf 7969669061156398088212) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 188423) (lf 9060565050) (lf 999900282413105174) (lf 188423)) (node (lf 106114751783085) (lf 954857684640268332) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232909905995) (lf 9150566961834990714964) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293453) (lf 909835984232333382) (lf 3293453) (lf 3293453))) (node (node (lf 10403094675) (lf 15435874328) (lf 8191327234213792120864) (lf 10403094675)) (node (lf 35738356244511) (lf 125351037042740) (lf 35738356244511) (lf 35738356244511)) (node (lf 128108474425541) (lf 1130485978969063432) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244351) (lf 828752500516749320) (lf 3244351) (lf 3244351))) (node (node (lf 2214846491) (lf 139649520484396) (lf 8560199070791429079082) (lf 2214846491)) (node (lf 15369543875) (lf 9371927874227233570870) (lf 15369543875) (lf 15369543875)) (node (lf 1648378493627318350) (lf 134702523662358) (lf 1648378493627318350) (lf 1648378493627318350)) (node (lf 3359091) (lf 6051207673089068548108) (lf 3359091) (lf 3359091))) (node (node (lf 100617059360931) (lf 786518) (lf 8781623065464292442182) (lf 100617059360931)) (node (lf 5839151123) (lf 1116998268757803072) (lf 5839151123) (lf 5839151123)) (node (lf 16577781943) (lf 1130512369261789222) (lf 16577781943) (lf 16577781943)) (node (lf 704523) (lf 7453232284685629177876) (lf 704523) (lf 704523))))) (node (node (node (node (lf 548875) (lf 17046683659) (lf 8781532965983954173972) (lf 548875)) (node (lf 95669055742090) (lf 139653278580836) (lf 95669055742090) (lf 95669055742090)) (node (lf 1098997070630109380) (lf 1116998268757999680) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 958557) (lf 1130507971886301232) (lf 958557) (lf 958557))) (node (node (lf 1138699) (lf 981901273039798283) (lf 7453205266386399789082) (lf 1138699)) (node (lf 34638307680279) (lf 1144008871808516140) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332690034767) (lf 139646433230934) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293467) (lf 828739306377019400) (lf 3293467) (lf 3293467))) (node (node (lf 84023517546408279781031942) (lf 100060390408216) (lf 999900283352629284) (lf 84023517546408279781031942)) (node (lf 9371810785588483047582) (lf 119853881704500) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 128108608643271) (lf 1130525561388253192) (lf 128108608643271) (lf 128108608643271)) (node (lf 3162443) (lf 882806691161735176) (lf 3162443) (lf 3162443))) (node (node (lf 8191210140627843104918) (lf 125356540198966) (lf 8191327243009885143088) (lf 8191210140627843104918)) (node (lf 98531217821735768159698950) (lf 1144019866924613690) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1007667) (lf 1130507970409906202) (lf 1007667) (lf 1007667)) (node (lf 3539325) (lf 7453232280287582666764) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1597579) (lf 100059182432267) (lf 828750302432985110) (lf 1597579)) (node (lf 95119232770189) (lf 1116987273641361452) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426882133) (lf 6443155528) (lf 66526426882133) (lf 66526426882133)) (node (lf 1148555360443678942) (lf 138002266783818) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1417357) (lf 119856096428122) (lf 7305649331493499338784) (lf 1417357)) (node (lf 105015642841239) (lf 1116987273641803820) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690051161) (lf 1117012562409242714) (lf 53332690051161) (lf 53332690051161)) (node (lf 3244331) (lf 8781316786604770230280) (lf 3244331) (lf 3244331))) (node (node (lf 10330573015638421438472) (lf 116554004594712) (lf 891813892429758502) (lf 10330573015638421438472)) (node (lf 106115288670369) (lf 981884780365168694) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870067985174806694) (lf 1130512367516958732) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490139) (lf 8191246156226359771144) (lf 3490139) (lf 3490139))) (node (node (lf 11476967587) (lf 12885491776) (lf 999907981276201030) (lf 11476967587)) (node (lf 12101460469257547055112) (lf 6443155514) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2056371) (lf 1130511269347491872) (lf 2056371) (lf 2056371)) (node (lf 119855827861528) (lf 7453376395475658784780) (lf 119855827861528) (lf 119855827861528)))) (node (node (node (lf 10000343173) (lf 139647305891892) (lf 7453250300183650320406) (lf 10000343173)) (node (lf 12819226795) (lf 1116987273641410604) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769369) (lf 125351439925320) (lf 66526963769369) (lf 66526963769369)) (node (lf 3449251) (lf 1130531062570352702) (lf 3449251) (lf 3449251))) (node (node (lf 2214731789) (lf 1144050653250650123) (lf 972878685319921696) (lf 2214731789)) (node (lf 34638576115739) (lf 105558888153140) (lf 34638576115739) (lf 34638576115739)) (node (lf 15504007363) (lf 137998776573974) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 828747002958528520) (lf 3522869) (lf 3522869))) (node (node (lf 12684845205) (lf 100067101294636) (lf 828759099868315690) (lf 12684845205)) (node (lf 14161584323) (lf 100062001168438) (lf 14161584323) (lf 14161584323)) (node (lf 109412288176133265261609034) (lf 1103489670777962516) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3457383) (lf 6272559594774731063308) (lf 3457383) (lf 3457383))) (node (node (lf 125905692565637) (lf 868424) (lf 8781560010671462629438) (lf 125905692565637)) (node (lf 5302214727) (lf 125351439925306) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 1130512369127571492) (lf 8121147447) (lf 8121147447)) (node (lf 12214951990) (lf 6272613642368306118676) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 1237127) (lf 139647037456442) (lf 7969876227838769135638) (lf 1237127)) (node (lf 105564995961004) (lf 1026915279751938092) (lf 105564995961004) (lf 105564995961004)) (node (lf 104576584825608357357961290) (lf 1144030862041153620) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260687) (lf 1044943973053694022) (lf 3260687) (lf 3260687))) (node (node (lf 14161240211) (lf 94561490010136) (lf 8781650066171335786528) (lf 14161240211)) (node (lf 69823216705591) (lf 116554004594740) (lf 69823216705591) (lf 69823216705591)) (node (lf 1099005867797004452) (lf 1130494775062216712) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3375425) (lf 7969732104954111623176) (lf 3375425) (lf 3375425))) (node (node (lf 2080595991) (lf 589876) (lf 8781623050071129653290) (lf 2080595991)) (node (lf 15369543813) (lf 8486529194683838267446) (lf 15369543813) (lf 15369543813)) (node (lf 17114718439) (lf 1130511268676403222) (lf 17114718439) (lf 17114718439)) (node (lf 3252619) (lf 7969669056758351577100) (lf 3252619) (lf 3252619))) (node (node (lf 819750800901554310) (lf 16643981398) (lf 8560289168072744091736) (lf 819750800901554310)) (node (lf 14295916691) (lf 8412670166292385923136) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583256) (lf 1130514568285077542) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 14630871130) (lf 7231889370199221420052) (lf 14630871130) (lf 14630871130))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567060275244) (lf 8560181044298291658772) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 16643981418) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232775721031) (lf 9371972915721065496640) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007229) (lf 909823890007081008) (lf 2007229) (lf 2007229))) (node (node (lf 614411) (lf 9060483158) (lf 7453277323980437848090) (lf 614411)) (node (lf 65425170161687) (lf 981879283881033772) (lf 65425170161687) (lf 65425170161687)) (node (lf 52232909938767) (lf 1144050653250650198) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277089) (lf 8559919828922833928200) (lf 3277089) (lf 3277089))) (node (node (lf 100065692762246) (lf 6442926104) (lf 8191237164420267802660) (lf 100065692762246)) (node (lf 1441187619047604256) (lf 126450683084852) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 128108608413863) (lf 1103463281961631756) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342667) (lf 999900281473581064) (lf 3342667) (lf 3342667))) (node (node (lf 10625612834976808763408) (lf 139650191573046) (lf 909831590682116158) (lf 10625612834976808763408)) (node (lf 126457193447558) (lf 6443040826) (lf 126457193447558) (lf 126457193447558)) (node (lf 111830139851395718072385586) (lf 1130514567479771162) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3441023) (lf 8560054939110678544396) (lf 3441023) (lf 3441023)))) (node (node (node (lf 7158066364012550996100) (lf 116557292929076) (lf 7969714098252183502870) (lf 7158066364012550996100)) (node (lf 103915728511117) (lf 8043600165833586163756) (lf 103915728511117) (lf 103915728511117)) (node (lf 53332287348761) (lf 136347495612488) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162371) (lf 134705074077790) (lf 3162371) (lf 3162371))) (node (node (lf 253963) (lf 1144034160575987723) (lf 7453232291282698944544) (lf 253963)) (node (lf 9076653869361651925158) (lf 100061329932340) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12986944728738600517664) (lf 125351439925344) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3440941) (lf 6124994647185017716744) (lf 3440941) (lf 3440941))) (node (node (lf 10404224882845061103626) (lf 125351037157400) (lf 7453340380972290916390) (lf 10404224882845061103626)) (node (lf 869299194036617376) (lf 1116992771199549494) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 66527500755017) (lf 1103500665357533196) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375457) (lf 8560199052099731406856) (lf 3375457) (lf 3375457))) (node (node (lf 12013854883) (lf 12885688384) (lf 999910180299456586) (lf 12013854883)) (node (lf 58829979607107) (lf 119853210615866) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224480056518695862450) (lf 1103492970118201376) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 126452897726488) (lf 8560262104693537964044) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 11074117765) (lf 9060286522) (lf 7453277321781414592534) (lf 11074117765)) (node (lf 16040583343) (lf 864785692227010604) (lf 16040583343) (lf 16040583343)) (node (lf 16644776148) (lf 136347495776328) (lf 16644776148) (lf 16644776148)) (node (lf 3211529) (lf 1103492972534120516) (lf 3211529) (lf 3211529))) (node (node (lf 3288604689) (lf 475160) (lf 8560172043696106668064) (lf 3288604689)) (node (lf 11585104751532957909018) (lf 1035933474257109044) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 55531981545509) (lf 138001460928574) (lf 55531981545509) (lf 55531981545509)) (node (lf 3522871) (lf 8559982879317617229832) (lf 3522871) (lf 3522871))) (node (node (lf 12684894349) (lf 116559775957036) (lf 909828291207708714) (lf 12684894349)) (node (lf 15235342531) (lf 954863183003811894) (lf 15235342531) (lf 15235342531)) (node (lf 7315742821) (lf 1130525562193559572) (lf 7315742821) (lf 7315742821)) (node (lf 3457387) (lf 7231790286609372577804) (lf 3457387) (lf 3457387))) (node (node (lf 125355399856260) (lf 119860995244116) (lf 8560181070686570725444) (lf 125355399856260)) (node (lf 7449731143) (lf 1144040757645852730) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 1103500666968145956) (lf 7986798679) (lf 7986798679)) (node (lf 12885426183) (lf 7969714097152671875092) (lf 12885426183) (lf 12885426183)))) (node (node (node (lf 40133852209157) (lf 105558888153099) (lf 7969885235038023893014) (lf 40133852209157)) (node (lf 3557187603) (lf 1144008871808401452) (lf 3557187603) (lf 3557187603)) (node (lf 122610245066955) (lf 9371972926716181774420) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195157) (lf 1103500669518282826) (lf 3195157) (lf 3195157))) (node (node (lf 10182836929063844724740) (lf 94564442800152) (lf 828755800930730020) (lf 10182836929063844724740)) (node (lf 11732696719070832541726) (lf 1035944469373550644) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1892455) (lf 138001058430984) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 7231871349203642138632) (lf 3522881) (lf 3522881))) (node (node (lf 6375596055) (lf 786484) (lf 909828291610361904) (lf 6375596055)) (node (lf 43435608825923) (lf 9371981917422762115126) (lf 43435608825923) (lf 43435608825923)) (node (lf 139654017630382) (lf 1130522263792844822) (lf 139654017630382) (lf 139654017630382)) (node (lf 3449251) (lf 7010456379322219577356) (lf 3449251) (lf 3449251))) (node (node (lf 8486322024707295297670) (lf 126458467762266) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132995625029) (lf 981890277923536960) (lf 51132995625029) (lf 51132995625029)) (node (lf 1121531563521933528) (lf 1130500274902138922) (lf 1121531563521933528) (lf 1121531563521933528)) (node (lf 1138784) (lf 8781442893991406600212) (lf 1138784) (lf 1138784)))))) (node (node (node (node (node (lf 155653) (lf 15435874315) (lf 972878684514615316) (lf 155653)) (node (lf 10994520700901422022666) (lf 15435874400) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 102762974708232082422267924) (lf 8412697187890150195264) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1040507) (lf 1103492970789290026) (lf 1040507) (lf 1040507))) (node (node (lf 9740205143286557491204) (lf 119856096297032) (lf 8560199059796312801302) (lf 9740205143286557491204)) (node (lf 12282388627) (lf 954857686116761644) (lf 12282388627) (lf 12282388627)) (node (lf 1126021967331803290) (lf 1026940568519524438) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293463) (lf 1103509466550960216) (lf 3293463) (lf 3293463))) (node (node (lf 1237015) (lf 4832264216) (lf 7453277329477995986980) (lf 1237015)) (node (lf 140200686117023) (lf 125351037157428) (lf 140200686117023) (lf 140200686117023)) (node (lf 57731273252903) (lf 1130512367248523272) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227975) (lf 7453250292487068925960) (lf 3227975) (lf 3227975))) (node (node (lf 14966595743) (lf 17046683700) (lf 7969876242132420296752) (lf 14966595743)) (node (lf 56630687899719) (lf 105558888153146) (lf 56630687899719) (lf 56630687899719)) (node (lf 15973810352) (lf 1130491477735243802) (lf 15973810352) (lf 15973810352)) (node (lf 3219847) (lf 7305631306099873546252) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597573) (lf 94565113888775) (lf 8560262109091584475156) (lf 1597573)) (node (lf 26941055082509) (lf 94562832252972) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232641372183) (lf 9372062987713613070400) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826438225983) (lf 138001461477438) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1155085) (lf 136348770959446) (lf 972878684917268506) (lf 1155085)) (node (lf 101717107957927) (lf 8486529189186280128556) (lf 101717107957927) (lf 101717107957927)) (node (lf 105785658223678075989245982) (lf 1144034160576036954) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211559) (lf 828743704423596040) (lf 3211559) (lf 3211559))) (node (node (lf 48929945346069) (lf 5771952152) (lf 8191327236412815376420) (lf 48929945346069)) (node (lf 106115691421873) (lf 1144040757645852724) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407143297191) (lf 1130493675819008012) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539285) (lf 8191210127429340741640) (lf 3539285) (lf 3539285))) (node (node (lf 12886220958) (lf 14630469690) (lf 909834889216999492) (lf 12886220958)) (node (lf 48933166964745) (lf 981901273039798330) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007219) (lf 1130493677161185312) (lf 2007219) (lf 2007219)) (node (lf 1105944) (lf 855785093665898508) (lf 1105944) (lf 1105944)))) (node (node (node (lf 4630585349) (lf 9328918580) (lf 7969732112650693017622) (lf 4630585349)) (node (lf 846771849111306380) (lf 94562832302124) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 66526963769429) (lf 1117012562409111624) (lf 66526963769429) (lf 66526963769429)) (node (lf 3252619) (lf 1130512370872401982) (lf 3252619) (lf 3252619))) (node (node (lf 1302667) (lf 1117018060974129252) (lf 7305703374689027883040) (lf 1302667)) (node (lf 136902151184567) (lf 6442926132) (lf 136902151184567) (lf 136902151184567)) (node (lf 6913040483) (lf 136347495776352) (lf 6913040483) (lf 6913040483)) (node (lf 3260721) (lf 7231799291609604079624) (lf 3260721) (lf 3260721))) (node (node (lf 14698143899) (lf 7114326040) (lf 7969885243834116915238) (lf 14698143899)) (node (lf 5033746499) (lf 8412580088802280210486) (lf 5033746499) (lf 5033746499)) (node (lf 61030211084363) (lf 1130491477332590612) (lf 61030211084363) (lf 61030211084363)) (node (lf 3539297) (lf 8560289124092278980616) (lf 3539297) (lf 3539297))) (node (node (lf 1351717) (lf 139650862661696) (lf 7453367415764194721854) (lf 1351717)) (node (lf 14698504387) (lf 1144034160575987770) (lf 14698504387) (lf 14698504387)) (node (lf 2040053) (lf 1130531060557086752) (lf 2040053) (lf 2040053)) (node (lf 11543085063) (lf 7010438369321756573716) (lf 11543085063) (lf 11543085063)))) (node (node (node (lf 7231862348606289805445) (lf 125351036928011) (lf 891813891356016662) (lf 7231862348606289805445)) (node (lf 167129056116752) (lf 864785693569187884) (lf 167129056116752) (lf 167129056116752)) (node (lf 52233044189259) (lf 1117009263874195540) (lf 52233044189259) (lf 52233044189259)) (node (lf 3195149) (lf 1103509465208782916) (lf 3195149) (lf 3195149))) (node (node (lf 3422773267) (lf 14630469656) (lf 8191264183819008819232) (lf 3422773267)) (node (lf 1548461) (lf 5771952180) (lf 1548461) (lf 1548461)) (node (lf 107598678076773038304280612) (lf 1103463281693196296) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506491) (lf 7969714090555602108424) (lf 3506491) (lf 3506491))) (node (node (lf 103364428988556) (lf 126455380754476) (lf 7453376411968333201450) (lf 103364428988556)) (node (lf 55531042054213) (lf 981884780768084022) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076833871) (lf 1130494776001740822) (lf 61030076833871) (lf 61030076833871)) (node (lf 3309935) (lf 8559955859918876213260) (lf 3309935) (lf 3309935))) (node (node (lf 1324114368157466630) (lf 136353669906516) (lf 8560199086184591867974) (lf 1324114368157466630)) (node (lf 5704933443) (lf 105558888218688) (lf 5704933443) (lf 5704933443)) (node (lf 16712130743) (lf 138001058676774) (lf 16712130743) (lf 16712130743)) (node (lf 14228185172) (lf 6494001592850987663380) (lf 14228185172) (lf 14228185172))))) (node (node (node (node (lf 548871) (lf 16643981323) (lf 7969849205141493235732) (lf 548871)) (node (lf 96218878664867) (lf 126459138850916) (lf 96218878664867) (lf 96218878664867)) (node (lf 119311307530389) (lf 1026926274868412480) (lf 119311307530389) (lf 119311307530389)) (node (lf 2089211) (lf 1130531061228175402) (lf 2089211) (lf 2089211))) (node (node (lf 9195012228) (lf 126452897726536) (lf 8781623039076013375510) (lf 9195012228)) (node (lf 1387172460461588500) (lf 94564443144236) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510321749) (lf 125351037239382) (lf 6510321749) (lf 6510321749)) (node (lf 3195163) (lf 1130534363923857512) (lf 3195163) (lf 3195163))) (node (node (lf 84022336846697872777953286) (lf 125351036878872) (lf 882806693040783396) (lf 84022336846697872777953286)) (node (lf 1144019871287656622) (lf 119853210615860) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 108203214782563847118798918) (lf 1103500665089097736) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424585) (lf 7453277314084833198088) (lf 3424585) (lf 3424585))) (node (node (lf 12819095703) (lf 116560447045686) (lf 8560181059691454447664) (lf 12819095703)) (node (lf 98531217785703672605851654) (lf 1035933474257109050) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974899) (lf 1130500273828397082) (lf 974899) (lf 974899)) (node (lf 3441021) (lf 7453223273088327909388) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1597575) (lf 1116987274648551468) (lf 7969687076654419230742) (lf 1597575)) (node (lf 97318390292645) (lf 1026915279751774252) (lf 97318390292645) (lf 97318390292645)) (node (lf 1777753) (lf 1117009263874179144) (lf 1777753) (lf 1777753)) (node (lf 14093884496544365527102) (lf 111063023394890) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1206988890464952330) (lf 1035947770123173978) (lf 8191264180520473935898) (lf 1206988890464952330)) (node (lf 101717107859607) (lf 1035922479409578028) (lf 101717107859607) (lf 101717107859607)) (node (lf 139652943790238) (lf 1035947768177016922) (lf 139652943790238) (lf 139652943790238)) (node (lf 3326247) (lf 7969660047360073564168) (lf 3326247) (lf 3326247))) (node (node (lf 18143619751945) (lf 126450682888216) (lf 7453250308979743342630) (lf 18143619751945)) (node (lf 106115557171377) (lf 864791188308705334) (lf 106115557171377) (lf 106115557171377)) (node (lf 8781695141208057757862) (lf 138001058463756) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359067) (lf 8560172030501967134728) (lf 3359067) (lf 3359067))) (node (node (lf 2886000675) (lf 868410) (lf 1071964475802632260) (lf 2886000675)) (node (lf 57729259970569) (lf 1117009263874179130) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023603) (lf 134702523744288) (lf 2023603) (lf 2023603)) (node (lf 9328721944) (lf 972878683977744396) (lf 9328721944) (lf 9328721944)))) (node (node (node (lf 4630683653) (lf 136347495333899) (lf 7969741119849947774998) (lf 4630683653)) (node (lf 12819243183) (lf 1026915279751823404) (lf 12819243183) (lf 12819243183)) (node (lf 66526426865689) (lf 136347495694408) (lf 66526426865689) (lf 66526426865689)) (node (lf 3318163) (lf 1130514569895690302) (lf 3318163) (lf 3318163))) (node (node (lf 1433759) (lf 1144040757645852683) (lf 882806692772347936) (lf 1433759)) (node (lf 16644513974) (lf 136347495383092) (lf 16644513974) (lf 16644513974)) (node (lf 15504023779) (lf 1144039658134257764) (lf 15504023779) (lf 15504023779)) (node (lf 3424565) (lf 8191029983444245594120) (lf 3424565) (lf 3424565))) (node (node (lf 10805797005) (lf 125351439925272) (lf 8560262118987189125158) (lf 10805797005)) (node (lf 6644392003) (lf 954863182198407222) (lf 6644392003) (lf 6644392003)) (node (lf 61030076801067) (lf 1130500273425743892) (lf 61030076801067) (lf 61030076801067)) (node (lf 3457381) (lf 5903624713299868942348) (lf 3457381) (lf 3457381))) (node (node (lf 10773348923200854310916) (lf 786504) (lf 8191246185913173721150) (lf 10773348923200854310916)) (node (lf 13624713357) (lf 136347495694394) (lf 13624713357) (lf 13624713357)) (node (lf 8523817079) (lf 1130500274499485732) (lf 8523817079) (lf 8523817079)) (node (lf 1105972) (lf 8559964871516177481748) (lf 1105972) (lf 1105972)))) (node (node (node (lf 319495) (lf 7114014731) (lf 7453340372176197894166) (lf 319495)) (node (lf 11879702701) (lf 94563771940908) (lf 11879702701) (lf 11879702701)) (node (lf 52232909905947) (lf 9371927890719907987540) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162383) (lf 1130514570432561222) (lf 3162383) (lf 3162383))) (node (node (lf 10403111059) (lf 868376) (lf 8560262115688654241824) (lf 10403111059)) (node (lf 69823350956091) (lf 126450682888244) (lf 69823350956091) (lf 69823350956091)) (node (lf 125909316706469) (lf 1130488177992351752) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277119) (lf 7010501413119470108680) (lf 3277119) (lf 3277119))) (node (node (lf 2214846487) (lf 12214255668) (lf 8781559999676346351658) (lf 2214846487)) (node (lf 125908377182403) (lf 1026920777310273590) (lf 125908377182403) (lf 125908377182403)) (node (lf 1648386740300103758) (lf 138001058545686) (lf 1648386740300103758) (lf 1648386740300103758)) (node (lf 3391859) (lf 6124994649384040972300) (lf 3391859) (lf 3391859))) (node (node (lf 127005338427555) (lf 15301640278) (lf 8781695123058330501190) (lf 127005338427555)) (node (lf 6107586627) (lf 1144019866924679232) (lf 6107586627) (lf 6107586627)) (node (lf 2039929) (lf 909818392046288934) (lf 2039929) (lf 2039929)) (node (lf 1138774) (lf 8781397857995132813332) (lf 1138774) (lf 1138774))))) (node (node (node (node (lf 286739) (lf 17046790270) (lf 7453376399873705295892) (lf 286739)) (node (lf 94569476931722) (lf 15435907174) (lf 94569476931722) (lf 94569476931722)) (node (lf 1098997070630109332) (lf 1144019866924875840) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 893021) (lf 1130512369932877872) (lf 893021) (lf 893021))) (node (node (lf 106507) (lf 1117009263874179083) (lf 7453223280784909303834) (lf 106507)) (node (lf 30239992635415) (lf 981879283209945132) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825498701915) (lf 125351439925334) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178785) (lf 7305541231908302716936) (lf 3178785) (lf 3178785))) (node (node (lf 100615985488019) (lf 100062001020952) (lf 7453340379872779288612) (lf 100615985488019)) (node (lf 1144019320927797406) (lf 1117012562409111604) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 131407277777095) (lf 1103509461182251016) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195211) (lf 891813890416492552) (lf 3195211) (lf 3195211))) (node (node (lf 1318945) (lf 126456051843126) (lf 8560262124484747264048) (lf 1318945)) (node (lf 13356253318) (lf 116553870278714) (lf 13356253318) (lf 13356253318)) (node (lf 811091) (lf 1130511268944838682) (lf 811091) (lf 811091)) (node (lf 3359103) (lf 828755799320117260) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1335443) (lf 3892740107) (lf 7231844335302459260950) (lf 1335443)) (node (lf 103915460059277) (lf 1144008871808237612) (lf 103915460059277) (lf 103915460059277)) (node (lf 48934106603545) (lf 125351037157448) (lf 48934106603545) (lf 48934106603545)) (node (lf 1148555360443678910) (lf 134704671424600) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 139271) (lf 1117012562409111563) (lf 7969732118148251156512) (lf 139271)) (node (lf 105015642742935) (lf 1144008871808679980) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690051105) (lf 1144034160576118874) (lf 53332690051105) (lf 53332690051105)) (node (lf 3260715) (lf 5682272789415183171592) (lf 3260715) (lf 3260715))) (node (node (lf 1269787) (lf 1117009263874179096) (lf 909828290939273254) (lf 1269787)) (node (lf 869299194305118384) (lf 1026920777309962294) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1908841) (lf 909804098395127820) (lf 1908841) (lf 1908841)) (node (lf 3539291) (lf 8560181037701221892104) (lf 3539291) (lf 3539291))) (node (node (lf 12013838499) (lf 116561118134336) (lf 1044943977549987910) (lf 12013838499)) (node (lf 12101532535098123517960) (lf 7114244154) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1859795) (lf 1103490771094913056) (lf 1859795) (lf 1859795)) (node (lf 119852807421963) (lf 7969885229540465754124) (lf 119852807421963) (lf 119852807421963)))) (node (node (node (lf 11074084997) (lf 100059450884107) (lf 7969759134248457289750) (lf 11074084997)) (node (lf 16040452267) (lf 1144008871808286764) (lf 16040452267) (lf 16040452267)) (node (lf 66526426767385) (lf 1117018059967332424) (lf 66526426767385) (lf 66526426767385)) (node (lf 3547567) (lf 1130534361105285182) (lf 3547567) (lf 3547567))) (node (node (lf 3288473613) (lf 11543085080) (lf 999900283084193824) (lf 3288473613)) (node (lf 34638576050203) (lf 981890277923356724) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007331) (lf 137999045009434) (lf 15504007331) (lf 15504007331)) (node (lf 3359031) (lf 7305604282303086018568) (lf 3359031) (lf 3359031))) (node (node (lf 12684845197) (lf 11543199788) (lf 7453277332776530870314) (lf 12684845197)) (node (lf 15235326147) (lf 1026920777310076982) (lf 15235326147) (lf 15235326147)) (node (lf 109412288176133265261609002) (lf 1130512368053829652) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3359083) (lf 6493920523659648335884) (lf 3359083) (lf 3359083))) (node (node (lf 94569074278532) (lf 16643981384) (lf 8191327250706466537534) (lf 94569074278532)) (node (lf 6375989323) (lf 1144039658134208570) (lf 6375989323) (lf 6375989323)) (node (lf 8523800679) (lf 909817292534661156) (lf 8523800679) (lf 8523800679)) (node (lf 1105978) (lf 828750302298767380) (lf 1105978) (lf 1105978)))) (node (node (node (lf 1368199) (lf 139647305891898) (lf 8560172038198548529174) (lf 1368199)) (node (lf 1466419) (lf 1035922479140896812) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 8486529211176512684116) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293455) (lf 1103509465343000646) (lf 3293455) (lf 3293455))) (node (node (lf 7748434236364146507923) (lf 94562832187416) (lf 7453232293481722200100) (lf 7748434236364146507923)) (node (lf 11732417495893935570974) (lf 981901273039798324) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 9003056068993060733092) (lf 1130496974085505032) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408193) (lf 8191093033839028895752) (lf 3408193) (lf 3408193))) (node (node (lf 4228112411) (lf 14227767348) (lf 855785096081817648) (lf 4228112411)) (node (lf 125908377182341) (lf 1026920777712959542) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911023) (lf 1130512368188047382) (lf 16040911023) (lf 16040911023)) (node (lf 3375481) (lf 8559964867118130970636) (lf 3375481) (lf 3375481))) (node (node (lf 1035923583015338118) (lf 17046683734) (lf 8781695132953935151192) (lf 1035923583015338118)) (node (lf 14698569923) (lf 954868681233039424) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988130267224) (lf 1130525563401519142) (lf 1693419988130267224) (lf 1693419988130267224)) (node (lf 786439) (lf 7453250299084138692628) (lf 786439) (lf 786439))))) (node (node (node (node (lf 1106053) (lf 94567328710700) (lf 8781541973183208931348) (lf 1106053)) (node (lf 26941055131661) (lf 17046683754) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775720983) (lf 9150620994035402981440) (lf 52232775720983) (lf 52232775720983)) (node (lf 16779215036) (lf 1130514568956166192) (lf 16779215036) (lf 16779215036))) (node (node (lf 1155211) (lf 125353654517846) (lf 855785094605422618) (lf 1155211)) (node (lf 65424633159703) (lf 9150566939844758159404) (lf 65424633159703) (lf 65424633159703)) (node (lf 69825364451415) (lf 1026940568519573594) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178789) (lf 5534689829625983565832) (lf 3178789) (lf 3178789))) (node (node (lf 100066162565254) (lf 125351036928024) (lf 7969885242734605287460) (lf 100066162565254)) (node (lf 175926223028272) (lf 136347495694388) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143526599) (lf 1130484879725854732) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391829) (lf 1044936277747367944) (lf 3391829) (lf 3391829))) (node (node (lf 10625756950164884619280) (lf 12885426234) (lf 972881985465417790) (lf 10625756950164884619280)) (node (lf 48933166964805) (lf 125351037042746) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023669) (lf 1130525562596212762) (lf 2023669) (lf 2023669)) (node (lf 3506559) (lf 828759097855049740) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1089541) (lf 5771788299) (lf 8560009908611962896406) (lf 1089541)) (node (lf 103915460010125) (lf 8412535047308448284716) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526426882121) (lf 139646433149000) (lf 66526426882121) (lf 66526426882121)) (node (lf 3187075) (lf 138003608961118) (lf 3187075) (lf 3187075))) (node (node (lf 647179) (lf 1144034161448697946) (lf 7969741125347505913888) (lf 647179)) (node (lf 9076653869361651925142) (lf 4832313396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457348640) (lf 1117018059967332448) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3457325) (lf 6272568599774962565128) (lf 3457325) (lf 3457325))) (node (node (lf 10404368998033136959498) (lf 136347495612440) (lf 7453367402570055188518) (lf 10404368998033136959498)) (node (lf 869298094524989600) (lf 1144014369366425654) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 66527500738633) (lf 1130525561656688652) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408225) (lf 8781559980984648679432) (lf 3408225) (lf 3408225))) (node (node (lf 15235080355) (lf 125357211287616) (lf 999917876880851032) (lf 15235080355)) (node (lf 12175256455500754599946) (lf 1026940568519524410) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 991349) (lf 909815093914058784) (lf 991349) (lf 991349)) (node (lf 9060565016) (lf 8781623033578455236620) (lf 9060565016) (lf 9060565016)))) (node (node (node (lf 13221601413) (lf 5771837451) (lf 7969786155846221561878) (lf 13221601413)) (node (lf 8781505959783715651750) (lf 8043645201829859950636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16644776148) (lf 139646433312840) (lf 16644776148) (lf 16644776148)) (node (lf 3227913) (lf 1130514570298343492) (lf 3227913) (lf 3227913))) (node (node (lf 1204243) (lf 12885426200) (lf 7453376406470775062560) (lf 1204243)) (node (lf 11585104751532957843482) (lf 105560230330420) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 59930430971973) (lf 138002266234954) (lf 59930430971973) (lf 59930430971973)) (node (lf 3359035) (lf 828750301493461000) (lf 3359035) (lf 3359035))) (node (node (lf 12684796045) (lf 11543429164) (lf 972878685991010346) (lf 12684796045)) (node (lf 14161633475) (lf 8412670160794827784246) (lf 14161633475) (lf 14161633475)) (node (lf 7315742765) (lf 1130534358286712852) (lf 7315742765) (lf 7315742765)) (node (lf 3162479) (lf 7305577262904345001996) (lf 3162479) (lf 3162479))) (node (node (lf 1026915284114751620) (lf 14227865684) (lf 8191327254005001420868) (lf 1026915284114751620)) (node (lf 7449862223) (lf 136347495776314) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 1130525563267301412) (lf 7986798647) (lf 7986798647)) (node (lf 12886007872) (lf 8560009907512451268628) (lf 12886007872) (lf 12886007872)))) (node (node (node (lf 40133852274697) (lf 1116998270033264704) (lf 8191246163922941165590) (lf 40133852274697)) (node (lf 3959873587) (lf 954857684774584364) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066907) (lf 1035944469642133588) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 1130525565817438282) (lf 3162391) (lf 3162391))) (node (node (lf 10182981044251920580612) (lf 1026915279751708696) (lf 7453250307880231714852) (lf 10182981044251920580612)) (node (lf 106115691372719) (lf 1117009263874179124) (lf 106115691372719) (lf 106115691372719)) (node (lf 57731273482279) (lf 1130507969201946632) (lf 57731273482279) (lf 57731273482279)) (node (lf 3547567) (lf 7305658325498614562824) (lf 3547567) (lf 3547567))) (node (node (lf 6375858207) (lf 15301640244) (lf 972878686393663536) (lf 6375858207)) (node (lf 47833655337027) (lf 1144014369366818870) (lf 47833655337027) (lf 47833655337027)) (node (lf 1958121) (lf 1130525562327777302) (lf 1958121) (lf 1958121)) (node (lf 3473785) (lf 7453178237092054122508) (lf 3473785) (lf 3473785))) (node (node (lf 1400875) (lf 14630600794) (lf 1400875) (lf 1400875)) (node (lf 51132995624981) (lf 1026926274868330560) (lf 51132995624981) (lf 51132995624981)) (node (lf 1121531563521933496) (lf 138001058709546) (lf 1121531563521933496) (lf 1121531563521933496)) (node (lf 15301927012) (lf 855785094202769428) (lf 15301927012) (lf 15301927012)))))) (node (node (node (node (node (lf 286725) (lf 1106026) (lf 1044936278552674324) (lf 286725)) (node (lf 10994736873683535806474) (lf 868448) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 102762974726246480931749908) (lf 981890278997311552) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007723) (lf 1130514568553513002) (lf 1007723) (lf 1007723))) (node (node (lf 9740205143287027277830) (lf 9060483144) (lf 8781559988681230073878) (lf 9740205143287027277830)) (node (lf 1387172460461703204) (lf 9150539918246993887276) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1126020317460381850) (lf 119853881704534) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326231) (lf 1130534362850115672) (lf 3326231) (lf 3326231))) (node (node (lf 47830836387863) (lf 116553870114840) (lf 7969786163542802956324) (lf 47830836387863)) (node (lf 140200551833775) (lf 7114244148) (lf 140200551833775) (lf 140200551833775)) (node (lf 61029808365607) (lf 1103492968507588616) (lf 61029808365607) (lf 61029808365607)) (node (lf 3260743) (lf 7969759126551875895304) (lf 3260743) (lf 3260743))) (node (node (lf 10671579287) (lf 12214288438) (lf 8560172052492199690288) (lf 10671579287)) (node (lf 56630151012419) (lf 981890277923356730) (lf 56630151012419) (lf 56630151012419)) (node (lf 1007735) (lf 1130493676758532122) (lf 1007735) (lf 1007735)) (node (lf 3375485) (lf 7453205258689818394636) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1138823) (lf 94567060553772) (lf 8781623037976501747732) (lf 1138823)) (node (lf 59926672416805) (lf 94563771777068) (lf 59926672416805) (lf 59926672416805)) (node (lf 103367511432038939215151174) (lf 116554675683400) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14093884496544902529118) (lf 134703329247300) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 9887652990688889487364) (lf 139646433148939) (lf 7453340374375221149722) (lf 9887652990688889487364)) (node (lf 101717107957911) (lf 1026915280154820652) (lf 101717107957911) (lf 101717107957911)) (node (lf 140202699612319) (lf 8486529214475047567450) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227943) (lf 7010429355525432049672) (lf 3227943) (lf 3227943))) (node (node (lf 18143619768329) (lf 119852807815192) (lf 8560262117887677497380) (lf 18143619768329)) (node (lf 106115691389105) (lf 136347495776308) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805189808295) (lf 1130494775330652172) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359063) (lf 7305793433487435923464) (lf 3359063) (lf 3359063))) (node (node (lf 1335331) (lf 786490) (lf 972885284000301124) (lf 1335331)) (node (lf 57729259986953) (lf 116554675683386) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056439) (lf 1130494776672829472) (lf 2056439) (lf 2056439)) (node (lf 196619) (lf 882806691430170636) (lf 196619) (lf 196619)))) (node (node (node (lf 1409392645) (lf 125351036878859) (lf 8560027923010472411158) (lf 1409392645)) (node (lf 846773498580074636) (lf 94563771826220) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 53332287332377) (lf 1144034160575987784) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260675) (lf 909831586185822270) (lf 3260675) (lf 3260675))) (node (node (lf 1433739) (lf 1117018059967332363) (lf 7453277327278972731424) (lf 1433739)) (node (lf 12886417590) (lf 125351036928052) (lf 12886417590) (lf 12886417590)) (node (lf 7181475939) (lf 1144050653250650208) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 7305586267904576503816) (lf 3309873) (lf 3309873))) (node (node (lf 14698111123) (lf 136347495694360) (lf 8560181054193896308774) (lf 14698111123)) (node (lf 5570617411) (lf 8486367065097252634678) (lf 5570617411) (lf 5570617411)) (node (lf 61030211084331) (lf 1130493676355878932) (lf 61030211084331) (lf 61030211084331)) (node (lf 3375461) (lf 8781650052977196253192) (lf 3375461) (lf 3375461))) (node (node (lf 55528894275619) (lf 14227767368) (lf 7969876249829001691198) (lf 55528894275619)) (node (lf 119860392116362) (lf 125351037239354) (lf 119860392116362) (lf 119860392116362)) (node (lf 2007269) (lf 1130534359092019232) (lf 2007269) (lf 2007269)) (node (lf 11543830572) (lf 7305586274501646270484) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 1105927) (lf 125353654517818) (lf 909828289865531414) (lf 1105927)) (node (lf 1369129474381414416) (lf 9150449846254446313516) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 52233044189211) (lf 981901273442500692) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244301) (lf 1130531062973005892) (lf 3244301) (lf 3244301))) (node (node (lf 5570256915) (lf 786456) (lf 8560199065293870940192) (lf 5570256915)) (node (lf 1564735) (lf 119852807815220) (lf 1564735) (lf 1564735)) (node (lf 107598678058756990325784612) (lf 1130484879457419272) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522875) (lf 8191075019440519381000) (lf 3522875) (lf 3522875))) (node (node (lf 103364831641740) (lf 11543593004) (lf 7969903260431649685546) (lf 103364831641740)) (node (lf 11953940559313576148996) (lf 8412697182392592056374) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 69826438324303) (lf 1130496975025029142) (lf 69826438324303) (lf 69826438324303)) (node (lf 3342703) (lf 8781316788803793485836) (lf 3342703) (lf 3342703))) (node (node (lf 1324114369164140550) (lf 139652204838996) (lf 8191327255104513048646) (lf 1324114369164140550)) (node (lf 6107619411) (lf 105559559307328) (lf 6107619411) (lf 6107619411)) (node (lf 17114783975) (lf 1130507971215212582) (lf 17114783975) (lf 17114783975)) (node (lf 14228217940) (lf 828753600833699860) (lf 14228217940) (lf 14228217940))))) (node (node (node (node (lf 155659) (lf 16644137080) (lf 7453367392674450538516) (lf 155659)) (node (lf 783720904639398026) (lf 15301689444) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 117112149942421) (lf 1035933474257371200) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056411) (lf 1130534359763107882) (lf 2056411) (lf 2056411))) (node (node (lf 9195012228) (lf 9060565064) (lf 8560289131788860375062) (lf 9195012228)) (node (lf 1499191) (lf 1026915279752052780) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 7114326102) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 5460866824533992112136) (lf 3244315) (lf 3244315))) (node (node (lf 84023517438318590189256710) (lf 7113965592) (lf 891813892295540772) (lf 84023517438318590189256710)) (node (lf 1144019871287656606) (lf 1026940568519524404) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 108203214782563847118798886) (lf 972852294557827080) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457353) (lf 7969786148149640167432) (lf 3457353) (lf 3457353))) (node (node (lf 14966579351) (lf 119858981978166) (lf 7969903263730184568880) (lf 14966579351)) (node (lf 98531217821732469624815622) (lf 105560230330426) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1007715) (lf 134702523695130) (lf 1007715) (lf 1007715)) (node (lf 3473789) (lf 7969732107153134878732) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1204363) (lf 1116987274916986924) (lf 6051252714582900473878) (lf 1204363)) (node (lf 97318390292621) (lf 1035922479140732972) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332287348821) (lf 1144030862041055304) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310257855) (lf 134703731900490) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1206988890263601156) (lf 1035947770391609434) (lf 8781559990880253329434) (lf 1206988890263601156)) (node (lf 135802102669463) (lf 9150620983040286703660) (lf 135802102669463) (lf 135802102669463)) (node (lf 17047478430) (lf 9150621008329054142554) (lf 17047478430) (lf 17047478430)) (node (lf 3162411) (lf 8191020976244990836744) (lf 3162411) (lf 3162411))) (node (node (lf 48929945329673) (lf 136347495497752) (lf 7453277330577507614758) (lf 48929945329673)) (node (lf 106115557171361) (lf 100060390441014) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076843046387410583718) (lf 1130507969470382092) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391835) (lf 7453376393276635529224) (lf 3391835) (lf 3391835))) (node (node (lf 3422904355) (lf 16643981370) (lf 909835988728627270) (lf 3422904355)) (node (lf 57730333745161) (lf 1144030862041055290) (lf 57730333745161) (lf 57730333745161)) (node (lf 2056419) (lf 138001058627616) (lf 2056419) (lf 2056419)) (node (lf 9060401176) (lf 7453340366678639755276) (lf 9060401176) (lf 9060401176)))) (node (node (node (lf 4630814725) (lf 136348770959412) (lf 8560036930209727168534) (lf 4630814725)) (node (lf 16040468655) (lf 1035922479140782124) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769417) (lf 139646433230920) (lf 66526963769417) (lf 66526963769417)) (node (lf 3350935) (lf 1130525565012131902) (lf 3350935) (lf 3350935))) (node (node (lf 95668115947654) (lf 136347495776267) (lf 891813892027105312) (lf 95668115947654)) (node (lf 16644571321) (lf 139646432919604) (lf 16644571321) (lf 16644571321)) (node (lf 15369789635) (lf 1144050653250650218) (lf 15369789635) (lf 15369789635)) (node (lf 3473717) (lf 8559964864919107715080) (lf 3473717) (lf 3473717))) (node (node (lf 12684894363) (lf 139646433312792) (lf 8781623047872106397734) (lf 12684894363)) (node (lf 13356277955) (lf 100061330079798) (lf 13356277955) (lf 13356277955)) (node (lf 61030076604459) (lf 138001058529300) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539301) (lf 6051198665889813790732) (lf 3539301) (lf 3539301))) (node (node (lf 10773348927598900822020) (lf 15301640264) (lf 7969903271426765963326) (lf 10773348927598900822020)) (node (lf 1613965) (lf 139646433230906) (lf 1613965) (lf 1613965)) (node (lf 8121147495) (lf 1130507971080994852) (lf 8121147495) (lf 8121147495)) (node (lf 1138740) (lf 8781325800401094754324) (lf 1138740) (lf 1138740)))) (node (node (node (lf 581639) (lf 136347495383051) (lf 7969849206241004863510) (lf 581639)) (node (lf 12953460911) (lf 981879282807144492) (lf 12953460911) (lf 12953460911)) (node (lf 52232909840411) (lf 1026937269984690260) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 1103500669249847366) (lf 3211535) (lf 3211535))) (node (node (lf 12013723795) (lf 16643981336) (lf 8781623044573571514400) (lf 12013723795)) (node (lf 69823350956087) (lf 136347495497780) (lf 69823350956087) (lf 69823350956087)) (node (lf 128108474179749) (lf 1130491476527284232) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309887) (lf 7231862342004387381256) (lf 3309887) (lf 3309887))) (node (node (lf 4228128799) (lf 475188) (lf 8191327239711350259754) (lf 4228128799)) (node (lf 15369674949) (lf 1116992771199860790) (lf 15369674949) (lf 15369674949)) (node (lf 1648386740300070990) (lf 1130507970141470742) (lf 1648386740300070990) (lf 1648386740300070990)) (node (lf 3424627) (lf 6272568601973985820684) (lf 3424627) (lf 3424627))) (node (node (lf 127005875298467) (lf 15435874390) (lf 8560262138778398425162) (lf 127005875298467)) (node (lf 14698586323) (lf 8043735284817523802176) (lf 14698586323) (lf 14698586323)) (node (lf 13872496543863466164312) (lf 1103492970520854566) (lf 13872496543863466164312) (lf 13872496543863466164312)) (node (lf 14630838362) (lf 6494019607249497178132) (lf 14630838362) (lf 14630838362))))) (node (node (node (node (lf 548883) (lf 94561892663303) (lf 7969885233938512265236) (lf 548883)) (node (lf 95668988559498) (lf 136354877866086) (lf 95668988559498) (lf 95668988559498)) (node (lf 1098995421161226388) (lf 8486529200181396406336) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1711434936395595868) (lf 909823889604427824) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 221195) (lf 119855827861590) (lf 7453232287984164061210) (lf 221195)) (node (lf 34638307581975) (lf 8412697176895033917484) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701911) (lf 1144039658134208598) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211553) (lf 7453115184498247565320) (lf 3211553) (lf 3211553))) (node (node (lf 819742003734659206) (lf 4832313368) (lf 7969849213937586257956) (lf 819742003734659206)) (node (lf 1581121) (lf 1144034160575987764) (lf 1581121) (lf 1581121)) (node (lf 131407277777063) (lf 1130531058946473992) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260747) (lf 909828288926007304) (lf 3260747) (lf 3260747))) (node (node (lf 35736342700049) (lf 12214681654) (lf 8781623053369664536624) (lf 35736342700049)) (node (lf 126457193447558) (lf 5771952186) (lf 126457193447558) (lf 126457193447558)) (node (lf 811059) (lf 1130512368456482842) (lf 811059) (lf 811059)) (node (lf 3383707) (lf 7453250294686092181516) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 4832264203) (lf 7305631311597431685142) (lf 1597587)) (node (lf 103915728511141) (lf 7084369473998944649260) (lf 103915728511141) (lf 103915728511141)) (node (lf 53332287348809) (lf 126450683002952) (lf 53332287348809) (lf 53332287348809)) (node (lf 1148555360443547838) (lf 118759604838488) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 253969) (lf 1144034160575987719) (lf 8560027928508030550048) (lf 253969)) (node (lf 135802505322647) (lf 9372062976718496792620) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690018337) (lf 9372063002007264231514) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309867) (lf 5903633718300100444168) (lf 3309867) (lf 3309867))) (node (node (lf 50031738740763) (lf 1144030862041055256) (lf 972878685722574886) (lf 50031738740763)) (node (lf 869299194305118368) (lf 1035927976698921014) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66527500755045) (lf 909804098797781004) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277151) (lf 7969903241739952013320) (lf 3277151) (lf 3277151))) (node (node (lf 15235063971) (lf 12885606464) (lf 1071965575314260038) (lf 15235063971)) (node (lf 1663051) (lf 136347495612474) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 1130512368859136032) (lf 1859763) (lf 1859763)) (node (lf 9060483096) (lf 8560199054298754662412) (lf 9060483096) (lf 9060483096)))) (node (node (node (lf 13221568645) (lf 864791188308672523) (lf 7231916392896497319958) (lf 13221568645)) (node (lf 12819226791) (lf 864785691287486508) (lf 12819226791) (lf 12819226791)) (node (lf 16644776148) (lf 1144039658134208584) (lf 16644776148) (lf 16644776148)) (node (lf 3383707) (lf 1103490773510832196) (lf 3383707) (lf 3383707))) (node (node (lf 2214731785) (lf 426008) (lf 7453340377673756033056) (lf 2214731785)) (node (lf 32439015923739) (lf 105559559241780) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876069) (lf 137999850315814) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 7453178234893030866952) (lf 3408183) (lf 3408183))) (node (node (lf 10805747853) (lf 105564659515436) (lf 7969786166841337839658) (lf 10805747853)) (node (lf 13624729795) (lf 1116992771199664182) (lf 13624729795) (lf 13624729795)) (node (lf 109412288167125515646877738) (lf 1103492969312894996) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3391851) (lf 828743704692031500) (lf 3391851) (lf 3391851))) (node (node (lf 125355869642914) (lf 17046683720) (lf 8560262132181328658494) (lf 125355869642914)) (node (lf 7449731147) (lf 126450951569466) (lf 7449731147) (lf 7449731147)) (node (lf 8523800663) (lf 909817292937314340) (lf 8523800663) (lf 8523800663)) (node (lf 475147) (lf 7305631310497920057364) (lf 475147) (lf 475147)))) (node (node (node (lf 1630343) (lf 105562176553024) (lf 8781532967083465801750) (lf 1630343)) (node (lf 3691421747) (lf 94565114118188) (lf 3691421747) (lf 3691421747)) (node (lf 104576584825608357357895706) (lf 1026937270387376212) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326223) (lf 1130531063107223622) (lf 3326223) (lf 3326223))) (node (node (lf 1220629) (lf 94563771711512) (lf 7969741127546529169444) (lf 1220629)) (node (lf 11732696719620923932702) (lf 116554675683380) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 1099004218327990436) (lf 1130500272620437512) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3440961) (lf 8560027915313891016712) (lf 3440961) (lf 3440961))) (node (node (lf 6375596059) (lf 704564) (lf 882806693846089776) (lf 6375596059)) (node (lf 1026937276495052932) (lf 9371972910223507357750) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17114718383) (lf 1103492969447112726) (lf 17114718383) (lf 17114718383)) (node (lf 3408249) (lf 8781325796003048243212) (lf 3408249) (lf 3408249))) (node (node (lf 1035927981061849222) (lf 14630518874) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698569875) (lf 9150539929242110165056) (lf 14698569875) (lf 14698569875)) (node (lf 136905775456441) (lf 1130531060959739942) (lf 136905775456441) (lf 136905775456441)) (node (lf 1106016) (lf 7231916391796985692180) (lf 1106016) (lf 1106016))))) (node (node (node (node (lf 1138821) (lf 94567060389932) (lf 8191264177221939052564) (lf 1138821)) (node (lf 59926672416811) (lf 139654620758136) (lf 59926672416811) (lf 59926672416811)) (node (lf 48934106488855) (lf 9371981922920320254016) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089087) (lf 1130525564072607792) (lf 2089087) (lf 2089087))) (node (node (lf 1269899) (lf 126452897726550) (lf 882806692369694746) (lf 1269899)) (node (lf 11437512784544503578662) (lf 1026915279752134700) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825364451407) (lf 1035947767908532314) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195173) (lf 5682263782215928414216) (lf 3195173) (lf 3195173))) (node (node (lf 819742003734659206) (lf 105558888153112) (lf 8191246171619522560036) (lf 819742003734659206)) (node (lf 175926223028256) (lf 139646433230900) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407143526567) (lf 1130485979237498892) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424597) (lf 1071957875511640072) (lf 3424597) (lf 3424597))) (node (node (lf 10625756967207516225552) (lf 589882) (lf 999903583229689918) (lf 10625756967207516225552)) (node (lf 57729259987013) (lf 7114129466) (lf 57729259987013) (lf 57729259987013)) (node (lf 2056437) (lf 1103509462390210586) (lf 2056437) (lf 2056437)) (node (lf 3539327) (lf 7453277316283856453644) (lf 3539327) (lf 3539327)))) (node (node (node (lf 872488965) (lf 119855827861556) (lf 6125057705276382412822) (lf 872488965)) (node (lf 846773498580123812) (lf 819749697295401004) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 48934106505241) (lf 119853210615880) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195139) (lf 138004280049768) (lf 3195139) (lf 3195139))) (node (node (lf 253959) (lf 125353654517856) (lf 7305676353091263610912) (lf 253959)) (node (lf 9076626847213796245654) (lf 116553870164020) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401457315872) (lf 1144039658134208608) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178801) (lf 6493929528659879837704) (lf 3178801) (lf 3178801))) (node (node (lf 10404369013426501148682) (lf 139646433148952) (lf 7969876236634862157862) (lf 10404369013426501148682)) (node (lf 1597507) (lf 864791188845625398) (lf 1597507) (lf 1597507)) (node (lf 15638257893) (lf 1130531059214909452) (lf 15638257893) (lf 15638257893)) (node (lf 3440993) (lf 8191327221019652587528) (lf 3440993) (lf 3440993))) (node (node (lf 12013887651) (lf 126456722931776) (lf 1044953873154637912) (lf 12013887651)) (node (lf 12175328513094792527882) (lf 1035947767908483130) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 958565) (lf 1130514567882424352) (lf 958565) (lf 958565)) (node (lf 136348502523928) (lf 6124994653782087483412) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 11074183301) (lf 119855827861562) (lf 8560081966206000955414) (lf 11074183301)) (node (lf 1450033) (lf 864785692898099244) (lf 1450033) (lf 1450033)) (node (lf 2031833) (lf 1144050653250650184) (lf 2031833) (lf 2031833)) (node (lf 3260681) (lf 1103500669115629636) (lf 3260681) (lf 3260681))) (node (node (lf 1543675923) (lf 589848) (lf 7969885240535582031904) (lf 1543675923)) (node (lf 11585104749883086422042) (lf 1116998268757737524) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 59930430971941) (lf 138003608412254) (lf 59930430971941) (lf 59930430971941)) (node (lf 3391803) (lf 7231844327605877866504) (lf 3391803) (lf 3391803))) (node (node (lf 87971266199692) (lf 119858310889516) (lf 999900283755282474) (lf 87971266199692)) (node (lf 15235375299) (lf 9150539923744552026166) (lf 15235375299) (lf 15235375299)) (node (lf 7315693613) (lf 1130488178931875862) (lf 7315693613) (lf 7315693613)) (node (lf 3211631) (lf 7453151215494289850380) (lf 3211631) (lf 3211631))) (node (node (lf 125355869642884) (lf 125358553464916) (lf 8560262135479863541828) (lf 125355869642884)) (node (lf 1728595) (lf 139646433312826) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 1130534359360454692) (lf 7986667575) (lf 7986667575)) (node (lf 12885426187) (lf 8781370836397368541204) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 9739988966106397196292) (lf 1144019866924613643) (lf 8560181045397803286550) (lf 9739988966106397196292)) (node (lf 3959840803) (lf 8043735273822407524396) (lf 3959840803) (lf 3959840803)) (node (lf 122610245001371) (lf 9150621005030519259220) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211543) (lf 1130531063375659082) (lf 3211543) (lf 3211543))) (node (node (lf 14295408787) (lf 94565113888792) (lf 7969759141945038684196) (lf 14295408787)) (node (lf 106115691372703) (lf 1144030862041055284) (lf 106115691372703) (lf 106115691372703)) (node (lf 61029942616135) (lf 1103489669972656136) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178821) (lf 7453232278088559411208) (lf 3178821) (lf 3178821))) (node (node (lf 10805829787) (lf 15435874356) (lf 7453340386469849055280) (lf 10805829787)) (node (lf 56629748359235) (lf 9372062982216054931510) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040927409) (lf 1103509462121775126) (lf 16040927409) (lf 16040927409)) (node (lf 3506553) (lf 8191048000041778364428) (lf 3506553) (lf 3506553))) (node (node (lf 32438613270563) (lf 136354072559706) (lf 32438613270563) (lf 32438613270563)) (node (lf 51132995510293) (lf 1116998268757917760) (lf 51132995510293) (lf 51132995510293)) (node (lf 1121531563521802424) (lf 1130507971483648042) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 15301640203) (lf 882806691967041556) (lf 15301640203) (lf 15301640203)))))) (node (node (node (node (node (lf 548869) (lf 1138794) (lf 1071957876316946452) (lf 548869)) (node (lf 10994736881380184383498) (lf 16643981408) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 102762974726248130400518164) (lf 9150566950839874437184) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1007707) (lf 1130525563669954602) (lf 1007707) (lf 1007707))) (node (node (lf 9195012228) (lf 9328918600) (lf 8191327228716233981974) (lf 9195012228)) (node (lf 1387172460461703188) (lf 9371900847131911159852) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510321755) (lf 1117012562409111638) (lf 6510321755) (lf 6510321755)) (node (lf 3424537) (lf 1130531064717836382) (lf 3424537) (lf 3424537))) (node (node (lf 47832447000599) (lf 5771788312) (lf 8560081973902582349860) (lf 47832447000599)) (node (lf 140200551833759) (lf 136347495612468) (lf 140200551833759) (lf 140200551833759)) (node (lf 65428391780391) (lf 1130514566271811592) (lf 65428391780391) (lf 65428391780391)) (node (lf 3293511) (lf 828759097586614280) (lf 3293511) (lf 3293511))) (node (node (lf 12819095707) (lf 105565330604086) (lf 7453376415266868084784) (lf 12819095707)) (node (lf 56630687948871) (lf 105559559241786) (lf 56630687948871) (lf 56630687948871)) (node (lf 974947) (lf 1130494776270176282) (lf 974947) (lf 974947)) (node (lf 3391869) (lf 7969714092754625363980) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1204359) (lf 94567328989228) (lf 8560289130689348747284) (lf 1204359)) (node (lf 11068532859376786292772) (lf 981879282806980652) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 103367511432038939215151126) (lf 1026937269984591944) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884496544902529086) (lf 134703463465030) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1206973497100812292) (lf 1026940568519524363) (lf 7453367395972985421850) (lf 1206973497100812292)) (node (lf 105015777091751) (lf 9150611975841031946284) (lf 105015777091751) (lf 105015777091751)) (node (lf 17047478490) (lf 1026940568922259546) (lf 17047478490) (lf 17047478490)) (node (lf 3260711) (lf 7305577260705321746440) (lf 3260711) (lf 3260711))) (node (node (lf 48930482233367) (lf 6443040792) (lf 8781623046772594769956) (lf 48930482233367)) (node (lf 106115691389089) (lf 139646433312820) (lf 106115691389089) (lf 106115691389089)) (node (lf 9076870068535266394310) (lf 1130496974353940492) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424599) (lf 7969876220142187741192) (lf 3424599) (lf 3424599))) (node (node (lf 2617548835) (lf 15301640250) (lf 999906881764573252) (lf 2617548835)) (node (lf 57730333745221) (lf 1026937269984591930) (lf 57730333745221) (lf 57730333745221)) (node (lf 2023651) (lf 1130496975696117792) (lf 2023651) (lf 2023651)) (node (lf 3892510731) (lf 891813890684928012) (lf 3892510731) (lf 3892510731)))) (node (node (node (lf 2483134469) (lf 125353654517812) (lf 7231871356900223533078) (lf 2483134469)) (node (lf 11879702699) (lf 981879282807029804) (lf 11879702699) (lf 11879702699)) (node (lf 66526426865737) (lf 125351037239368) (lf 66526426865737) (lf 66526426865737)) (node (lf 3285391) (lf 1103492972131467326) (lf 3285391) (lf 3285391))) (node (node (lf 1302663) (lf 1144039658134208523) (lf 7969786161343779700768) (lf 1302663)) (node (lf 136352328261814) (lf 126450682773556) (lf 136352328261814) (lf 136352328261814)) (node (lf 7181492323) (lf 9371981942711529554020) (lf 7181492323) (lf 7181492323)) (node (lf 3375413) (lf 7453160220494521352200) (lf 3375413) (lf 3375413))) (node (node (lf 981871590588432522) (lf 139646433230872) (lf 7969903258232626429990) (lf 981871590588432522)) (node (lf 6644359235) (lf 864791191127326774) (lf 6644359235) (lf 6644359235)) (node (lf 59930564976683) (lf 1130494775867523092) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391845) (lf 5534689831825006821388) (lf 3391845) (lf 3391845))) (node (node (lf 55528894341157) (lf 704584) (lf 7453376422963449479230) (lf 55528894341157)) (node (lf 1663173) (lf 126450683084858) (lf 1663173) (lf 1663173)) (node (lf 2007253) (lf 1103475378200330276) (lf 2007253) (lf 2007253)) (node (lf 11543085067) (lf 7453160227091591118868) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 73735) (lf 126452897726522) (lf 972878684648833046) (lf 73735)) (node (lf 167130062790672) (lf 9371810775139363586092) (lf 167130062790672) (lf 167130062790672)) (node (lf 51133398212635) (lf 8412697198885266473044) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260685) (lf 1130534361507938372) (lf 3260685) (lf 3260685))) (node (node (lf 10134659219) (lf 15301640216) (lf 8781559994178788212768) (lf 10134659219)) (node (lf 35738356244535) (lf 6443040820) (lf 35738356244535) (lf 35738356244535)) (node (lf 107598678076771388835266596) (lf 1103464381204840456) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211583) (lf 8560009900915381501960) (lf 3211583) (lf 3211583))) (node (node (lf 1302559) (lf 136350985551916) (lf 8191264189316566958122) (lf 1302559)) (node (lf 14295802051) (lf 8486484158687564480566) (lf 14295802051) (lf 14295802051)) (node (lf 69826438291535) (lf 1130500273559961622) (lf 69826438291535) (lf 69826438291535)) (node (lf 3482023) (lf 5903633720499123699724) (lf 3482023) (lf 3482023))) (node (node (lf 10847144912192639614982) (lf 14630469718) (lf 8560262136579375169606) (lf 10847144912192639614982)) (node (lf 5839151171) (lf 1026926274868215872) (lf 5839151171) (lf 5839151171)) (node (lf 17114783927) (lf 1130511269750145062) (lf 17114783927) (lf 17114783927)) (node (lf 1106006) (lf 7231871355800711905300) (lf 1106006) (lf 1106006))))) (node (node (node (node (lf 286731) (lf 17046683655) (lf 8560172037099036901396) (lf 286731)) (node (lf 783720904639398026) (lf 136354743648356) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119311307415701) (lf 105560230592576) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007709) (lf 138001058758704) (lf 1007709) (lf 1007709))) (node (node (lf 1122438) (lf 139647037456456) (lf 8781650060673777647638) (lf 1122438)) (node (lf 34638307680295) (lf 1116987273641639980) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332690034775) (lf 136347495694422) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277083) (lf 5534653800828964536328) (lf 3277083) (lf 3277083))) (node (node (lf 84023517546408279848181766) (lf 136347495333912) (lf 972878685588357156) (lf 84023517546408279848181766)) (node (lf 1144019871287591070) (lf 1035947767908483124) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 108203214755541699262988326) (lf 1130522262853320712) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490121) (lf 855785093397463048) (lf 3490121) (lf 3490121))) (node (node (lf 14966841503) (lf 12214599734) (lf 8781560002974881234992) (lf 14966841503)) (node (lf 98531217821735768226848774) (lf 1116998268757737530) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1007699) (lf 138001058578458) (lf 1007699) (lf 1007699)) (node (lf 3506557) (lf 8560027917512914272268) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1335435) (lf 1144008871808172043) (lf 6493974572352735019030) (lf 1335435)) (node (lf 103915460059301) (lf 94565113954348) (lf 103915460059301) (lf 103915460059301)) (node (lf 48934106603593) (lf 119852807929928) (lf 48934106603593) (lf 48934106603593)) (node (lf 140203773386943) (lf 111063023444042) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1155205) (lf 119853881704459) (lf 7231862355198526914592) (lf 1155205)) (node (lf 105015642841255) (lf 9371981911925203976236) (lf 105015642841255) (lf 105015642841255)) (node (lf 139652943790238) (lf 9371981937213971415130) (lf 139652943790238) (lf 139652943790238)) (node (lf 3195179) (lf 8559955857719852957704) (lf 3195179) (lf 3195179))) (node (node (lf 48930482233353) (lf 139646433034264) (lf 882806693175001126) (lf 48930482233353)) (node (lf 106115557105825) (lf 100061329965110) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870068535266164902) (lf 1130511268005314572) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440987) (lf 7969885227341442498568) (lf 3440987) (lf 3440987))) (node (node (lf 11208532131) (lf 17046683706) (lf 972886383511928902) (lf 11208532131)) (node (lf 12101532535098123534404) (lf 119852807929914) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 2056403) (lf 1130507970812559392) (lf 2056403) (lf 2056403)) (node (lf 5771558923) (lf 7453367388276404027404) (lf 5771558923) (lf 5771558923)))) (node (node (node (lf 9463472261) (lf 139646432870411) (lf 7231889371298733047830) (lf 9463472261)) (node (lf 11745452199) (lf 94565114003500) (lf 11745452199) (lf 11745452199)) (node (lf 53332287234073) (lf 1035953265466703944) (lf 53332287234073) (lf 53332287234073)) (node (lf 3416479) (lf 1103509464806129726) (lf 3416479) (lf 3416479))) (node (node (lf 1140957193) (lf 139646433312779) (lf 909828290536620064) (lf 1140957193)) (node (lf 34638576115755) (lf 954868679756480564) (lf 34638576115755) (lf 34638576115755)) (node (lf 15369789603) (lf 137997837049864) (lf 15369789603) (lf 15369789603)) (node (lf 3506485) (lf 8781325793804024987656) (lf 3506485) (lf 3506485))) (node (node (lf 10403094669) (lf 11543150636) (lf 8781650069469870669862) (lf 10403094669)) (node (lf 13624713411) (lf 981884780365283382) (lf 13624713411) (lf 13624713411)) (node (lf 58830516477995) (lf 1130507970007253012) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359079) (lf 6124985642184786214924) (lf 3359079) (lf 3359079))) (node (node (lf 125905692565667) (lf 15435874376) (lf 8191264200311683235902) (lf 125905692565667)) (node (lf 13557596300) (lf 1035953265466703930) (lf 13557596300) (lf 13557596300)) (node (lf 8121147479) (lf 1130511269615927332) (lf 8121147479) (lf 8121147479)) (node (lf 12214919222) (lf 7453178241490100633620) (lf 12214919222) (lf 12214919222)))) (node (node (node (lf 1122439) (lf 136348770959418) (lf 7305793441184017317910) (lf 1122439)) (node (lf 12953460909) (lf 94564443029548) (lf 12953460909) (lf 12953460909)) (node (lf 50033349713947) (lf 1117009263874277460) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244303) (lf 1130525565549002822) (lf 3244303) (lf 3244303))) (node (node (lf 14161207443) (lf 17046683672) (lf 8560289137286418513952) (lf 14161207443)) (node (lf 69823350956063) (lf 139646433034292) (lf 69823350956063) (lf 69823350956063)) (node (lf 1099005867797004484) (lf 1130493675550572552) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3350935) (lf 7305649318299359805448) (lf 3350935) (lf 3350935))) (node (node (lf 6375612447) (lf 12885426228) (lf 8560262121186212380714) (lf 6375612447)) (node (lf 14295801989) (lf 1144014369366736950) (lf 14295801989) (lf 14295801989)) (node (lf 13503584176538450182222) (lf 1103489670912180246) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3506547) (lf 7453160222693544607756) (lf 3506547) (lf 3506547))) (node (node (lf 127005875364007) (lf 868438) (lf 8781650089261079969866) (lf 127005875364007)) (node (lf 14295916739) (lf 954868680561950784) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583272) (lf 909818392448942118) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 14630469643) (lf 828755799856988180) (lf 14630469643) (lf 14630469643))))) (node (node (node (node (lf 548899) (lf 94567328596012) (lf 8191246162823429537812) (lf 548899)) (node (lf 1417261) (lf 139653412798566) (lf 1417261) (lf 1417261)) (node (lf 1098997070629994644) (lf 1026926275271098432) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2056381) (lf 1103492971191943216) (lf 2056381) (lf 2056381))) (node (node (lf 352267) (lf 119852807929867) (lf 7453250302382673575962) (lf 352267)) (node (lf 65425170161703) (lf 8486484153190006341676) (lf 65425170161703) (lf 65425170161703)) (node (lf 69825498701903) (lf 1144040757645852758) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244321) (lf 7969624018563054534664) (lf 3244321) (lf 3244321))) (node (node (lf 86871553228934) (lf 5771837464) (lf 8560145024297365651492) (lf 86871553228934)) (node (lf 35738356162593) (lf 125351037239348) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805324288199) (lf 1130534357481406472) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293515) (lf 972878683709308936) (lf 3293515) (lf 3293515))) (node (node (lf 53330676293657) (lf 136351656640566) (lf 891817192172601406) (lf 53330676293657)) (node (lf 15436669062) (lf 119852807815226) (lf 15436669062) (lf 15436669062)) (node (lf 679987) (lf 1103492969715548186) (lf 679987) (lf 679987)) (node (lf 3408255) (lf 7969759128750899150860) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1597603) (lf 9328721972) (lf 7453205264187376533526) (lf 1597603)) (node (lf 97318390243469) (lf 819749695013699628) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769431) (lf 7114244168) (lf 66526963769431) (lf 66526963769431)) (node (lf 1148555359906676926) (lf 138003206307928) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 647185) (lf 1144034161180262490) (lf 7305658338692754096160) (lf 647185)) (node (lf 7010591510958326464662) (lf 100060390408244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401457348696) (lf 1035953265466703968) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326251) (lf 6051207670890045292552) (lf 3326251) (lf 3326251))) (node (node (lf 50031738707987) (lf 6443155480) (lf 999900283486847014) (lf 50031738707987)) (node (lf 869299194305052832) (lf 100062672142390) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 57731273498697) (lf 1130514566540247052) (lf 57731273498697) (lf 57731273498697)) (node (lf 3318163) (lf 8191264170624869285896) (lf 3318163) (lf 3318163))) (node (node (lf 11476983971) (lf 119859653066816) (lf 972888582535184458) (lf 11476983971)) (node (lf 58829979639883) (lf 139646433148986) (lf 58829979639883) (lf 58829979639883)) (node (lf 1728691) (lf 909815093511405600) (lf 1728691) (lf 1728691)) (node (lf 9328918552) (lf 8191327223218675843084) (lf 9328918552) (lf 9328918552)))) (node (node (node (lf 10000375941) (lf 105557411708939) (lf 7305703369191469744150) (lf 10000375941)) (node (lf 16040452263) (lf 7822284272944942678060) (lf 16040452263) (lf 16040452263)) (node (lf 1777876) (lf 1144040757645852744) (lf 1777876) (lf 1777876)) (node (lf 3178761) (lf 1130512371275055172) (lf 3178761) (lf 3178761))) (node (node (lf 3288473609) (lf 12214255640) (lf 7305793446681575456800) (lf 3288473609)) (node (lf 11585104751532957909034) (lf 1026926274868150324) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 57731139264549) (lf 138000118751274) (lf 57731139264549) (lf 57731139264549)) (node (lf 3424567) (lf 7969687068957837836296) (lf 3424567) (lf 3424567))) (node (node (lf 12684894357) (lf 11543314476) (lf 8560081977201117233194) (lf 12684894357)) (node (lf 14161600707) (lf 1144014369366540342) (lf 14161600707) (lf 14161600707)) (node (lf 109412288176132714901618730) (lf 1130514567077117972) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3441003) (lf 7010429357724455305228) (lf 3441003) (lf 3441003))) (node (node (lf 1026915284114751620) (lf 14227783764) (lf 7969885260326791331908) (lf 1026915284114751620)) (node (lf 6375989319) (lf 1117019159478976570) (lf 6375989319) (lf 6375989319)) (node (lf 8523800631) (lf 1130514568150859812) (lf 8523800631) (lf 8523800631)) (node (lf 1138746) (lf 7453205263087864905748) (lf 1138746) (lf 1138746)))) (node (node (node (lf 1122313) (lf 105562176667712) (lf 7453376400973216923670) (lf 1122313)) (node (lf 3959857203) (lf 1116987273641525292) (lf 3959857203) (lf 3959857203)) (node (lf 104576584816600607743361050) (lf 9150611997831264501844) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178773) (lf 1130534361642156102) (lf 3178773) (lf 3178773))) (node (node (lf 46732801155093) (lf 981879282806915096) (lf 8560036937906308562980) (lf 46732801155093)) (node (lf 11732696719620923899934) (lf 1026937269984591924) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 1099005867796758692) (lf 134702523547656) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3506497) (lf 828753600028393480) (lf 3506497) (lf 3506497))) (node (node (lf 4228112407) (lf 14630469684) (lf 891813893100847152) (lf 4228112407)) (node (lf 1630279) (lf 1035927976967716918) (lf 1630279) (lf 1630279)) (node (lf 140203773452463) (lf 1130514567211335702) (lf 140203773452463) (lf 140203773452463)) (node (lf 3424633) (lf 6272586616372495335436) (lf 3424633) (lf 3424633))) (node (node (lf 1035927981531652230) (lf 125358956118106) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 981901281160872082) (lf 9371900858127027437632) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 136904835801273) (lf 1130534359494672422) (lf 136904835801273) (lf 136904835801273)) (node (lf 786443) (lf 7453277320681902964756) (lf 786443) (lf 786443))))) (node (node (node (node (lf 1204357) (lf 981879282806915079) (lf 8560199058696801173524) (lf 1204357)) (node (lf 24741897609229) (lf 94561892728876) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641470535) (lf 1116998268758081600) (lf 52232641470535) (lf 52232641470535)) (node (lf 69826975227967) (lf 1130531061630828592) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1400971) (lf 126450683002891) (lf 891813891624452122) (lf 1400971)) (node (lf 11437512784544503578646) (lf 1035922479141093420) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825364451359) (lf 119853881753690) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227941) (lf 6124985639985762959368) (lf 3227941) (lf 3227941))) (node (node (lf 18143619768341) (lf 1026926274868150296) (lf 8560181053094384680996) (lf 18143619768341)) (node (lf 175926222913568) (lf 1117018059967332404) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805726941383) (lf 1130488178260787212) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473749) (lf 7453340364479616499720) (lf 3473749) (lf 3473749))) (node (node (lf 87046201075363972919787536) (lf 14227767354) (lf 1044939579503476798) (lf 87046201075363972919787536)) (node (lf 40136939708425) (lf 136347495497786) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007267) (lf 1130531060154433562) (lf 2007267) (lf 2007267)) (node (lf 9059893259) (lf 7969786150348663422988) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 1409359877) (lf 119852807651339) (lf 6493992586751244533782) (lf 1409359877)) (node (lf 792728653582860428) (lf 9371765739143089799212) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526426882073) (lf 1026940568519524424) (lf 66526426882073) (lf 66526426882073)) (node (lf 3219847) (lf 138004682702958) (lf 3219847) (lf 3219847))) (node (node (lf 647199) (lf 136347495694343) (lf 7453250305681208459296) (lf 647199)) (node (lf 9076653869361651826838) (lf 5771837492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401323098144) (lf 126450951569504) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3211569) (lf 828744803935240200) (lf 3211569) (lf 3211569))) (node (node (lf 85232590957989897410068490) (lf 1144034160575987736) (lf 8560172046994641551398) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 864791189785149494) (lf 4765294659) (lf 4765294659)) (node (lf 16712016103) (lf 1130534357749841932) (lf 16712016103) (lf 16712016103)) (node (lf 3490145) (lf 8560262102494514708488) (lf 3490145) (lf 3490145))) (node (node (lf 15235113123) (lf 12885770304) (lf 1071975470918910040) (lf 15235113123)) (node (lf 12175328519692063694858) (lf 119853881704506) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 958549) (lf 1130522264463933472) (lf 958549) (lf 958549)) (node (lf 136347495104523) (lf 6272568606372032331796) (lf 136347495104523) (lf 136347495104523)))) (node (node (node (lf 13221666949) (lf 119852807700491) (lf 855785094336987158) (lf 13221666949)) (node (lf 35737416605713) (lf 8412580083304722071596) (lf 35737416605713) (lf 35737416605713)) (node (lf 16644776148) (lf 981901273039814740) (lf 16644776148) (lf 16644776148)) (node (lf 3293449) (lf 1130525565414785092) (lf 3293449) (lf 3293449))) (node (node (lf 1812111379) (lf 14227767320) (lf 8191246169420499304480) (lf 1812111379)) (node (lf 12953559213) (lf 1144019866924613684) (lf 12953559213) (lf 12953559213)) (node (lf 57731139018789) (lf 138004682154094) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440955) (lf 7305631303900850290696) (lf 3440955) (lf 3440955))) (node (node (lf 103364831690900) (lf 11543511084) (lf 7453340383171314171946) (lf 103364831690900)) (node (lf 1613893) (lf 100062001283126) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 1130491477466808342) (lf 1957999) (lf 1957999)) (node (lf 3244399) (lf 7969660049559096819724) (lf 3244399) (lf 3244399))) (node (node (lf 1368103) (lf 126458065109076) (lf 8781623064364780814404) (lf 1368103)) (node (lf 5839167571) (lf 1144050653250650170) (lf 5839167571) (lf 5839167571)) (node (lf 17114800375) (lf 1130496976098770982) (lf 17114800375) (lf 17114800375)) (node (lf 12886040640) (lf 7453223277486374420500) (lf 12886040640) (lf 12886040640)))) (node (node (node (lf 79791760533807327459983364) (lf 116557292929096) (lf 7969903249436533407766) (lf 79791760533807327459983364)) (node (lf 3959840787) (lf 954857685445673004) (lf 3959840787) (lf 3959840787)) (node (lf 1126021967331868874) (lf 1117009263874359380) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227927) (lf 1130534361910591562) (lf 3227927) (lf 3227927))) (node (node (lf 14295408773) (lf 1116987273641295896) (lf 8560054952304818077732) (lf 14295408773)) (node (lf 140200686117047) (lf 119852807929908) (lf 140200686117047) (lf 140200686117047)) (node (lf 61029942616103) (lf 1130511267736879112) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162439) (lf 7969741112153366380552) (lf 3162439) (lf 3162439))) (node (node (lf 10805829783) (lf 868404) (lf 7305793455477668479024) (lf 10805829783)) (node (lf 47834058006599) (lf 105557948629050) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958065) (lf 1130531059885998102) (lf 1958065) (lf 1958065)) (node (lf 3539321) (lf 8781343810401557757964) (lf 3539321) (lf 3539321))) (node (node (lf 58827831877675) (lf 139652607492186) (lf 58827831877675) (lf 58827831877675)) (node (lf 102762974726248130400632900) (lf 1144019866924793920) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1121530463204868280) (lf 1130511270018580522) (lf 1121530463204868280) (lf 1121530463204868280)) (node (lf 15301959780) (lf 891813891221798932) (lf 15301959780) (lf 15301959780)))))))
set_option maxRecDepth 524288 in
private def p39418 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x91404f825125d14bae12292e983620852973c7810dfd4b9609d80c10e2b1a2c323c7830cd9002e09d868b0d1e18fc323866d0e2a030400583baa5c70604305824b06520c3a046c08d1c7d4b86349819aa5b7038403492daa59316c42d2807100e60af432a408d84023834305808d00de031c0648d17061e4b7c1928dc525a63882046d2c925be0234710832504e14b7e3058181064e0c3a046c2011c1a023410c8ddd043634fc9648dc525b2345c969c06701b24ac404b92d3031e062c0c38e891b02368494e812525bb038406092db8cd619b4337863b0c7e190c349868b0cfe066c09d848f02194b4e3058313061e0aa418a8d81024a4b4a96cc059010d4b460c39288a59302341008e0d0c16032c1258e210432086c6ee8d3f00b24b241858315064e371496892d7a5a604ac0928d5b1b024b560738114a5a7036495881990d32191c3618266a5930804706808d0496388410c8ddd043634fc12a8df70356032c14682a925923602967c06b03c21a8431d865701ae4ac49678125000601f2964c05903a600cc9448da102e2038496481551b8a4b3c968c0871a2d4b3e035812502160784966c68125971d8435352c99b4203840b8806b1ab6487c68b8121007e035c963c10b00fa4b1633d92c38f02195a960c7830cf14af66e292b5864e38fa951c7950ed14a5e1928e3e8403027c95a41dd8c961aa2046c60d0c1625a44ae808d031e4a5c744408d92ca254c3e492b51c1a080404689610ab213143e187c50f8e18344ae860b12d2077417292a306160c3c1468255049637dc71081e10d4a190c33792bd0182034c06b8d3f1a2e4afe0278086a57b180494e83b70c56154495dc7970eab1e243aa52a39c7e0c543e187c703ba0c9c1928dc52546388295cc2a902294ade35480c10c9619ca955c60d25554ad61288210a55b488474441dda56237149568da102e236049598e3e83ab075401081dca567182c154832706154ab69588dc5017202d40a4814b1ab634fc02280a50cc618fc35f92b11b8a059c05a860b255a0c3c18a832904c23882958c1670c1a05a40b58da11b02027495540bd817a4abe0d581e0a55b059c306860b018a4ab4950430d861a3602956c60d02f205d46c08da1255703ac0a352a984c24a9e06086bd254b1e0433552a38c1a182c06c82610d7a18ec33580c1253a4a862558e88a53b18341eb83d319bf39dc9208e7e8cab182c06380c9062502360468cdf0c16180417286550496259c4b492030a66160a32ac6550c160c4c0c7929d1d114a7e9428ddca53b1834305929992d2257494bc49b12b54a160d781f0811b182c32a830b250a023494c8d171c7e17dc1938e851b8a04bc469408da50a1954305830b1c7e17dc1938e851b8a1f14469808d025e345a942c60b0caa0c2c2d2859d0bf60c942c146558caa345c03792990119195632a92850b5a16942ce929709e213bc2fd8061055236040e9803311a604846ad929b881e040294bc655250a17dc71f46558caa4a5c4b352998b5a1674029805509e94a5e1728601250a10ac29992970c1625a294bc5cb0c4e4a5690085ec8cab4a14215860d0c1618042d6859d05ca13c42778967252a29b453c85cb0c4e1e4c1b6865514d229bc39c8489092612da94ac06125263a2c2d685a5074a39dc91192630a514a4e90f8d16a523008c01b81d2a51f015490f528d8ba6189c945c7930caa1e163c28614a50b0c3494252898c1a4a1e04e8146a50b3a146c0860d0c16256c20d8e892507063c25752038b96480a931c2a71c7d0c361548e3e86170c34065830a8db315c431946538ca61b620ddd2630db506e60dc81bb0b714a06170927f8b8e186a93ec5cb24cd495692a86daa4f71dd4364c7890d9119463bb86510dea0c6a93cc5d907061092934c18f095912ee30a84bb24d21e1a93bc5e30b860b0c2fe52538b86494a93ac1b5007149ce32a86f0a4e3175c314526f832e0c72936c6550de20c72935c6f10da71e5436952698f121cea47dc19711f5499e30186288d971b2c18e86510de949963c992638f2a1b1a930c287246b185491a86caa4bf16ec2f8525d8b86186a92dc107053d1db63b685988e3b1de438e52598c16177c319472b8f2a1caa92bc72b24ab1e543b952538a7e17e2928c6510dae0a7a392c7950e49493e3bc86caa49b09b4066524b8bba10e40838426a49316b42cf9214a48f12dc922c7770ef21cf2921c5c509dd08be2df842f07be0ffa106c1b1045e0832920c0a106aa0f1291fc263247b1a8491dc7810d7948e630582df0c351c1638285178ec21a02288c5110a2e16e291bc6150e9248d63bc878a836b06cc0da85b8a46701d41c952318bee117a917c183095148b624984baa45711843059221244917fe2e185fea453170c2ef85fca44f182c5ee52259a0e11b4688522380ea0d341ca5221830612aa90fc06f0111487630a831b0f0e1e24379521b8b5e168490cc2e30c35485e2d785a1242b0b8430d52138c2a1cac908c7950f09483e1298210a41b16ec2f784e324171dd43a3c7890e8d48262d0861aa40f16dc2d48185030e0aea902c48708e5480e2f7862724031dcc8ffc7950f2547f62dd85cf087e17c28fdc5bb0ba217c28fcc3ef07e200e28fbc60904f60b9c16b51f5890e181c24783e508e12d7e8fa8b4d089a2d7a8fac43708762d422f6c5bb0bd9) (ReplayFast.packedGroup 6 0x14249208d94a423166430a92110ed14dee33586ad018204d4104528ba51618a29bcd22b19d94a8e271859925461d129bbc18b267e381c2368175013201ac95593730182035c9bad35f19e54dce04c806b0cda19bc31f86430e261a940f1801707754dc6102936f8d464db63c186aea64b4c94352536b80d64d129b4cdf11a0e4d1406b923ea6cf05a49b2c0c1014e4d8e33587810cc14d86069822304c54d7e038935d81124d6e30b804f00a2058a9acc3d507b239aa326c7090182193433a464b8d421aa431d864b0cae1c1c98a53578c864d5633780c0a6a70304335866f0c76190c32b8703262b4c5404053518ee21c0a9a7c6a126894d3635487370e0d4d2e035806d1bd14d260d28214a68f37049598e3aa68b06ac0f153438c2e182c2d885a5057a0cec18553418686108c1c8533f8c1a182c257533d8066085299dc25104294ce60a58da8a66f18341ea83d92643386c9208e12a5ef15341a1846d07814aae04e92aa9a57490473740b381664bbc10092f71a5637ea98ec67f02154c26306860b07b648847034d4d81b603849688d889a57023405992f704aa01cc30b860b012e4c74695833b06160c3c14682b302ce063c0c38d6b1b5a4c24990811f010e01446a653319b2a49046cc4d2ba63a023405992f725de09540c093311a554cd603e800302154cce029921ea66301cc10d80cd0142209c2a68e30a65f0294130932d8cc64cae3c186bea63b02cc97b8e0ea60f014404353038142033297bc2550c2e182c15392df25ee0c4a059c25500e602cc0d793070166095404686170c164c740b3818f0316061c0c0833b06160a349815329a64e030298fd31f01814c8e3b8867ea607026c9818e0f2646016498553099ad636b46c7806901c203640859309264f19fc992c7710cdd4c8e9898d6b264333e403480d71b5a363c984812501c24c7e338851702154c7612a809b00e6033298dc64b0d894c6698b8d9b02f2357298bc17102ea35ea98ac00707150026306826125521af4004806900da18ec6b28d730d5a4904102854d1aed4c4e04a80971b114c460d7930580b2074a059c255013601cc05980cc945b15845164d459b1205c46b2430d8f0219ea059c30d04aa026c981808d02ce063c0c5818703024c1404b80b300e6372c6b08d851b46376c06c83db25ba047c0928d4519de015c04340b3811a095404d9303061a4c1404b81810316063c0b380b31b52359c70e83db25ea33d4987c04f26154b7603492dca61701cc04352f580d2010406a8125254b01f406092a50cad02ce046825501364c0c1869305035206040c3818b031e059c30b823d00e60864983930b0166036497a83c91b794c362118110a617025c13186bd0c7619ac984cd6b1c7601a41ed80c0a60f0a9c0f8530584aa01cc0f882a71bf54c063b0868ea5eb025c30683d50a9a2a6410286af0c7e19b406080d91b0611b46e0430d8c2e095404d9303047a01cc046830d054e07b432792f5252e37ea97ac64f006e00842d6859d12fe0f34045839513a213d46e781c71419373e6e78cef073e374294bc60b03fe26bc2b089a88c9f182c4b289690ac2258a186c03325a200dc30b825501364c0c11e81df0c1a182c172830b06260c540b3818f031606041e2830d1ace35946af8d7b1ac235746bb809701b20f6c2368219103e4aa2186c617047a01a418692970a9a193c4ca5297812e386c6eb8dbd1cf6086406c83db2551193e306860b0c0215344b289ab13f6286c13d85d7053a1b5432786dd05b211b46ed82191c390c366d38df91b12381c70280d9012a03841ed846d0015023630b808d25ea026c186929704aa4c0411e9303836e0852980d29725f238fa97fc4f907214bf618a8198a5f3182c19292b1854e0c2a94bc30d1bba37dc0d3806b011a085c30b860b252e02d40b392b11b8a4b8c710823d04a20c4c18792d7851a0c5497c52c3a47a098294bcdf725ea026c30592c31c42092c96b9297061e0c9497dd2c901994a5e04692f5045a383404b806b0c16063c744929d018219bc32186a5255e0a3494b52d7a5ea4b0c71092e31b8a035468b92cf809e487a94bd29706154b0e1868ddd1bee069c97a809b011a085c30b825d047a094410a803325a2368404a92c324c603646e292df1c7d4b0e12892f501360854014929d019a063c744526380d6182c06092a90cde0c54321830b0d4a0a340f0430da5ea023410b860b046208dc7068e21012e0c340b3818f031606047448d811b8a4a7403480d9018219bc32186a524c637dc95492af257b0c54146830aa56b4b0c35052ad8c1a182c954929d2559498e0398255035e498c0f8529382e2042a186d2b5051a4bd404682371c424a4c68b80d700ce0c346e282311c1a182c95e830f04aa05546fb8d5b255e00fc350863b0cae01f471f81210552360295ec30d25794ad61868dc50c164ad41855293a5ea016490f430da526032418692fb1a2d0c3697a808d252609546fb80c9046e3884305830d06160c5496b430da5ea023411b8e21046238340d5828d259e0c3297dd2d925e94be6130923d03c14b4e3c086a0a527064c97a808d046e38841188e0d00b2185c305830f06764b4c94952f5811a4bbc971861725ea4bde0c38160a5eb0234977824b0c164a5c18752e588da4b92979c7830d154bc6070846d02754bbe30b92ed8482)) (q (ReplayFast.packedGroup 6 0x193e3ca879324f902e612e82e50c1a16b42d286010c1602e494c808d016625a44a9895d12ca1f1c3e1864f27921594294853112ce14cc92085cb261a4de44a785bb04ee0b6436d87950ee617ba9bcc135254e035c06c9378a78736242a68d98a61b4b249e15225a44a33aa24fc135093e366a94cc2590c164a6418780b90c2e097419d930d278318343059220a61b18344ae860b12d24c344ad529981721834305818f253238ea986c49b1c7535360348e071c0235340bc930ca77f01a46798e0b1c0204941d28084a74f0f5c1e993a6a587182c0c582a9062502e612e80b9274a096496f860b11a64b0c9df818725a20c4c955801f054e487c6b18da5024a33c29dfd2df0c2e057a961c0b904ba4e9412c92df0c2e4e44961805702c14e4607492d0a587097405c93a504b24b7c90f939701ea1f0c3e3860d12ba254c30589690abe0b94300894f0b8209dc14386d10d8e1bec3ca879d0db60b6409a92a7093a18aa05ec5c1272102e605e80b904b24b7c9df40bd817a4b0c95cc07103164ae2961c2010172096496f9397258633cc6d38d65024a234a961c25900d6182c2bc84f9247e4d1205ec0b904b24b7c9cb80bd0402182c9e0857909f200b401a860d078a077c0358141262625744b292a7076e4b0a9e0c035005a02e412c92df272e02f40ef806b04021834305830f062a25744b287c725520edc2bc83c509f24b0e9b48e04817b02e412c92df0402182c0b380b525660c4c187828d062a4b0c05e40b98c76059c05c806f27814f1e00f8086a74336f40b58d76a6b74d6c90f539184ee4e8205cc9650c7602340ef806b040218342d685a501724f1c959538fa71e35740b48d5ea567059c6d3816902d636249558d64817318ec05c80b5011a080495993e3272235129f1c1df00d618342d685a5278f153432784f9278b14c492093688c77097431d53b380d619c435380c10ace079a931c2050c8f030432386ae9a471e0435647a5a78e348c693463b8c7618fe037808e8c7718fc04693a5277a18ec3d283d507b24eb23d2c08d274a4ef431f863b01b21e94679809727611e9604f82510422085410b8033034a4b44931809519d518ee06c863b013e094410a8029006600dc96893b327ba02543d281251ab94ece30683d507b60f1473d8643831e033231dc0d900d6182c9e2864307aa0f649ed93b30c76195c9f08d77024a23bc2b288eaa7c3183492093991ae600f49efc12500f94f6e3068e05248238029e2c0970f4a04946b2464381b201ac30580c10cd619bc31d86430cae1a949d88d65024a01f447788eb000a15840f153b180d6030433786430d4a19ac31d86bd276118fe9d2806b011a02cc30685ad0b4a4f1431f939727b636f492085311b6a0f64284880314264f746d39297254d4f6e035809907aa0304335866f0c76190c35e86a527b6369c9eec09f04a2084410a8217034a498a9edc06b2763182c9d892ae8c7f4f1496f825127b618fc05892eea7b7183430580b701760f541ed83d926124eb49d9863b0cc24f5c9ecd2211cf54f5e9cc93d5807a029a31fc60b064e0c2c14692df04a20314035860d0c7e49041e2939d006a4b4498980c10cde190c35293caa7a306ac28481e6a79701ac95781e50a12380231fc60b064e0c2c14692df04a201ac31f8d071c0a035c04b80c1264a4aba9c9c7710d4918fe305832706160a3496f825103024ef403593d1029618fc2a693cb0c1a035c675937913f518fe6b28d4d272618fa9e8c099030201ac9e680c10cde190c33f86a527a635946a6863f02924f429e9c06b255d4f466b28d4919e64f3e090810aa79b035c0698ce0a7974c4c03580c10cde190c35292af1aca353431f8e04a79316b42d2864f0a7e14a29e3c223043637229e2c06f27874efc0c093c1810e4d6c00f9288a77f01bc0438617003e013c9688160a77b062c9ddc2a927694ee634b93b78ee2196a9dac07102354ece035860b0cd61a8406093450ac6159c50d53ad8c1a341c9208d02a71301ac9c453a5a74a01c40c582a925660454955861701ce057a9d5c54d1be14e960598d6300d202349d593a51bbe027c1288211042a4e1c10b80331b4a4b4406c816b1b0e025495353a58166358c9cd8069011a4eac3058097274a369406c816b018219ac31d86bd275a4ec6146830b062a099a9d7c12503314eb6034809702d64eac060866f0c8619fc0858125023e33c49c58d46a75718341ea83d9274f37c49208de8a74b025c059939b011a1834305818125be0c9c064830b051a4e949d393ad27520f6c9d553ad8c1a182c0bc93aba44237ca9d4c06901824c9c08853a78c1a182c9d184af1bd237cc9208df10a9a27ec24d8a1aa74b035c0698cf1257e34929cdc0db01c24e6a9d1c60d0c16108c2578df2a7430a140dd82d8a73f1e5436d539d81ae034c1e48ce0a7374b446c353998c1a49041e48d30a72f036406b8ceca72b1704142927b0bdd18fe04c860d0c1635146c480c10cda18fc345813b08da12bc70353938402035c0698cf3259e349a9c8c201030e4a240748d490296349c02280a526574cac331538f82d605c46c1538d8d5e4cae99582629a470864691538b80a2487a9c4c03f00f94e1e30585b10b4a060496f82bd06254e166f885091cd54e0e3c18662a54f4a9c1315381879234929bfc28d255d4df63068d871b32) (q (ReplayFast.packedGroup 6 0x5f40c4816700ce183430592991b5e393406a812500fa195c32d865d0f021dc43b0867b0d2e52ac0878b69092a066aa57c60d0c162da41758b30a95b36f49208db4a9571a64340816700ce0494087848f033552a606082f7294f19c4a52c7610dd552560b393aea7ab1d8434c819890af52540be81872556019c30b860b1abe35b406a93d5066e524c18b94a310ae0bc443e54a3a55605f46af81871ada0c5c0c48d7b292e059ca50c0c1293b19ac3c086bd04cd4f5695581891af6525c0be8d5f01aa059c06580672936030433587810cc252749ea8d1ca93f15fc6c0549da55606246bd949702fa357c06a816700ce032ca4d80c10cd61e0432b814f1a8200fc095807ca937025c0498d65293308b468e54978c1a0f4c1eb8d77248235caa4ac17d030e019c14a92991b5e0354092807d0cae19643c087830cd619ec331818702fa36bc09280d5031239340b380670c1a52546a780dd021a108c72192411c9602641e980c0a92b061c0be8daf01aa0624726816700ce053c696809301820f4c1eb93d71c95524e70882951acd4bf60b380cb0c2e090c6d192fd04e15246305824b27c9523e5a38b8ca91b19cc101948b8e6e1ad2a44cdcb1bf24ba604f92e8a90f0aa490254859a92381ca41c0e728fd51f6a3e8da0845706c4115548180e20462a3fc071031a045aa3ec2d31c1951ee1e28e1aa8df05cc04a946ea8f307540ec947783620902a3ac2471bbd51ce07392b8a8e319d41c787098dde1c22116c09b045a0842a37c2f302721bb4a36c7370d214d8e9b180c08463016411881b103a551ae33680c08e2b0b4c0608715027151a606a80cf1b4a052c692546781be03746c392ab1ac551966fc82d31c214ac630592b0a8c7027ca0f422b813e08ac1095433824250caa30c2570b054ee69dc81989b7f09bc1204d799b7e35e2a2fc0e128bb0494a1c545b80e2062c08a545980ce033c052807f28af4edc332545581c2042aa29c2d3040511ce24383e5091e11caa28c48f1979513e305944ea4db01cc936544f830e5136125830ea89702c41215449812e080a402c5bb1009511e1248270a88b4a240748164a887027430b860d003e017402c814702fa0592a20c2eb063550fe30b8245048650f61238214a8771cdc339866901820f4c1eb93d71b791b763c486dca873019c06a816b0332042ca1bd3230d2d50d63b086b28f87185c94480e902ca028c95587c31a8250ce0958d5ea86301d4a17c34d072550b601e820528570294a14c6b5284f1cdc3345425846e09c2a11d2e31b1550863bb86f4a83f06dc1278214a83b01640b1541b873e364aa0cc6b50032505e39b8648a82b35ec3118d80a82709240f854118bde503e30a87750f121e1aa06c04f02c9502e3b086709b7f36fc6af812f19d136fe094812719d935e66bc8dbf024a343aa04c5f705954c1e0639306a80f01c49fec0e7023149b61249284a48b491425c52058c160c9418548058b9617ba3c9d3a51bc11cb63c4872c8db7097429986298abe160a2f8d26d0db5109e3c989ab084e26fc3058a1b05d6064c18e93fd0de5109e3c985f1084e36441938d8e884f17c42138793032618344fd860b14362014403860102fa051c00f80e911d628140438493090e18a425c812902463392314c4930e761cfc3c487410e5a1e6c90285890c5117c621381030f26064c4d5860d13f6182c50d85b10b4a0b94178899505760b0c4758a190b76172c5028493090e114425c92450be11dde3bc8776a7ff19cc0604427884e25fa986cd91255635b2213c60d13f6182c50d842725564c345024427935609dc2e093ff280e0a1c07a828503861e4c30b859d0b5e35740a58d1d11d603dc4f08413084e0cc46b3824504462592213c42b135618344fd860b143618044df82eb084e27baa01d2e325dd4ffe9ff9406a61b129c98653ff8c16286c4d582770c021b1c3ca86db05b20bac4df87c7132a1b4437d877f0b820b0c50c88eb0b96502a3c9c9ab0c16286c30b879305ca0bac17889bf132a0cd41618a1912fe23ac2dd85cb04ee50249ff9403050e1b4437d877f281717c42288a04a80723ac40286170b3a16bc07a80f70256278420a815f02ca016c955808719d14ffe1618a190b7623ac4bf93ff24f6500aa04c60b143625fc30689fb1b064aac6af94091a8603a494481891b82124c502540991d616742d780f501ee04844f08ced082a015440288eb010e048467654079ad650169558d8e884f17541f2849b084e18a439487410f351e4e4d5860d13f6182c50d860113de175424d86290f2e1e2436e87928e371e2438d53fd8f121b749fe54038b82047c14354018b8209dc14353ff8586286447585cb024e17c29fec9ab0c021e4a9f8c2151bf92d1e18a8b4727e2489a91dc6ad247609829fdc60b149e2acc1758a62a7f306ac9b8d371255d4fde5a38b8ca7eb01ac95781e1269236225a3c60b168e0b9c1788c20968f182c5bd82eb168d4fce18d9273a4e61b6a9f8c2ed166d4fbe10486b10d5e1dc43c186a50d7e4fb695782ed04cd4fae2ea84950c514fa613b8284a7cf392c1ea8e52a7c702749f153e5830e0c4a9f1c213042200cc0659288a7930eac0218080a6f314d4906530d8926366a955c18525554a6601e803f1a5a053c6a747c784f60bc416c47c3824a04846a1814b1a351e4e16c827712fd) (ReplayFast.packedGroup 6 0xc2c08181910c1a129aa1cc067010950ce306860b094d4c7601e80a4a5fb049406a92c69a8738341158ddc871b15e471041098212077e09280d502ce4b1a084c617032602ec0b0812501aa040c0b380671b0e025407094550d0219fc3b087710ce21a3409d8109079237c2084c09502ce16c42d2846d1be6063c1608de5168e0edc06040bb82ce032c061860d0b6216949558187031205f40ef949b0176042416094691bca37cc6d293df2986377c9f18215042e00dc1e28df101320e3418b94af1bc252ac11687611a4a199c052438d824a4f7ca34819928721a64a3387611a8e199c0a780a51a4904260be81870196185c30594630212350c1c683d307b60f5c94e93db0af2215c2918e751b6a390c735857f27320f241e383370482384c72b831704360eac52a4d43812e024c04c8d270dff0f24702438da8c602eca4d817d02ce019c1c68da701aa0494060866f0dfe1dc4001931c8dff526c0be94631b4e049406a81871bfa0424065866b0f0219843499495062a0c5c6fc8271296a085c052438da93605f4955816700ce4bf41c69433024a350c01e80c10cd61e0433080a5042e087c37f8da2871b4bf405d949b02ce019c1c68003263d4bf60be807701aa4e5c06794591b510e360be807725fa52ec0c392fd021202eca4d8133084e05f40b38067018219ac3378671296a1e043b88761071a1a4c33f86eb043607fc0878da91c22066c24a82f8a5fb04240b3806725fa516406094b58176526c0be816700ce1834305866b0cde19c43c087710ec21a4c33f810b021e03746a194ab0336125449f4d439a42053c6a154598266109c0be80d51a420f24a5a8dbca5fb518c0be816700ce028c067838d042e087c060866b0f021a4c97e86ff835e510c0e9438d819e059c03381f9a6c60292084d4630176526c0be8189030e059c06580671c9a370470380d5024a025c08480c10cd619bc3c087710cc21a4c33f949502160c5418b800301ba38746ac8271029e085c0528d3a8213518c0c48e07012e526c0be8dc1024a030c30694c91cf649041e28e6f069e0f6472f8e8900860e7c1e48d3b0afe516410d8e1c8177526c0ef817d0312059c06580c70186019c306828d017637cc6e0946301aa04947038097297e376c02081a925ea01f432b87810dfe18e4a648e7b24820f147378037067a0d3c0fc80191cbe13e4084839f07195326065860b07a20f547378e89298f148c2bc54c58a9a39ea05dc1df02fa061c0b380cb0186019c30680bb28d237946d28dcf27be530c6ef93e3042a085c01b83c51be20264a3587830cc60294692822d1bc20c5c95454c383be4f7c6e7949b02fa3694092946902ce019c04b92a4a7bf00f401f8d25029e351a9d3c06700860eac03f4dcf8c1a4e9a05dd49b02fa032c30594631b9e02ec1e983db07ae4a749ed85790a46215c7358e751b6a4e6409283c70afe00f472b8e130756086ca2c4dcfa98a01046e786ff0f02195ca31949b02fa019ca618da701aa4f7aa61d4c51b9e1c0c3b8866f0266109c0be816700ce01dc04b80c101aa4e5c6d494c3296b1534a5a54c59b9e1c0c3b8866f051a05f40b38067297e37246d1809701aa0302a5ec5830a46384c6da8e43250b035c6e8c31704cd373e146949b0196031ca5e94c5250a030c03380770c1a375c92083c51ba20cf41a784231b9e0e226e4d463297e3722a62d4bd29854bfe06580c7018618347259241078a390c01b833d08464bfc0fc54c3a8c60a34a4d817d02ce032c06380c30c1a07c401b83c51b7a381404b92f4a983108c5db54bda8c60a34a4d8133084e05f40b38099297a15346d394bf25ea3722a5fc0cb018e4a12a5ec28d2936032c0638067297a52fc27c9341253e148c9428dd0a53f0a3406580c7253d52fe06580c70c1607e42bc81af1bb952f604c949b02fa059c065860b297a15e404c806709f24d0429192f51b6952f697a8dc4a963032c06380c300ce183492083c51ae600dc19e834f03f235c427c94a3873e0e2aa4dd2ab031235eca4b81871ada077c6b194631aca05f46af80d502ce019c04b80c10ce61cdc3b1866f0ee21c0c33587810cae04cc21380cb018e030c30693151b0215346bb83c5006e4d24a1dc4f903e54c5606580670c1615e4291885709f235cc6bf83a526294d26311856c90af032c30585150af1077e0be81892556059c065806710ae50ec6af8d7b01aa525c0ef949b018219bc3b886a510ab032c06192af03c24d246b241dfa556061ca1d8d6d02fa357c06a88570b6216940ef82c100ce185c19b8d67062e2154a51543b82fa01dca58943b297703549cb8da8a877215c0be81892556059c03392c7286604946a18dc1029e348404994b928761aa2a5cc0cb01864abc0f094b7a692369a963c067266a1cdc35481e10026001496354b190ae05f40c481670196030c03394b72962370409293350e6e1aa495781e12692381a99ac0670cbe1a0c99a54b790ae05f40b380cb00ce03540678d21029e08b46a18da70242037495792cd021552c642b81670196019c30594b10ec219c435381e103ca003c27c80c10af252ce1ed929ca96352c442b92ab030e16c42d281df0582182ca5994ab296e2662992d32503c952de0be8623296b15fc6e254b390ae4aac0c385b10b4a077c160860d131952c642b92ab030e16c42d281df0582)))) (q (q (ReplayFast.packedGroup 6 0x359a18cc1091ac6077c6bd94970176357404a81670196019c306860b063235dc236854d1966188c6b693871abe0354060866d0f061c4c1df431990aa02ec6ae809502ce030c033860d24820f146b9833d069e14246b88043073e0e2c38087030f061dc431e866f0032030406f80d5019e35046af81551a39077e084818d1ac6063c6b681831abe16c42d282c103be0c5c5a392db1ace527c42a80bb1aba025406a816700ce0c6435487370ce6197c06083b707b24f846bb43198c16078417382ed135d077e084818d1ac6215405d8d5d012a063c6b681831abe03542d885a50582059c06580670c1a182c0ef81e309f24ab42bc8d671b0214246b992411aee0f54060866b0cda1e043c186610d5e0c646b282d30a9a0822956c8550176357404a8d5f01aa35b40b380670c2e097419b93f7297636042b194ca90ab032c06181a5035608546b241df80ce04240c6818f1ada02ec6ae8d630306357c06a81df0d421e0435e885504ce524a42ac18d0212060c6af80d50176357404a8d63031e35b40b380670d521cdc33980c10d4a1dc437486b10cd20c646b281ab05a60bd41048565293d0c6605d818d1aba02540c18d5f01aa032c0618211045a085c98e8d1c83bf02540b380cb0186183442a86a90d421a9439b87810ee219cc35e86e901820bcc1698d65042a084401b8217078a09846bb8d6707aa527a084c5b10b4a040c08481df0632519c172829505824fd49569433052a0b9408180bb03224b2c07082950196030c033860b26860b4c5b181e503c213e40d28579042a383431181a116912d8e0b3860d0d521a9439b87710d061ba408882f7092a126c5b154a98c1a0f541ec94aca5970b9405d81911c76387419894af16554ab608481df0632519c14a81030b62169417282c127ea019c06b94c3255a50cc74480952596381c1698984a597059c06580c30c1a08541088037042e0f1495483d51cf54ab6033829501ae530c9fa80950176059c06580c325964d0c956862307b652a2a53d4a701814ab6956947d042e0842a61c0cb0c1615e427c94b7a47a07929fac0bb02ce032c061939b27ea1a8435287810ee21af437482f70c4636842bf8d8b01ae099a9a1c60d26862cc2a33c0bb296e36440848daf03be4fc408185b10b4a0b040658cd929860c6403394cd0342519c72994d32926035ca5d54d38c16032c2bc860d0b5a16942be94d30a59519e05d8d91012a4fc408181670196019c30683db2996524ca6a81e30d521cdc33987070182519c0678e4b1a5a11b41168c0529af15346fe54d58c1a142472194d3a482392c23689b6a997019c06b94a0a977032c305857909f2078c91ed23d04cd52de065810302123364a61831903be02ec9c38d83299602ec6c1809502ce032c06180670c1636b41928da901ae52ec6e2857909f2099c36087710d4a078c9a294b6a9a308546d354bb9b520f6c9ee93b11b4d0c6608481030176032ca5d8cd9063236449c38d8299b3060c0c78dae8633032c08181092976530c18a81df0b621694a6582c1299a0a6c14993f101c2019c66c81e30d521cdc38394671c960f4c18c54678186183492083c51c860cf421183d70721336606580c70c1613e42bc8e530a120e5c72146498bee0b2218cccd9012a059c03386010ce6192406080d728ce0c6400c86f306920d2ca67c7890ed61662a66d3f101c2059c033860d0c16078435487370d0604442118e432482392c2368b69092a2d8aa65c1df0212040c065860b270e0c2c14692cb80ce03849658dbd08da02540b394b90d521cdc348813aa597059c06580c30c1a49041e28db5006e108c10a81111b4e1a0496592aea98739349c38dc0a977077c08185b10b4a0b9414a82c1275d52be04a80cb0186019c1698e07042a084411681a5042e34ec0f080cf007a51660529427a84e1aa29d7c60b13324e961758984a737366c0c18d82a687182c59d849b165d077e08481030176032c061860d0b6216943058d871b4a4e1c0c182c11bca37cc0ef92db08da37c492083c51bd200dc21182151bbe0b4c59782ed176d4b6e306860b295e0b9c1768bc283bf04246d281831be6373c0658103270e37942d885a5058202ec6c3809502ce030c033860d03be377c10a8211006e085c1e28df108da2d041378de101ae4aa25a0c60d0c162d0460482f11709077e0848da5030637cc0658103270e379405d8d870c1a182c16981df17222e14361c49b1705077e08481a11b490426084945903be1b0c96d828d240a378a96dc10928b2077c9cd945c8d8751640c7810903be37cc9cd812501aa064c081816700ce37849a193a50af637d4361807d274e00f46f383cd1a491b0e32b865b0f021dc433d8697021a4b6c0cf41df831e049406a806703be52ec9d786970d321dc43b0865b0cfe1a94361807d024a059c0338003021a032c06380672986522470e9345084613e41cb8e12a987035413353af82ce03549d754bb824a03540b393b929694b6e306860b091e12544ff41df83be0a340c792051c7602ec6c78095024a03540b3806703324b6c34c80c10ec20f4c1eb866727ae38c2a5ac067008201f2a55c26f066d526e16982f2a92b4edc3605469842e4c72a2cc193020602eca19819082130c54a2c8108a8cf00f40218d2d079a39029f8c0cb018606940d593f0a8b3064c05d860b051a) (q (ReplayFast.packedGroup 6 0x2e145c686c10d7e0edc3b887831cfa39ac32d86af074a080c0028080a93b077c0c9861701720cdc362831712a91b1608480cb0c1615e4291885700ce39347288e43031a0e946b68263024a1b1404287370cbd4c5618b82d31481077e0c981090176032c30b860b03be0f6c1e983d7253a15e42918e6b25630f240b041df891a064c05d810928c64c4c0b380cb018e019c0ef80b325620642972c1af03e614f40ea52b1818219ac3c086bd28c60c646e881af03e20aac71141df891a064c05d810928c64c4c0b3806703be064406083190cd61e0435e8dd11c4638f615594be86330304953866b0f021af46e88dfd043237320efc1090176518c989816700ce077c95883152941077e305818b0326185c19d830b051a02ec08494632626059c03380c10cd619bc3c087710cae1c0c33f9315024a51546c74119818219ac3c086bd1ba2099c7288315256238f2084c0bb02ce019c0ef8319031605fc0848d871b4a37946f98dcf012a0354060866b0f021af408c8dd11bc104662bf81188213032c08c831902fe077c061806702124b946e080d50afe387418b94bb034a06ac10a8e06a5cb032c30581190af213e418c817f0176059c06180670c1a4b946c180d52662522410a8037034a0f1495b80991b3152269898d89268706ac95b53318c1a0f4c1eb9330a5cb032c30581190af213e418c817f02ce019c306809525ca4d0c9fa92b707a60f5ca5653f581ae15fc6d453438196030c0d281ab29a14b9604a81090196182c08c857909f2059c06180670c1a16b42d280d5268614cc296837724824fd40d28013035608549ed83d325c94fd695b81e307a61a843c0857f0d7a374470d534381aa0254084811902ce019c2bf93f526865026060831729394fd6065860b0af2030c1e983d727ea0c5ca5d81a5035608549ed53f59c3e144c7095343823215fc2bd8e1e8213032c30581190af213e418c817f0316077c084816700ce4c346d793f11c9a025406a92b71d0b18341e983d71c961a6e9208e4282334d0c18c817f0316077c05d81670196030c03381191bee36846e28e531d124a7404a80c10cd619bc3c087710cae1a6c35293f51c1a085410881a50362085c6ee8041296a4adc0f08081039604bc14685371c7e3a14a048e8aa7eb02ec6d0809502ce019c94e80c10cda1e0c34582d3027204f4001846d1cfe4d9c20fc3c91a7d04669a183190316077c05d860d023237cc7268d9b083e381c16993f507aa0f64695cd2b1cf54fd620f8e07035602ec6cd809502ce030c033860d018219b433787830ee21abc38182090a9a39ec92083c51cde0cf41a7850910fb528c72f441f8176366c04a81670196031c06180670c1a085401b81a5078a39ec1ea92b709f214241ca8e6e82334d0c18c817f0316059c03386170c1a182c1ed8119066e107c43e8095018219bc3b88703293e4fd46d28de51be2378431194b8a7eb4fd430b818b02fe0cdc06580c30c1a182c0d281a727e20854a4486231b4e3814a5cc31708da30229fac3db02ce019c04a80c10cde1dc43528617031605fc19b92b703c2142414694cb0c4652e49fa8dbd08da4b6aa65c4f90196031c0618e431bfa085401b8398a973188c9fa831719aa4b6a9fac09507b618343058c09299633562368e1a90fb185c18c818b02fe0cdc1ed80bb02ce182c6c88d831b16188c18b887d2995107e18c818b02fe04641ed80bb02ce025c9fa8d911b06362c18b94ca82330f6c9a180bb02ce030c033860d0232109c6c3841f262636249e180c10a9a49041e2866f26fa365419e834f0ee2364c38194a2883f02ec0b380cb018e030c0338215045a00dc0d28d1f01264adc27c8509072a365208cc3db26860c640bf81670196031c0618067012a030433787710d4a4fd420f8da51b4e085401994b9051a046220fd3f5083e0c640bf80c70b5a169466a8e0129a70e5ca66c5810a51335605d80cb0c2e08b40b0441f87b64d0c0b38067012a030433787710e064fd4a4f86710ec21cd433687830e260c640c5860d0b5a1694300860b06ee14c4a668cd51bca37c4311846d06860f045e184a3094232bc263854305a2108420f84b3242153361ed816700ce0254060866f0ee21a9406580c30a1252bc10a81a503c552be306860b1bfa3814311846d195d527e06580c300ce18341da83c5006e0cf41a782151bfe377ca4b93daa7eb0f6c9a1816700ce025406086710ec21bac33787710d4a19b43c187130cd61e0433083190316030c30693f5078a0d3c1e494af293e4f5aa57c0951bce349402180a6a93f019ca4cc5092689525e28494a2a7eb02541ed816727ea392ca33c46d077f15341df53f58c1a1804305862305a62f0c17c8bdd08da11ac232854b0a8a37c466d8297852e0a3c90852cb8c1a4b2c6d753e18a9a2efa9a1c31902fe062c0ef80bb0196183406a80d7019e360c6d78dc11b8a36a4690822d0792369c965cdbd05a615342368bbe8633077c08480bb02ce032c06180671aba358c6bd809510aa525c18c8d65042a00dc9658d8126864adc06b80cf2932359a9a1c0c709f214241cc8d72a597042405d8d5d03be35ec0658d63292e215404a816700ce182c96552b7a56e078a18cc10903be35eca4b8d6310aa02ec6ae809502ce032c033860b06323604965c57909f2078c35487370ce60304956c0d70afe) (ReplayFast.packedGroup 6 0x1c141c7438d8212002405d80cb0c2e0e3499b8e21168e384c1eb83d11c3a386c0c192b0871b0424a3180091bf202ec6c5931302ce032c033860d018219b43c1868b0d5e1c4c1c68e132482386c1dc8b471c4235fe2a683bc968f182ca6343b985a6005400b813f077208221c6c0bb0212518c989800902ce019c060866f0ee21c0c061860d168e387c1d2838d07160cf41a1947a871b032c30584f909fa0e325a3c6710ec21bac05d80091b1604240b380cb018e030c42b8e21168e50cc70e4b47a8c637e4169860d0c16188c5e182f908da0a3470d83c5053300dc0f841198846188c5db400981760424a31931302ce032c06180670c1a182c08c80090af2215c27c85230532370c0bf8183168e030433787710e06372494e8e871afe4d042118e7d07220cf41e2529d874a1b126e4c0bb0212518c989816700ce030433687830d1636547378e011ae60b4c070813f254e11b410d93991cd52d1e08494630176185c5a38d951cde380473a83d305a639ac9cc83c9078e086c1208e570756290a5a3c10928c602ec30b83d707a24e6c7038e871cf60b4c1d283c91a7609045a34dc38532182c06580090212215c2bc852309f2046405d94632626059c30b8d831b4e370c6da82d3074a1b141e88dbd079209046908b478436290a362c06726a50a6600481090196182c2bc852309f2215c08c80bb28c64c4c0b3806719b20a646d78dc31b6a37040c583a507ae357c060842328e10a6608c8cd900120424065860b0af2148c27c88570176518c989816700ce05fc0c08d6d1ca2390c72683a508460f5c326838e8013046405d810928c64c4c0b3806701661b1414c810928c602cc08c80bb2626059c03386170c164a745a380c1001219bc6c18da7066e1dc41698b91171a1c0c2a69466968f0f549df400983060464084946305324a7405d931302ce019c060866b0ce21e043b086bd0dd60024311939b1c0e0b4c179828d297e2d1c6ed400981760424a31931302ce019c06086710ec21bac0bf829905ea00246b282d31ab9002605d810928c64c4c0b38067018219c43b086eb05320bdc14682f50cd61e0435e865702fe046494e80091b9252fc020826100fa1e9409081551a91002605d810928c64c4c0b382d3084e07fc004529d81760424a31931302ce019c6e28e0d28fa060c744929d018219ac33887810ec21af437582f3253e2d1e10c826085330424a3180b3023202ec98981670186019c30692ff053236846e2947d02fe060c6c08e8901c24a74060866d0cde1e0c3b8868b0e0604fc2368e7f24820f1473b833d069e108c1c4839f1ccd0a6603380bb02120464059946325fe4c4c0b380c30c1a2d1c978854d277e030433787710e06519c14c8d83273636640bf9241078a35746ca833d069e108ca0d8388a8cf4efc06180670c1a188c2b0887d030636f492083c51b6a0cf41a7838b073e36c243ec0c300ce183473d9241078a39bc19e834f10f94efe30694a907b64efa14cc2d3023202ec08494632626059c03380c10cda19bc33887830ee21d8434587030dd60be4146946702fe0a64a42c0e10271519ea3186170c1652fc6d1823d261308645294299821252c46bb429185320a4490852f1a626059c3058da71b124c240bf818301823594703866d0cde038431187830ee21a2c33f92f127b6108c08882e7176d2d1e98981670c1a182c2138b47051a519c6d3930902fe060c6b28e0701c24ea43118423196611b49ed546785a626aa9dfc3d9030634aa9acd2411cf54bfea31931302ce1b1666c8daf1b22394c6fe8e4d02fe3a146b680c101c219b43c1871328ce1b12972c21d24211b160b38e85018219bc3b887030c1a392c97f9241051a390c0efc423275104660c980bb0212518c98981670196031c033861703be04640598583066e1b1410b823d048206bc1e481f303e214641468d3d01824aa433783170ee23644698867f1c7b0494a2a4d3da6b239dc1e88e7e8d8b02ec08494632626059c03386c5024a04ac69893bf1c7a4b9410c8d3ca77f52146b252e5843638f2698ce4d031a35b2362c10928c634c43624e3d8c160c5c98a93fb2552299c2b28da09a63019c020807d0cb61dc436082631ba208646fe46c5821250cc06580c725ca376a08cc1df01760424a31931302ce032c033860b0af2215c29186c5042e4efc10c821b1a7a04640c78e871a7634c41e486571cf61e04a648d618cd6030269ec1091ac206346ed8e3d1c75046636293bf0436042442b80cb0c1615e429180bb28c64c4c0b38067293a34c473a81191a7a0f441e48e7ca93b1b149df821b0212215c065860b0af2064c05d94632626059c03386570cb61e043b8866b0d820304a5e8dd107a234b4988c3c91c9535860928d1d26223582698c067010a4e9c1d28e57079a34c29dfc1090196182c2bc852310ae077ca3180771c0e063c0c68dfd1aca3744a4a93be8d8b0424065860b0af2148c05d94632626059c0338617293a09041e486c51c02528c70246c58212185ca31949d04820f24065860b0af2148c0ef80bb2626059c03394ad031e1b14a4f83171b2a36641e892a8a95b0424065860b0af2148c05d94632626059c0338e6f1cf6528e1e892a6a93f042442b861728c6527412083c90196182c2bc852303be064c05d931302ce019c30683370d8a0c5c16992a904ca))) (q (ReplayFast.packedGroup 6 0x46407281830212002406b80cf19aa337c0c08dc927320e3473d86231a6e386ca318d7105a6182c5d083cd0b02396c1d58e7c871b046407281830212002406b80cf19aa337ca318d7103023724169846d0a9a00240c180cf1a76035c70e8b9d079a160472f83ab1d0d04660728183030205fc00480cf0212518c306860b1b463474644838d05a62efc5d78bc3190a15343118dc3023235ea642ce89084636021c6c60d1c9a35b47298d2d08460f241c68c84991318343058dfd1aca381c70684230c46322268ecda301ca060c0bf81810012033c06b810928c61bfc68e8dad05a604646e1846d1b62387208cc41f023238a61e48d3a8233182c08c4dc39cfe39ec31193be9b630424a318009019e03940c186ff030236b4169817f1a3a03846d180bb2626032c1a1846d1d1234ec2a68dc31bb60684a124dad9c9a34b423693109a3b4af41e48d1c8dff381c693846d0dfd368e072818302fe060400480d70212518c30692ad1b4615fca328e1d08462eba6d1c00901ae03940c180cf19ab15fc6948e1d07923352072c00901ae03540848da901ca4be46d640e5801203540678d21079236f40728341079a36c2072c00901aa033c69083c91b7a0424a318da701ca37142a680d71b5202ec9898daf25960b4c6e0818d1abe03846e18da3035e08dc9824dc380ce01040d494190411039600480d527e9002608480bb0196183407280091b2a49045a3939a8533360472980e105a604fa004d4331b86042400480e525ee0a6405d94632626059c03380c128364be40468e2928ce183492080bb0212518c989816700ce030433687830e260a64a3892ff1c6151c6063833d072538a60728e28a8cf0424a318dfaa83719b43c187130d164c4c0b3860d027a04ec00a941b05a6390c729924125fe392aa0dc66d0f061c4c1dd93da8ceb49041df8e4a85eb19d4060429981ca002405d810928c64c4c0b380cb018e030c033860d05ea05fc0c081831b9235c497b82d3018219b433887830ec21a2c3758dc305324904a4292bd9af611b46bb4cdf9d1211b466f4299a8c635c4169860d1cee39bc23686231cd60be41e2828d05310bd6a1982f49b6b4f6c1ea8e0c9aff0ee46bf42f581ca002405d810928c64c4c0b380670c164bdc17a8191018219ac33787810ee21a4c33f8db51af64af46e04db58212518c07280bb05ea002497b931302ce18342368db5248236f4a0d8d769b6b039405d810928c64c4c0b38db51ae6506e09292dc85eb042400480e525ee518c6b880bb2626059c033860d0316372416980c10cda1e0c34586af1b8604e400982030412085c17a8e6f1d124904a6242f581760424a31931302ce019c06086710ec21bac0728009019611b466f862328360bd297bc60d0afe52cc73794c926b1337e3068cde9b9318347218e4d248211b47254d71a7b611b470340e581760424a31931302ce019c6e480e528ce03021c6c54d1c9503960728dc901760424a31931302ce019c1c640e5a866372405d810928c64c4c0b38067018235c497b80e51b860424a31860d0326060466c8dfd1ca651c46b684231c9615342368c84871b030497b80e5001202ec08494632626059c33687830d1604ec070838d1ad935c633787710cfe19ac3c0869325ee002408480bb02ce019c305819125f236b46b892bd824a066495e94549ae34bdc6e481090196031c061860d1af611b46bb83c525620d3c6b852f781ca37246e180bb0212518c989816700ce040c0c58d311bfa394c060866d0f061c4ca3892f71c9551c605d810928c64c4c6e4816700ce039406080cb018e030c30683c525620d3c7205415a62618343059471178604fc0709414a8e351f41698d651c0e188c21184a2a8cf37246e181090176032c06380c30c1a4e6c1e292b1069e364aa1dc40f08bd34be090810c90fb019c092810c884314f40ec40e581760424a3193131b92059c0338dc3018219c43b087350cda1e0c389868b0c1a1804305887d273650ec7068cd71c0a0d0c6978da72866381c311846d078212845e1813b094615242a184b305a203942109210a877370c43e939b01760424a3193131b92059c03380c10cda1e0c35782d328ce080c10b943aa8cf370c08483770012032c06381a50b5a1694a3381f2a877370c43e939b05a602ec0849463262637240b38067018219c43b086eb06ee002406580c70b5a1694a1d94678b02149aa1dc1f704e20a3418a82f2a8370c5413853bf8c1a182c5e18bb708da108c6bb539b8212518c05d9353884e4f0c6d052ff8a9a0f02978c2d1242134be0b3817f0306359470384230c4611b4251487d9b9202ec08494632626059c06580c70186019c30683b5078a0f1c1e4887d1bfe4ac4060487d806e37246e180bb0212518c98981670196031c03380c110fa4ac47338d931a5e188c169803d25e24d9c0bf8db0a5e3182ca608d70a56319bc3b88703067a00dc033839f28760e2a43ec0bb0212518c9898dc902ce019c060866f0ee21c0c06580c72562060ca1d887ca56302ec94fc61702c1387e14681f09b93370c1ec83d728663a226e1c57f001135ae1e28e0499b3336472681811b81215e97c8e3a871b4be46b54009821202ec0b380cb00ce182c0048d8b071a38440c0818b031e02cc6d48d671c3a15e442b8b47024a038427c8e1f1c260e941eb8423021a) (q (ReplayFast.packedGroup 6 0xd9605581370c1a0a46050846a83af023472940ab826e028430683c5069e1402054c13701420094a598175012a019c30b860d05220f1401b8023067a0d3c0559463049235c46ff8df900860e7c06b86ff0182028c33582410f02198437e80a906ca1e9426a81d6815704dc050860d05220f1401b8395048e084c05588718792396a055c217004a183409b924101420f141a794b302ea025403380c10cd61e0432b88710c460f2404a8067018219ac3c0866101564f5c6928509052d21c60338e771cce010c1cf8080872b00947068395019e1bfa148c13701420094a598175012a019c306854b052201cca318d7101820f1c6ff92b10789152e0508009019e205c37f4291804a183409b80a1296605d404a8067018219ac3c0866105220e54235c215006e0f121cac623004a52cc04a817500ce030433987370ec635c46ef85090ad90a4605080951c1a084410a8217036237741e48041015234fa09bc46d004a52cc0ba8095026e0e5470282911c96095412588731cc90a4623683951c0a04dc06480251cfe336c232846b296605d404a800900ce180430582d30c462f742a2854b10e2092470d80d7018219c43b086eb05f20a341488e7c90e300942368e7f0c460e5470282d3026e03240ba80091be206ac438828d052a39f608d92bc90e3019c17c86e90ee21a940f04395804a52cc04a8175026e019c23682471c36035c062941f1cfe0944725862301920a5c27c839727090a5e06086730e6e1d8c2b64137804a11b473f846508d652cc0ba80950012019c30583951c0a21c47258313051a21cc060866d0cde19c43c187710ec21abc33f86a50dd60a5c09b487381aa035c9568dbc90e3381430582d30c4621cc43880cc852f0a5c0594e3d9cfe16b42d2860b1c790e56012846d1cfe52cc0ba8095072a035c0678e1b045a34da732cdf12762386a71ec531270a2f6214bc2b325c64af471e8dbc826f00243058df1052e392c189828d026d0a5e6f881ab19b605d404a860105a6188c101820905f2156c2a58296872b019c04f941f042a37c40148037034a4adc27c8395270904de03392ae804b025400480670c1a009409b8e65014249045d783c51cde381c1a78e5f00860e7c1e48d3b019e4bdc12682571c3a37cc10d81ab0406020473ad3b70d61399609b8025012a019c73d8e65049a095c12c82531c3a37cc7268e0701ae06ac0b98e751cde39f41db93ef244d39f603380c1256e19ac27c87812446195c2bd8e5f27923a1a73ac3d1256e140c2bd8e869ccb04dc73d8025012a00242bf857b1c3a34747438e071cca4c5c03887d70199399606b860b0af213e40338e571cde2d1c6f981ab268a4adc35283b70ee21ac41044e5781ae0f4494e4e3ba47a4aba27dc3251c7504de04a8175026e093412b825909f637247088de5262a15ec72844fb826e1194235846d02ea009404a860d09f649041e3857b2596399472b83ab1ce939961d2839f1cc9379e03383d726ae379a72dc0d7019e34a26f3c0670e061a941c5839f268a379a280c46d02ea025403386ff27b637fc067803d07ae4c4227dc25304ae0934033860119b6381470d8df101ae06ac2b9857b1cfa4c5473592231cb6010c1d580810cae1e0435086ad268a0784101850109f60a3c972531581ae0f5c281929ca6230e7c05dc0bb01814be61cf86c4a5ef18346e152cb8c162e842498b98a587493419292c8a55b4b8c70d4da3a5c6058209bc46d004a0024306860b0af215ec27c8d1d1b46370c004857f1a3a04dc3e980cc826f386c30b81369b4711b40ba809527b61bfc70583d7019e4a7268ec09f102f08540148108826f026c69b82410436205a09acd370482046610d93148213027c0664025826e042408c80250192096468e8e4c804b35ec004860b004a3934189830f051a0c54a2e8dc125be38ea012c2d31a3a381c01480250429046609a809500ce04646d1824d04b2094c6d68dfd1d0a3844067803d043607e26d1c0090c1a368c6e1c0a11b630f1401580cc9b47182c2bc84f90af615fc08c846d021204dc09a809500124af47258e1b1cfa0c4c18780d7051a0c54a2e8dbd270e2d1c73583d7253935ae10c80b8823311b430682d3023200a4012802b019208546b5410980e2042468e8e4d04b24b0c71d4d1d80120b4c6208e06821301c400480670c1a182c23681190212372412c8313061e0a3415983151a3a15e4920857f09f237c470d80d7296d04260388119026a0254004806706ee0f5c68e81091b5934762d685a50c1609642bd83130af20acc2964cd584b2033208cc00905a604646b88c41813e094c0664baf813e094c10a80370c1a0f121c6c4f9256d04661698135012a019c1bb83d701ca1bfc084c0cf007a4d92072c5ad0b4a182c04f941f04a615e42bd852c817719bc9db8080801302ec00480d7019e03946c58d1f079215fc9cd40e58012033c06b8109019618340728181030604649cc838d173a33545d78e4d1cf63a2416993e0975f182c1c6860d18822f0c5d784951771310607281810196042400480d702322e7466a82d31ca6033c9cc8e4b0a9a34b4a319465071a183462083cd0b0239041d58e5099ab032c084800901ae04645ce838d01ca060c0c09463018e18343058dfd1c02381c7068623188a0e4c1cb834d0a3237fc1d58e0a973b2d1c2bf8e12871b) (ReplayFast.packedGroup 6 0x35dc06092ad1cce19b20efc09501c2077a64fc3bf0492518c01280950012019c2bf80c10cda1e0c38992cb012a019c1df8249018201cc01280090c1a327c430c2d310c20332965cdfd03ae4bdc9568e4a993f19b43c18713077e0924a318025012a002497b8c9f1c09489e9138e4aa587518c958c0250012183430584af1cdf18347378e071d12490416993e11cf54ab61a192fe89f713ec70346759c8619d40eb4de79bce045a64fc343077532760b981751c990efe1df88ad84960024305830f004a18343f892c28d37327c2b08c9c8a974c9406043bf804a0024306854b077e15fc9f388ad0d350efe2a580090c1a182c1df923d895e39321dfc54b004a025400480670c1a05d42bf81d7018219b43c18713115a390c03a92411c96489c0668247077d489e306809f29ae22c2456c1d71bca18342d685a506ee142429888ab115a32ac5de80cd048e37f413581ff152d152e01280090c1a182c2a584af0c1a15fca598e8907b20f549ac8e5e8a9702ac2a548b784de08422a5c02500121834305857f0a9637cc6fb8623178622dc45d80cd05a651d22a5c173012a019c2bf80c10a9601d42bf85ad0b4a534a2a5c025001218342d685a50c1614c472f854b0a1222ac5de8caf05a63a1e3118e7d8212381a2a5c66d0f061a2c0b98025012a39942a544a38c46128c657838318890ee61dc83ba9ccf1e0c3894e6585a604f272fc60d0c1639bc73b8623178622dc1698e010213091c0844e5380ce030433587810cae020400292b6877f0efc6fe44a38c46128a714c62313fd34966ef822d1a4937fe696822d1bf9379e06d813a9bc70304993810c800f0304335866f0f021dc432b870300fe001c1c44ddb8c1a182c6e4d2211b5d36c6099860b02d24e3c6d782b3062536b612592f69aff18346a1c0a10789348614a8cdd8a9a2cda37ec0730df9336e306860b244236a25eac60d0c1648846d3822d1a4121c6706822d1a7d1bfe2d685a50c161bfa3c9c68b0d5e1c4c3c9486984ae2d1a433c31717190e36033838c815305cc04a80a890af4e149a1479382e602546bf46ff849a15e42be852c8d8b183430581330c2e0f249108160804b02ac012454b8cde1dc43528e0d013e507c6fb800900ce350c12381a7042a07840148033051a0a5408a8d808a0b0a54963441f86ee0f440728e0486cb094c68e40ab8c1a182c00484ae8153038414a93a8804b183401280a90156490473783650a0a107c72684fb262e05a49a344fb9d1213ec1ec809500ce06ac28492b6883f141404a817305a6107a282c0cf1c51107e744860d248239bc1ec8067018219ac3c08661083e38741e483951a75107e30692411d1239bc1ec8067018219bc3b886a5083e3a24737800900ce16b42d28df30a6206ac28481e710ce0a3414a811b1af50d9601280a91d12183405592411cde0f6405080951c0e507c6f985090a960d9472681730a09152e0548e070156035c2a582471c391416282860d24821b1473745058c1a4904737839f078e397a055c02501523a2404a80091cf602ac06a80d7019e370470e8d3b25c6026c726822d1c0e153416988690a0a1bf612480cc8a0f13f45ea450581ae38740678d3b045a381c7448df30356082435887710d4a141427f85811d0d141603393448a0337cc74485ad0b4a39bc298849f8a122f52116c247045902ae01280a91d1239ec1ea80ab1c9a0d94703854d093e13ee6f988570165127e05483651c0e0254099860b09f6387450d93b1093e26aa27dc0090c16092c27d830e86cb025400480670c16027ca0f8251040237cc10a8313061e085c0d2828d062a078435486a10e6e1e0433986bd018209840b48e1d25c63702055c02501523a241ea809500ce05cc060866d0f061a2c35787130156518c6bf8e06826f08240098138815700940548e8907aa02540b98067018219b43c186af1be602ac703854d05a606ac10440ab815237cc0128e8907aa02540b980670182119c23780ab1c3a027c060866f0ee21a9466e8601254e085c10981a503624adc0f08ddb0a0e14141478225242102ae04f866b0f0219840548095048e08b410894691a7502a60128009026e02a405583650a02033c6d6825525ed14060548025026e02ac1b294b302ea025403380c10cd61e043308501016638441ca8dac8a0304dc055841f8012092497b436582ea02541698365049221c4050860d06ca0f1401b82492966019c060841f0ce219cc31187610e6e1bac3b182f90ada0a3403984f903e9107ea598067018219ac3c086611c42107c1cac21b263902ae0548137004a0e540558501019e36b412588708a03009409b80a9072a02ac0eb80a10c1a0f141a7833d248252cc0ba809500ce030433787710e061bfc12585011bce142437e46ff804a075c0338dc91bca525c72040ab814218341e2834f067a169492085ad0a6252cc0ba809500ce182c16980ab0182033c9cc841f0c462f6428493808157182c0558623135d02ae33787710e0652cc0338e771cce02ac1cf849b07111bf63c98de28a03390c6f493b11c250e5609b83658c1a02840048db08157182c4d740a9804a002430580a90156518c6fe825506260c3c059828d05660c549718d6528be369a055c0250152075c09b80a1296605d404a860d01560d941288247078a37246f28e11069e142406b92f91c81))))) (q (q (q (ReplayFast.packedGroup 6 0x4cfc4584b47862e2d02458c60d1a551c4e30b860d0c16075c7449221066e371418b89b68d8b4cdc71043b981ca00241b283b927b6107e1e980ab1c0d0ee61eb841f0d8a381a14cc3651bf103960ef80250772039414c808d01661c4c42ec06700ee18342d685a50c16268c4ff89fb0ac207fc2a693c513f11c4e0ef80e5053202cc04683b9004a0254099800900ce18342d685a50c1634746ef89ff13f615844fc853106ee4f6c9bb8d4526e6030214cc0e5004a00243068259053219d603987f101990a6630580e504b200241dc8299061e0c5404a8067015637cc0ba94a085330ee414c80090c160394251c25906260a341878315072b019c71d42998012182c072825906260a34033857b25ee34747058299168e0acc99f8e01074a22c214cc3b90012039412c8d1d0c1615e427c92f71c0a0c4c14680950266019c6ef80ab0a964ddc98c40e5804a0254033860d173a030433687830d161c4c14c80e5072a19d45ce84a2872b039414c8b9d012a019c1dc80c10cda1e0c389866b0f021984012885d03ae4ab472583c9072a34b242ec0e5173a376a072c29903be0394a318dfb10ba38042c1886180e614641cb485d81ca518c6fe8299173a025403381df018219c43b087350cda1e0c3458073004a04cc00486170c1a182c42e92db16820cdc910811b28292176a31860d0c160aac2578c8885332e7404a806701ca030433687830d16182c12b829910ba15e443484f90a2a390c94e8e5090bb0094251c0951cc90a6612b94630c1615e443484f90a2a380494e8e0a81cb2e741dc8025012a019c30680e5018219ac336866f0f021e0c3b886bd0d161abc38986a50946218414c8e431bca075c9208e4b268a4bfc27c83412446390214cc025173a025430682d3177e04fc009820304364e6414c93ab1bed0a665ce8095004a0b4c09f80db0c1a21743058bc30012019c9579345051a4c5c08a829890c3128c5ce809500ce0ee44308e431bca37f403a8397013e13e4958486189462e7404a806701ca030433987370ec621846fb8de9015601d49138df290c3128c5ce809500ce0394060866b0f021af41dc80250c1a182c64f88612586032427c931113fe4c5e3068561177e0bac1335311872e39da64fc4a301ca077c01280090c1a182c12d8e0d1c0201d40558c9f1cdd4b0e04f80c10cd61e0435e854b256e0a340d292db0426085c1304861813e21841dc44a3973a025403380e5018219bc3b886a50cda1e0c34584a325860b4c6f2949903ad4b0e012813d812a04f2251c0e5173a0ee404a8067094637946fe81d7013e1424958d2b7193b06941098217254d128e01280e50b4a16b41bb8531173a025403380c10ce21d8439a860d0c1632746fb80ab094637ca64ec02501ca16942d683770a622e7404a8067018219bc3b886a50cd61e0435e83b9193a027c9538267042e4b6c109828d034a078264ec3770c1a182c70693cb0a122ef41788cae90c30854430821081cb2e7404a806701ca3274060866b0f02195c6ed8e431bca06ac1c692230af639049e48e509bb7025403380c10cda1e0c34580251cc9353603380c10cde1dc4352866b0f021af49f64c9d801232741b28dfc993b2e741dc80950012019c060866b0f021af495882671ba20c540d18da6973b05cc0b48ddb1939039607283b9004a025403380c10cda1e0c3458b9d1cca37925cec66f0ee21a9433587810d7a019c9579345051a140c2bd826725b63942072c377077203946fe81731a9a0e942bd8e0a90c3069410b92c28773077c01280090c1a0ee44308e21173a4b94709cd1d1bf2383e2a689fa9a3b094468e4b9d81663784710860d0b5a16941bb85090a6227e2430c3b903be025400480670c1609641898579051a13e44308b9d1bc202ac70e81750a95218600482590c1615e4189857b0b5a16941bb852d054e383a1dcc1df012a019c70881730772030433987370ec6218470980751c2238840558e1d244f188c2b684f9072d21860ef8e1102e60ee401288610156489a430d46310c10ee60ef8e1102e6009404a800900ce030433687830d161abc389931125ca0d941dc8df8a623077c708817306ee0394430c8611bf14be6169829516614b963069320a59708446fe52c3812a019c060866f0ee21a9401292a903c20a3496d52b180120d92913c3770b4a16b4298860d0c1638446f08e211c3a36c63118509195d218604a806703be030433687830d1607ec01280090c1a519442e813f01b603844304d4d812a019c060866f0ee21a9433687830d1619ac3c086bd0cae00946ef8dfd0102000c002813f03c20b9c13348bb9c3a108c6b348b186ee381c7028d650686353421186850e120e22430c1171acd0efe16989a283bf0094004860d0c1609741df807328c609240ef8861173a36c40eb80cd117615944584db1a9664ac2430c24906ee4bdc2bf8d3c83bf0efc124800903be05cc6d892e3278232720efc3bf049201cc09980090c2e077c97180cd013605820efc1df077e0924a31807304ba00940048b9d244e4b0c43092caa44f075c97b9227019921863068860a59718343058e0d1bfa327e31188bb019913ee306860b05a6188c5e141df877e0924a3180090c1a182c64f8313051a15fc04692cb03be12bc27d52cb993e0efc004860b04920c4c1599463004a02540338d6525ee) (ReplayFast.packedGroup 6 0x19c060866f0ee219fc438885690e7048403e4871813222ea42bc0671ace352c4398de08d031a040558870883f00940048da11a4a362c6cc8d951b0e02641ea8d4501ae027c0128067018219ac33787810ee21af4352841f1aba0a5464e81e0883f035c04f841f0066084c10b8262883f002403a8116872b0a3c0ef8025084e0e54a318d25255634ac456860d0012182c2558d250c1a0274004814701d2036c95583771a7a0094213806710ae0264060866f0ee219fc44f841f0a9a32146978d5a883f019c6a4841f1c0d227e4558d8090af019c7028d771aae39ec04b81210846378a33ace1b1bf2153471043959b3e1834004860b095e0a3c0ef8395013a4aac695860d0012051c06d80e906ee34f4033889f018219bc3b8867f195e0a3c0ef83952556227c306809d0012051c06d85b10b4a0b0469583771a7a19d442b93e31177085c45d489f8b4a0ddc2d68531013239fc6bb8e7b270a108c44f48bb80ce4a9a42bce1b2926359c45d8099275119d61ca92ab1a560ddc69e8067195619d4438809710ad0e561bb85a50b5a14c40128da11b0e1424012860b0156366c3118a16851f00940048395051e01cc12b88691b2a2f0e04e80cc851f367c004860d0c1612bc147438d92aa254c1758968851f077c147809d25560024695860d028e009c0748cd304a6019c1c68ddf27be358c6a38df3012e04846e792a4871b077c1ca828f013a4aac0048d2b0c1a051c01380e919a6094c01a8bc317aa0e646ed81ab012e019c27c838d268a0f4c3548d7b1ab21cdc14a81212669334e00480cc97ab35cc6da8d52978735246da8d64851f0094004860d0c1636646c384af004a00241b28d890356109c2a3854f0132362c06b8cd300ce1834300860b01ca366c99892b70182353433787710d4a4a9c95781ff0bb60a3c5e1846988d2118c9084395801218345ea809d028e009c1ca8e0b84ae03321cacbd52556367c0ef8d2b0c1a0274004814701d20e541298cab1bf737c46edcd771aae36d614a8121258d367e01280091a8b18343058d41895e0392695c0d501ae4ce472d4cab86860f4404c860d013a00240a380e901b64aac03380c10cd619b433787810f061dc432b863d0cfe1a944588cab195f358c6a393a31a5d32ae306809d0012051c07480db2556019c0d58019007e350414a92ae9163183404e8009028e03a49558d491aca22c46ef43958c1a0274004839497ab077c012860d0c16362c6cc809917aa095c2bc84f90a2a367c72b816d01ca48846c14bd583be00946c580090c1a182c25780251b0e02640728d9b262a28fe2bd8d9e916304849c441df804a109c004860d0afe22c46c881d7013a051c01a81df0a9a23261e28e4a83bf22c40ef82471bf922c62bf80091162518c12483bf195d22c601280090c1a232445880a12482232e1e28d95006a051a458c8c90afe002430685b10b4a182c46592ab077e0b04257824725560094213860b01ca21c434093db116237c46bb8623052a2cec0ff826b147d1a06306809d0012051c07480db25560094213806701320f542a68ddf1a923594090829502161a043b08671018203540678da70296349a438c02501ca183404e8009028e03a406d92ab00ce38347448bd5012e52cc34087610ce221c406048cb804a00246ca8d2500ea0422464c0090c1a182c25785a50afe16b41bb8531004a0024033860d0c16039446483b501420f1401a833d069e4a246c98da11b364df41cf83d90c460e2c46587030ee219bc06080cf0792347a464c5a50afe16b41bb8531004a109c00485b10c1634f446492ab077e0b041238675012e34ac2a693851cf635dc3118caa9a57183404e8009028e036c955802501ca36046428df7052a4ea4438c0d5019e21c2464c5a50b5a0ddc29880250012182c6d08d871b3634943118509013e091c46480cc877f18341df4d25804a4d4a66dcd6528ba369a657c025084e00246d092f7278532ae2118c968ceb16942d683770a62381c42e867497ab019c6c08d5b10e637da456c1771b0235dc455c54d1ac921ce14a93ce90e337140a58d3e90bb38342848dde8ceb182c7068ddf1aca188c14a8b78883f108c69743bf813a0e560a3802701990a66973865683bf0094004860d1b2237f404e933d028d03960bb817b1af64aac6cd40258012183401280e501aa035c0ef82991cb636a404d83c910e60e54709808c872b096496f92fa853322b40efc299004a039406781df0c1a0e5469681d70792383c72543b99bca075c30685ad0b4a14c4721850919550e563068025077e0a6601280e501ae077c06a860d0c160a6466d8e111c4238a470e4299804a039406781df01aa1834305887117aa37fc14c94631c52381a14cc0e5019e349406a8bd503be21c400480250c1a182c14c8e5f00ea38a473e42998c1a16b42d2860b06ee142429888ab1d0e32ba0efc57f01ca035c004860d004a0a641df8e1081cb009400481df01ca0ee41ca808d01661b141ec8d1d10ba36d21cac3b901ca077c01280090c1a182c12c830f06260c54146841f25ee19d40558d2b072a373c6f94d2b9c360f4c70e441f84b200241b292f7083e381264fc31717090ee607280090c1a182c1dc8e8524790ee61dc82d3004a322630689a2973b086c5234b41a5b62d021dcc0e503be009400483b929661b1438983d907aa)) (q (ReplayFast.packedGroup 6 0x381445b8b44893f0a5424f82d31ac90b46168885785a63372251c00919e60b4c251481783be1bfc06580c3031a158c147871300ef01dc70347c3848e1c4e280821483bf077c381c09f048e205a2b1c5a50b5a14c4004860d0c1633c468b8d03244a36c46884501805211ae010808683bf00240ef857f26a611ac28080750ac61a069ae8cfa8c43002467d807526b9158e2d885a50582183430582d30ac637c46bb8e7f052a2cec31187128acb1cdc34181108ac70b4c2d885a5058218342b18565177e227c2a682951bed15962b1860d0c1612bc2b2461f8aca39bc5a084fb066238fa2b2c46d257a0a546f9456385a618343058b31166e11b42a692a08a030024280935b19f514062d2857f0b5a14c423593530b62077c16082d30a0237c46bb8e7f270a0a5459a450188d615fc9a9933f051d127e14a8d731b02227c24f44a3801233c46748d211a2d11ae2bf93530b6216940ef82c10c1a182c6fe8e051bbe3594706829505a20ddc25784698c1a182c7038d71078b188c5b442d19c1a335c30685ad0b4a18043058e010a62217459a8b6716f22ddc168846f08ce187c2a4854324210b3e31082cf08d10e4e2d885a5058200243068cf119d233ec91292f883bf02342bf935326be077a147c2d30c160a3c2a68bdd0c461402147c5a50b5a14c473b8e8908da160430682d309f62ef46fb85031d15077e004860d19f6341c68b82d30a9a2efc99f922481574f1c08a408d80124dd203bce0d0b5a1694700853110ba52ba012c04f00e2022a004c07703be0094004870280ef077c2b280258012183405580a1078a02ac05081df004a183403b8d8904a211aa03bc28f004a362c6c3860d015649041da81df084e16b42d28077011a14c49be929712c60f24977407780ee02d40ef80090c16128a055c1df00121834055809d028e00cc99d860d015602740048147003e00cc955828f03be00942138393011a19d42b1814b25de02e40e987a48ac701dc0128427256615349d0439383be0024955860d0c1609641878313270e0c5414684af0c1a0274004814701b64aac03b839328ba05e46e043939abe05bc6bd40ab851e01dc05a81df004a0024033860b1b0e362c055809f0402094410a8217061e0c4c0d292d68157009403b80b503be00243058d250946362203bc07701560e4c3e1800900ee077c0558563072502ae0ef8009015636b4695439380ee0284004860d078a01dc147860d2482077c01280670b5a16946c38d951b160e4c046853107b21424a44880327b901de0ef8077001209540398bc30d011f0e00481df0e0709541df468183be01dc2b2c0090ac7182c12a8313054e00946c7407783be16c42d2807701564aac6958395a89e524419282bc8157035c06a81df004a508c6c1407783be002430680ab013a051c019933b072a0a3c0ef8025084e019c03b860b0d02023433a83d907aa158c2b293db135e07fc9b446818c1a02ac04e8009028e009c66a81de872b02ac0ef839504a21a0404b80991c091a060128427051e077c055839504a2096433a808d00ce030433587810cae22c42a693b11be10e56306809d0012051c06d80332556077c033860b061e0c4c9c38215062a0a343e18cdb012e0304335866f0f021dc4349867f0332042c6af40ab851e00946c58d991b0e0e541e980ab1b350e560128d990132077c00480670c1603049ee866f1a4a36243b882590d4a4dfc189428f83be009400485b10b4a182c125830f06260c94a0282bc83bf0094004860d051e364404e8147006a2324012828f261a3644306809d0012051c0748d4f0242036c013803303be34ac213860b01320e546f294631bfa15340eb82570d02107c0bc816b1b92393220fc067083e0302340c3d110d2390a20fc0670cde1dc433f8e1f02150e5604c8025051e4c346c8860d013a00240a380e91a9e04840ef8d2b25324e2432c87830cc60e540b58daf0296029c696439583be0a3c012930d1b22183404e8009028e03a46a781211a564e2432b87810cd60264033860b01820f4c91e428f83be0094004860d0c160a3c1ca807328c6107c6a0860d2482028401280091196183405080090d020f14012800900ce18343058d8b1aba4c4c6d080d707b2030433787710e0635fc19e834f1b260e7c1c48423095e366a340c0091afe00d408b441f80e6095c98143958c1a0094004860b1a82077c306828f248202841da802500120e549728d951bd2035c955814701d22f521cac1df051e18340508009072a0f160a3803507890e561c983b5004a019c6d08d8b1b0e4df41ec80d71afe0d3c6c9839f1ca6192c00781e28727183492080250012019c5d78d7f006a0d3c9448d931b1636546c38d8900860e7c06b80810cae1e0435093450a0628fa147c025084e0a3c20f94631a4a4aac456828f083e518c692860d013a00240a38035072a1a041c98e6a8e2712bc73d439380e60e4a340c28f083e518c692860d013a00240a380e9006a077c69592ab072a019c30580990d0203041e983d525411a06012842728c6227c03986810a9a0e4c70046818cd61e0432b80671ab600fc439441f804a0024306860b1a82077c1478395083e183404e8009028e03a469592ab1bf60a3c0ef8395083e0094213868110ae1b141e983d5076e1c4a42bd3e30132183404e8009028e03a406d8d2b2556) (q (ReplayFast.packedGroup 6 0x16942368b4105820a3e0bf81a2811b01dc10182d10772046c2378467011a0a3c703408d85a2046c2d885a508da2d04046817f0581119e0048cf3244a13ec68843b988ce0ee2237c173012a00242d885a51a2e37dc744806f00d611b45a09333051a0b046ee817f034e078435487370d22379a08dc20300ee05cc04a8009062a046c6838df11c3639ec037933300d652cc6eb83c5257e34da12dcdd71c36185c3058e05047a0b4c984411b80ee0c5410180090c1a182c12d846f093e33c46f9806f08da188c45a92bf0235127e237831500d6046c9678009244a3444311860d0c1627fa08dc3d508ce027c0b980950c2e127c06480cb02364ccc122846b04250f1611180d32551046e0048d11279a188c06086710ec21bac17b828d02360f12237c467062a05cc04a80091a2e3a240379333296611bc95f8d3e88df3774069822308dd119e04f800919ea4ccc23384698042013ca1f821288cf002490f8cf484b7096c046428fa59e11a212dc1a105a1023610185b10b4a023412d82c1259e0f1212dc08d0136080c03b825b00e20332046c07705a20ee4147846901190ee63108df885a3159416880cb018601dc10183b9031a119c10880b1093d11be6fb806b2551119e2d885a50582185c19b84a108ce36946d38dc51abe0a5442b44679682119c2378173012a1804305831701b24fdc1db889f00d2030433887610dd6187c2a685490a86335c6ef829501522cac5a485d525e1187e0b98df71c1a0a54a4d44a18cea5194a4743b98c2e01dc19b8203094237846d486c51c42387403583b885a30b442b2c00926b6341a168c07704060b4499f84a18c2e01dc19b8203253e4b3c004860d0c16345c67692251a220c5c3118c0885a3185c19b8de11b521b14710806b07720b4224fc09f0c2e4bac10843b982e60254306860b08da188c604893f032e065425080c128161cd21c9c09b01990d960048d1719e633b42a682d310cd0b4699f8e1c84070d9430b80770406027c1298211042a06c412282d1034a00a42d885a50c1605fc2bc82c109f24afc0c1817f001233c49128d1119d201ac96d81e301c20a545b1436586ca080a168c0770406027c1298215034a00a4010836505a202240048cf119da4e5c035831729750b4601480210012022c67a420382e601dc2d885a50c16080c065857909f20b446f88e05072605fc0c182c11aee0ee473d43939c0a06ac0358e1b1b7a0c5c06c94ba85a3182c10180cb0af2031c2d885a505a205fc0c182c1051e127c95f8392893f060c0bf84f91bbe381c6b2806b08da038414a92db16c60792147c077051e11a4310428f8c2e09042d885a5058200243068cf31bf2377c7038d6508da0a541478a3885a3080c06380770c2e16c42d28337093e0634160929f05a20b4c95f800919e233d46768ce9062e0a5459541198c2e09040048cf3023233d2101c07702e6025400485651a0e37c4702806b03560b4c30f92cf1c0a386c30b860d0c16090469b821b01a6291c1018a530d5e1e0c33680c1093a4f6230fce0505a6386c30b860d0c160cdc6de8317095e18345c2860b17221b0c73d41359c0a386c30b81348acb01dc306860b0aca488430f862108d24b3c306860b2442002491282d3191111a6169807702e6025430b860d04821bfc234821b01a6291c40a8a4f08da0edc6f980c10356523237fc0090c1a48945ce8ce08c430b4c306860b2442002430b8cf51c3a01bc2369333047a372c523821f257e34a230fc00926b633ca2b2c60d0c1612bc24f4119801233b408c8ce0894719c4060449f8c2e01dc19b849f259e4a7a24fc0090c1a33cc67a8ced244a0b4c64f44698c2e09043068d291a7611b4523828fa6661e920efc0df027101de00481df0186032c03b8ceb0afe1c4c9a94077851e188403b428f83be032c06185b10b4a15fc2348df1051e0b046bb8295093e39fc2d685a50c160b4c59d8b370ac2533459a44698afe077c06580c308d2060c251822b045a08542808095001233c468b8ced19de338403583d5008e158e06893668947077c23481830b62169414782c10afe031c25192bf253d11a62d885a5051e0b042bf807706ee077c06580c3032211a410a8501078b0024306860b19e233a468b92251a220a541e2446988d20b4c30f856288d338346ef8d65052a11a2147c57f03be05fc0c6935f051d158e3068b371662153466f428f8012185c68b92251a2213ec1478cf28a0f1cdc3488138893f3814108826f275e261a1dcc29501c201ac306860b05a606ac5988b3b03ce126c2b286a885a3031c00492bf19e501de04a81df02ce4d2c37f8d3d00ee392c6f281d71c864fc41a1850905a235b407083b90a9a37f46ff822b1b9a011c00c863d0f0619b438080c12682034466c43b98dfe002467d8617077211b47268183260e057a168c6ff03ae185c081817f1a6211b41dc854d051e37f203bc5a503be1bfc2d685310196030c2d8860b00ee37c473f938510ba1bfc73f861702fe063473d86231c7a0b4c1478e0480ef077c37f85a50c2e16c440b82c100ee060c2b1828f0b4a16b429882d10b02127c6f48ddf1bea0b4c2a685068ac716942d685310c2e37dc6c08e770b020a547458503166a51f4147c22d02c101de0ef86ff0196031c061828f0ac601dc438c46b042921761608d77052a2cd45bc82d305d6) (ReplayFast.packedGroup 6 0x35c16981ab04364e341044195a66a051e39b86ec81174abc09f8077a8da1aa2027c0510b62169402792ab0729013e0288077240a0c640a3804f0caa022a0a3c6171b460142046c495151101de046805100ee4b8c30b816100a24b2495f408f8dde1c62046c31900ef0a3402892e3049602643058325290e0c3c9c780c3031e01dc0a380510496182c192830f018e023495f805104960c940478270811b0a3404680510496182c192830f031e0024912860d13f5023603b80510496182c192830f031e030c9719487271e02640468147845608b4100943d042e008490f800919d633b49128cef19c2038402380d1014a04ec33081198f021a22046c0510496182c192830f011a09c406392bf011f185c9998242811b0024101407780a2092c3058325061e063ca43808d04ba0264172860d0c02358c6ae8cd110aa35ec95e83d304e2085c0478d6500ee30141028cb3177e1ac435a82d506361dc439b86f30d4a1c5c3c481e707821dac2e9834906961662047c00900a2521c674824b0c160c9418780c30f8501de2bf889e80a301dc718805100ee388a02ac0d3255e086ca2c405180aa014408c808f02964a3c1e7411980ee046418c41358126034c11180470149021e00c94170d5101de0288055013a0024306807702fa051c013801f010e341c67d808f813205240a592ab001218343058cf519d24f346708ce500d205dc022808f014a198c3c1866d01820f4c9108d10811f002410b821b27c633ca03bc009026a0024047805100ee518c30b833700aa046404c92ab001233d49cb8ce919da01a40bb8317032a339406e811f04b6062468883d3018219ac33787810ee21a4c33f819f02160434146848f1681096e00492ab19d201a404c860d0c16066434c87610ce203041e984af1a2106560048cf319ea333c30b860d0c02182c0a780e919c20904944821b27f6296c0c48a671482151c2a782cf1a21023e08c8d0680ef015495585b10b4a0b0430b8051066e0b12028c07704920154028817d077d014603b808f001233ec028930a811f015403b8073011e504c099842708d601dca31825a811f01dc039808f051a01dc124946300e6015495580090c16341c6768ce919e602640b680690afe345c1ea854d06ca344431182d1288e308410b856b0ebe1d8c3b287710e6e1bbc33f86730d6e030410281950026042a168c54d07aa00249558ce900d233b40b680990c160b444a680c1023e0344672814f19c10d9604e818901990b4633887610dd60024676816d051a0c5417b86231a22062499f407780aa0274306807702fa051c019943d00aa01dc306809d02fa051c00f802702660b442134319801233e2168c08704b70024683820399e615342bf8d1680ef01dc0048135823233ea028c0510c2e503203bc05500ee0466037808f8c2e021c95f805102c90236034806b1ac501de0998427001233c46838ced00d602640b6857f1a2e0f542a68cf327c608ac116821719de3384068804703f1015603b946300aa36649a988691b2a01b41e8808f0232362c6c88d8f001233aca318d89262601cc99980871b0a007c01d804f0432023468f8d5d01a605dc0fc41199b22360c6c583170c2e0cdc0048ceb2666362ca318d890c2e361411e821912a9023e02a807728c615fc9a9405580aa01dc004811919f5015602a807700e64d72046c07302fe0aac08a405580aa0b4c046860d13460024915405580ee518c039800919e60154043408d80ee01cc00486810c2e023c19b807728c601cc004808d1a0e36f495f813482330154985408d80ee023c30b8337011a046202ac04f00aa0f3a08cd463001233cc67a8ced02320b4c1b2831710d2340c2bd8d15079a2dfc1ce8cfe811f01dc03980090406023c67d420380ee01cc0048203011e341a101c0770afe080c039808e8407518c1248073001216742d68d1719e60f542a682d30f261e0c3ae82031a0616042b48d1509f207cc91181af19fe13bc67784df17a1080e1ea80090b0215a427e8d14811b185c98781608113191c1044077811a4f040448d99013201dc6c88d870406362c0048ceb0c2e182c99984671b0a362411e82190719080e6c880e51b1601ac6cd9331001233ac0378315266636141e292bf1a3d02360448d8700d6366404c80771b22362c30b83371b0605b406c808d040636841ea9408840703646c883171b0e01ac2138203076e2d1c14694c3267d080e04c80d902da01aca04411b813e483a046c077011236446c38d8b1b0603646cc809902da01ac6cd93312811022603b860d0c160234725808924423934236800919f64ccc2338e111b9a185c3068dfd047a08644ae4089811a01dc72580951b5e05a404493e71c2236bc06c8de500d6030433687830d5e075c0048cfb00de080c0458dfd003a046a101c00919f601bc0d5854d040a086410d8dcd25b234b208dc06f0c2e4ccc0458021009e091410940899c2236bc06c8de500d6002467d860b01124ccc6e681a7267e030c065857909f2078c35087810d7a098c10b8219259502266d78169001233ec03780951c9a0f4c044809f04a621c2044c00919f6384406c806b00de0c640298088811b183430582d12442080c03b8009011a341c73f8e7b0c46119c0048d072666096a046c11b05a2002404683b91a22119e037809f266611a404343b98b62)))) (q (q (ReplayFast.packedGroup 6 0x105e2e384168823171c20844158b8e10522fdc5c30bf517f62e185fc872f01d41cb404f876a013a33ac09f287903960b980e48ce700249d646718bc2494a337c355246519b60048d168cd7002468846638012343a32dc0091a0d19560048d028c8f002467f4641801233d2310c00919e5187e0048cf08c030024677459d801233b22b2c00919d1153e0048ce4822b002467040ab801233aa042c00919f500ee0048d14804b0214055913922fa42948af80950356045486a80d9004a3eb410d82050d6a1cdc33480a5007600f490f8f1e804b45f408a90d5214a457c7248e45004a3c7c1f5940720110fae06c81690356025403580df025600fc9c486570cb2196c3c087830ee218e434486a10d5a19e434b8019018204ec9a292af040a03ec0cd84c907d60b542ed821d0916484227dd3b900f9077e0bf807125a902ae04280ab213244b48a9809502e60b4c0d582090d6a1cdc34880c1280e3fda060c09503bd02ae05580850182425c8958f0302e6045485f831709f6501c7f94549a536458227dc0d702564ee49c441378ece1aea060c0ab010a04dc03880c109f63b54848854727fa3f3a2a3c0d702564e2432d87710d82374227dc0710a8e4ff427d45478356141e06f80a889f7025c0d582d304121abc3c186bf1d524a147eb40c180e23bf484a90b901ae05cc169831701824ff47f440c1825603040cc44a181ae4e221e2c2df047904de042811582fe4ed2055c08500e202ac84c912d22a602540b982d30356082435a87370d2204dc05480df022a3fda09bc09501b604e2055c085026e0f1484b8095015642fc06c8317004a3e5490f803b00a643ec111932e822b4c1c08a43c5812e06ac0558025078a025c0d582d304121abc3c186bf0942086c7c284ef81b23742250c09705a6082435787830d7e11a47c280d3093f025c16982090d6a1cdc33480a900060292234c0d9062e09821dbc21b04323e2a054c09702e60b4c0544137a256425404b817305a602ac85c80d9004a3e4410d8469040d030604b86990d2a1d843c186b30d1604da055c07102fe02aa042c085018244e48be90a5076e457a237c03b243d0ede9678fad012a06ac10d82050d5e1e0c35f80d304c503060609099225a454c1cc905881834b3c06083b720a23e5414a846b88d64ccc87d446b81a601ac0d38223247e07821dbc09703560edc8148f6f02e60b4c069821b041211a635a87370cd21a4405280030271119e0cf8260878b3dec84880d304360c5c1e0d23b04090efe16290ce876f0a540d5809700d60e647bd821b26e10e660bb81ab012e0b4c07080a981520822060d12b212a41247c8809702e60b4c070821b040e02a628386b4811705cc035829528a9021604580a9227245f4852915f1e3e41ac042812502420efc86a4085810a030480481ab00d63924722815521aa08b41c2c0e102e2035c04a86570cb61e043b8867b0d5a1a5c43e8205033608748fa8487242508b606b807d00860f348e140c181c2035c0d5809500d600fc9c486570f0218e4350937b0032078c19e8385238e01d4060408581ae06ac1db808521a9030603580c10732195c27c8781269d030603e8043285e470a042c12501c205c404a806b02761a3434587710f06196c33f86a50cda01f4042887d03c60304021837f09f208b21dbc3b702420efe0aa9008876f03840b880d7012a055480493890cae1e04344813a85a3025416840a9811602a489590952092025c169817301c20edc09c43b98c3a129a1dbc2d3012e1a3c3b086b30412081c0d281a9042e4c14879434981c205cc1698097069204e21a5c34b2752044424e8683028e0be21a5c49b0932529c17c434980ce1a343b8867f28aa049409090b9045705547f440a9811602a414a902920b23b1c828809501ae0b4c0d582090d5e1ad43c187370d7e1a441158dd1206d08ae0b9809502aa04e406f8fc6815302a476a90992052035c0bb92fd258e424409081551f9d02a60358095069602a20cfc315058902a60b9915320a23c0c97e80d7217e4b1c09081551fe5022e1a4808b015244b48958efd212a3e4404b83b681530a540cf9028811708ac1a4808b012a02a4896912b1dfa3e441dbc2d301ae00f410d942b040d02a60b9809500d602a4785915320b23e7416981ab01c2033c01e82090d621abc3b887830c821a94336801903ce03041cac33d070a13e48c3836580ea0e62054c06b012a02a41a5c2d30356082435887710d4a4aba054c17308c2414478192fd01ae42fc054922f22b2459c1a586350bbe0b221a5c0d7069502a62308315015248bc8b340a981c201ac0b9809501520bdc37486ed0ee21cdc33f86730222126406040a9893a126c054434b869602a424e849116dd0d2e24d848f16dd0d2689c917d214a457c78f8fad012a06ac06b821b271a0812116d1c32446471a045c22d011608ae84a90991ef6425c035809304364fe2045c22d012a05cc1158173012a022c8a9905905a606ac07082d1827e080c10442cf8bee117212dc1830959022e0b9809504b603840458f031f2a035c01e813b0d121e0433080a6811701ac0b9809505a6022a12dc06b012a41447b782d3255e086c9b78206845b08b484a8295205108b604a8173033e08ae896912b20923e4416980e1043604fc1038203a86a1a3a0cfc095052a416476390511ede) (q (ReplayFast.packedGroup 6 0x41220cfd1330e563fa4a399049024a03646f78deb033e07f403e8043079a44ea0fec0e1024a05a432b8119027604e40fe8384833f05a406c81250ed60a3404b846700fa00140cf83c088cf05a406c81250ed60a3432f931b08cd1de60d48041040a39d403e472b80ce03640b48def1bd6025c09580df007e01f432b86590cba197c08c870d25821a6498d813b01f6066c1f08489092211c43958785043a098a3b8c46b259e42e406c8f9104361db499990f28edf234c17182408edb011c0d486e7814a50a4102446b8dce3e4423590f326663bf401e80d30436151a235c0d3043611aa1a9c6150df20c721a8c35306a216e23b5d3350d12522c28b82050cba001403e476980fa4b1434446e79be237b415b469f843211ae0d48207a71a08120cec69f0d610096103819d004a45f484c91531f3a0b4c0d58209291619a423590c501a202a400180a688d745f40d585071fee385c02882bf82ae186a116c6a10dde12da012c051004a081c1169097033a3e548af828d08d63c0c01e80d3057e1b9c35142bf82e60a3415f81e48ecf039c08b42bf807a034c04a806b26ca00f406982bf0ecb1964373d383014d0afe15f80808d4f034c2a3d32b014908b6103819d00a2009414681ab045a3dec10d8547040908b60d5822d0a8f1ac49c981e0892f4e4c9e9422d84120814169821b1f5906761038051033a45f484c91531c2e0b4c0d582090d664c0411690c501823fdc1a4c15b0c350bce0928688845b454c0d5917d213205542838ff6833b4b3c1038051004a08b484b915f1e0602540b982f3217e0c5c3458ff3051a1cd482880e700ae457c18b80d71c06026c03580510a8e04bc8b2915928fe459c0ce81e1034a069c87d834922c60f5c95482170e41067618b86a703ba1a64a5293ff05ee125c0ce4547851a457c18b854703c2001427d4547a2be0c5c06b93d50d4d0bce0288e03056d0afe27c8381072e458a116c207259e01ac0288025051a025c0d582bf05e63c7c7228e49214a435406b873502d20fac9e9906b20121a8c0ee936d0cbe4ffc10282192226039c02b8e4701360144116812f239a51fc8e783d7238e46641a4c0e700e20ab41528101081616e40da835900710bce0d5809700d60a349e986a30d4e07749b68699294a08241698ed52122035c2a383170e6a05b47e782f720524ffc073819d092e51fc85542bf80a20afc72382b6857f0a3402881ab27a61a8c9b6820905a6365c15bc1590c3508ae15b85ab057d081e84a9139225644b4169822b1f22086c0698207291619a417987311df90bce7c880d32256086c84a933321e606a424f422ba12a44e40b9912b05a644b40288025051a4b3c77e822b21720c5c17986e726da0824009946e845708ac84a80df069241240bf82d328de0c540d1422d80ce08b220fc073083d0d2e0bd834a8ec70f6c9a4476182ea4b72005c09900150156049805483f3024c0fc475d80d64ada2a5c06b0a951d6e301928a8eb3026472b464b80da192a3a9c16b25e91d4604b94528e9f0264956474b80da4f423a4c3d326811d0630192028e7f01d4066473782d621f239ac16b25f91cc6049931c817b182405e47298c121f1a393c00924491c8602e81d28e33180c938408180ce020203ec06700f9020e033808280ff019c03f45578c0a155a2aac6050aa9154e30285528aa318142a844758c0e11d2238c60708e113962de84e489cf16f42734139812a04e20f0c06b03c102b604980ac840b025c102413b812a04ea09fc095027d0e2e036838a814b024c05243bd81320ef21c4c06d07110e460368390871f01b41c741e780d6079a0f1c06b03c5079603581e4822301a4088410d80d20432087c069021d042e034810a877702641dd40a78126029a144c5c105110a1e2e082868517170414544038b7e100a203c5bf080d10162df8404880316fc20042858b820a12104c097041117be2dd85ee8c4b180c31242d78c120b5a23bc60708ed0b7630482dc85b7182416d42d98c120b622f9c5bb0be50ffe2df83fe8c4f180c313462b8c0618aa103c097040d13862de84e089c716f427147138ef21db2388c7790e4d1c2e3bc870a8daf1de436b46878ef21a1a387c7790e911a5e3c486968d3f1dc434f470d8f02358231cc7810c711bfe3c0875a8df71e0438846f98df61be2372c6fb0dc91b4637d86d08ddf1d0439f46ed8e821cc2375c7410e511ba63a087208db31d0438746c58ece1d62361c7670ea11aee3b3870c8d6b1d9c3a546458f2a1912357c7950ea51ab63ca874e8d531bbc3b246a58e6e1d8a34cc7610d3118f63c1863c8d3b1e0c34e46158f221852350c78f0c291a5e3c386148d2b1e3430a468f8f1618522ccc76f0b3119163b485988033191400c463d8c7a006231cc639003113ee06a806709f51a2e033816901ae04ac01f84fa8d1303840349292818305a4060468180e6504a33fc5c127d111ce30384728cf7180c9f546798c161b62106c09f041913c62e284f083e301cc0f841f580e607d20f9c07303e507de03981f6842b027c10a420f813e083a108c09f0421084e04f82128c6f182c31b46338c1618ca318c60b0c6118d630586348bf3170c2fc44138b8e104a240c60d0901120e3068482890b1834242447f8c1a11fa08ec0710239045e038811689ef171427b44f38b8a13ca27ac5c509e9) (ReplayFast.packedGroup 6 0x2b4862816901a20f047858491007a03e47fb9473072a416207cc1ab007a124406883bf02d2025403582e501be080c16a80f90c721c3419e84c900fe0de40cc44c981a21d921e0cf9d218a03441df933322050efe10f876c815b454c84c8f9d1c2e386c0568f0b077e0afc7fb43bf83020efc09083c0877f386470a83be88df199405343c1a77641621dfc0df007a033c0d5809500d601f432b865925a6348c31c92c127a64dac10282090bb6132410f878a815b454c0d58f9d2666440c023821f040a522c33480ac870f0304012819b077e0e1c84b8f7b0356086c10286b12726025c06c869907810e1e23783871f2a1b9c09581251fe651cc82846e7807a036436ac76500f90f8e13b82d6870f06ac1c3803d07c50e1e06c809502d234d469983eb1eba51cc7b780e1070e010c7d781250ef23e2c36a84ed03aa085c3b746d581b202540b48f6f01c20e1c0218faf1a6a34cc09288551f6a07f4a1c83a528623ec21c3c125035601ac03e8657061a4b4c38686390e6e4dac19e8387102d11be2378f0311d61b5482886e3a5721b5e00f921e8dab047c9c58ff28d2719fc0dd82d688df23ac34981ab01b211bc3c68e948d334f4c18a87908d2706ac1f18e950d264ef47b7469383560f8c08f938b1eb90f8e06c83e28cef064c0ae43e384361b9a1dfc19b01820efc84b8f7b0356081e10d80d3040d0efe01283b710ba42fa0cfc1810345066e84a819f2255030601292cf0cb60304896909922a63c2c1df819b21890666919918681f319dc34980f903320a1436486f30635066e24880d502d202540d5806b01360b940cd807d0cae196408c92d31a461c3496093d326d6082413d85db0d32416414f8071031651cc36a80cd1fee1cb412c80df01f6463c31c813b07c60f6c24484708d3302541cac0e10729066e021819a872b06ac035807d0cae4b4c3868639072a4daa248c12b024a3fdca399058877f385c15b419b879a4602060d2cf0cb600941df912b1c063c0c06083491fe5030606b9097012a01ac17280df007e1b5c85f81690256128432b86590cba046438692c10d32030409d80f901f6066c13b82d707c2122424886e30dda11c236bc03f212e037c06b809500d6026c0c083270dae41440b881210ed21284146865702321c34375916b07b6459c3e1922e8dd70964066831100ea18bc8b183d722cd1b5e0c093ba847708ec30d43bf915a4b3c32d802505ca22dc06c83bf1daa1b5c7e79473205204940b5815b079a429c02187a500f90efe45b88ad259e196c0128815077e51cc375812502b61daa375d47310fa056c1e6876b02d203640d5806b012e038410186090dd6010c03e865703fa4b4c31c936b067a0cfc27c83651cd11eee021807c8dd7396430d43bf917603640c981ab077e1eec3758217079a057c3e382e10cae075496981e1051a150416347bb832606ac04d8855079a057c3e382e10cae4b4c0f0828d061606ac32b8d23041218243dd890d0b0615d42e080cd03fa0fac0c58fc68daf06ac095803f09421de432b865925a6348c96081e126d608242ed80bd04f60b6436f80f90dae037414f47a581b206ac32b865d25a61a640f08199051a0c543d248bb825604949de8fc6916f22b40d592cf004a0b941db8ed5212206040aa8fcf277600fc814812101ba1de425086570cb2348c9608209017a03e245ac4b50836066ca1b810c916313fc91f81e2915b067c84a48ab8846044244fc70d25c121f606c86ea902b00941db881510e721cc682865b069121ce02b921e90e312a49198357090921a60c784a8902b23ac9678ea9023e4ef4763478f8052074a1dbc19f03560edc06b878f102a1e347c2486783c20a3418448158f1e0edc0cf8025035620547d4885d8302215e19381a290ab035c375481789f20d947d8481581ae025c10d942c8f87118409d4793a636099a3c7c793004a0edc3c787c30f2a3f5a3e1c121206e4ef4867478f8f260edc3c78795801236e41a442038272080c104478f8f260edc3bc8dbb1b6e067c0d5806b012e1e3c7eb478b85aa1e2a3c9c3b7033e00943ca8793001238b415b4793830205540ac93bb0f260024090872a8f2700243c9478b81f21e2c07d47958f2a1f0a3e3c0d7094201f4021900c8f871de40d5806b012e38ac71781550f1e40023bcc0d704321de23cac00903560c9c0ac87950cae4b4c0f0828d0f4b186c2e182c88f2b05640aa800909421e4e6aa861a877f06ac0358097077e08647ef8dd31baa1e3e06f84a1007e195c32c92d31a4618e496081e126d6082426480f901f6176c16a878b8cfe0f8c3c1c6450d8d0efe06b81ab0ef208147ef86b1276e12821dbc19f0356025c0128783076e3e1410d80d3077d0ede3c580d31d2a3ea40d5832726660edc10286b127261e4a3c5c1ab012e1e2c74a821b0f1d125e24b86b08f2707843c8c28d05891e3e10283c10d620c549c981e1051a0b1478a47838f064b3c77043bf840a0f0435883152726078414683be8f174ccc3c5478d8436081a3c5c1ab076e081a3c4c2e102bd1e0e96781590f051e1e31784ac8f07341432d861a8f0318bc12c83108ee338b4718861a8ed735dc395cd750c351bae0d5820688d71bac2cc446783164ed21c2c3150611067e23590b901b200943b88efd033e3e4410d803d014a199489993b70e5601f47f4812528e6))) (q (ReplayFast.packedGroup 6 0x45647f9916520a2039ca3f916701aa425c0b4809500d6381470180f91f2a00f4456916307ae1c3432b8081074a1f1a07cc0e728fe459c06a909702d202547028e03115a458c1eb80f91ca6140c3e340f980ae0e7c2a440a9a2b202a47028e03057d02a631f8f031fe6048440b9050811323ac0128387011204f406a80cf01523e1486781ab0f2a42443b88fd70a0e190c86a40a98152428405480f902aa3ea207cc0a9076e3ea41e0809b04960b52054c33101523dec0aa8fcf02420a3c81440a9866206ac07c815501523dbca3981df1f5a0a3424b40a981c2068c0c080a91f5903e60d5828f034606041cc80f91f8d04f6044813d03323b54848806f01a24afc7bd4199827a02241c388eb004a06649c58ee101a221cc74a4199835618fc334413d833204f43b74199827a428409e8387004a1eec1e0413d8f1a0e1c0d580250dc60cc40d181810c7e1daa07cc50720d502261c3806b012e23ac0128207001203e40448d97212204ac09290a11f9e40a4073947328fe4294855816d115a42a41eb93ff03ba1de43a58698811303e4103838711d600940fe8089027a066415642d18316045a156c1ab012e176c156812521021604841872b0eba13fc2b342ad8bb606ac04b90e30b0243942bf90e707b613fc3ae413da906063c12585db027a04948328325099212b4317908507b221c483b413d831e21740c784ad0c5e439c1ec887121b5022601288eb070e081c07c81fd001201ac04b8395027a02240c880e705a246648e7878b1c8e0f6c1eb91d1238e52041cb9233055a0a9428d885485a307f4044819101ce1de41df40898ece0e540d5806b0dce022416881250ed90b4616981ab00d6025c81b834b21c504f607c8395004a23ac1c3820703fa04f40c686e705a204940c681ab05a6082435893930b02420c9b584f90a060e5c83b413d8ece0e540d586e705a608243599301027a0ee623084a885a306ac16982090d66529481b80e1052a0b4417c84610771217604b806b27fe1a9412590cf064a0c3c30e862f0ad6439a3c5d3ff03ba1e2a3d2c51b0a3e16e224bc2d3092d1e4630e84ae8dcf4354092906a83fb1dc43d293bd0ee206ac035879103fa063428381ab0f220b4c10486b1272601ac373936b102b13e41cb41fd8f22141c1ca879105a61dc440a81fd0dcd2056a3f84a901b6118416847a5a00204ac8674791a01204ac86a47718ee240dc0958fc68ee304840928fd681f3081c00488eb004a03e43b88fcf1b2e0afa3b8c1212142205c814476da1021cae1ed85678afe42121dfc57f035601ac16981730112082435886b327264c04a5281e7027a0be424e856723dd03e601288eb070e081c1df80f902ae21743b84379807a0de207cc00902ae1e4400481ab05a602a410480e10d624e4c39580f903bd0efe1df83b702fe1e941e083bf8662067c19881a30356059c0bf8183077e037c09080a920d50efe0d5806b012e40247e383bf20391b9e804901d202605cc1eb8088893f032c0d143b7a0ca0484800439981c204840549008840f0e1c0d588eb004a081c3738ed51dc219a478a8ed503560e6478f824b064a160479c8271058a15fc10b828d1e76081427f86b12726079a1ccc1691a0a196c0d5806b05a602241cc82091d8e1ac435980e7272652943b683b71d2a127c10b86ed04e10ede0d580e70eda01c404d80cd031a3cdc1ed83b68edb032c126811d1e760a340f3856705f119a67708ea9023e19a43b546e7a7164b3c0ae4207870e00943718206877f0b4c1a5c0e1052a0d2c16842078356081c76a87bb0ed5081e99983bf266606ac10346e3a716196c3b643bfa59e424c1df8f7a840f4b3c10386e31f5a0efc88946e381521b9c06f83bf1eb90e1e4758ded212a37c43718efd00ce0e1c85c80d5025604948998fe92092039ca39947f2272452440a83d7228222b6a40923310fb0a94156886786b221561ab85b8902b42e40b48089002620521c3c6e31dfa00944758855070e3fa242ac1212266412440bc331051d205604b87148dc74e2c3714089812e0b4c04446e391d64ccc87981a9212a3fa406f88152172047c899904901521b8c89c4815804a4ccc8798fe9212a06a49678507040e44e23e3c58122d11f0e95a81e281170a5404592cd03c11eee0c087a58652068a197c32f0c351e46723861a8f1b18fc76a478ba7a61de614694808edf4e2c78a476d9a0a0afa3b5cf1f0a0e3aa224bc49704111d960d394b5256a078239bc33103451bb6195861a8dd70a349da46e78a0e3f7a36ac03d0da91a662bf90ac8cd33b1c3218f14840f0ca41259333040d190e0c5824b064a0aa418445db82d205c481b44c98356025c03593552726219a248c4870d1d0fae1268270878346640d580a901be40021dbc57f1e750e560b9816921a90e1e0ab8df11bda186a1bcc661014d0cf60c7830885ab01c40c580cc847308e430d4207815a09c2101c24b0c85072e0c78cd4833b06a4102819d039502b61718242804b02b4012917883fb045c0cdc035246503e614693d2804b02b40129158818313fc2b44025833606ac10380ad214202b47d483b7033602b401292cf1e2a0304095812503fa4002060c0c101f207f6832819983161d9a07cce2f1c56036443e83cd03fa1eec8d140c19c5638bc1f59000815b00940608387225a42648a98f9d012a) (q (ReplayFast.packedGroup 6 0x115c6e987a900de19ac92e47a98bee01d40378dd51b9e3cc47a18ee51b9a103c794839d05c21ea26e7cdd100ea373a6e9c06f0cd61e8c2e180710c3637546e99069024a434a6eac0c705c2068a6e9c06f1e31373e09290ef1b9e437a6e6c07100de3b2c6e68ee49ba301d4038908d20f6373e1d287e09b9b047c7564dcb8fea065c3ed4b2b818e48540d1473996561ce26e4c2ed0e320c6c6e2c6f90f3936fe17180b104892cde1718b369b6b1b241434d9180ea01cc038812502563ef47e285031f951ea644287a9032e21d23e7c899032e21da3e2cdbf085617dc3e287e1058636d42c185711002364403a807100de1f9c3e783831d8936466df85f708561f146da85830ae220043f082c31b220e941d585370ff61f3c03a807120de0db422b4d918bee01d403887d320fa0e0c3f347d385861f3a3e2c7a30fea1f6c0cb84bd0e761d0c36486f90fea1f6c3d181970bbe0324039807100521f2c162831f063a1f4c12e82e50cfe0b040e185b5042a13c46bb8d910f89370639194009b7f177c2fd860b0b8614fc30d82e10f46031c0d187e10fce36f41c188009b7b01d4038806f20c63c4c09290cc8f9f1e8c3f381070f9d36ee03a80730ae214ba6dcc4cb0a5936de00d802903b111ae2ec846b24f136d62bf858124b2177c19285fa8c97192c0f14db1a4d60c726d7c5b30b6e07026d6c185022d36a60d381e29b4f037c09d4da58bce18ca644c0d326a91c5e23d92868ccf0ef42b486a50e2d04e6169821b0cce04e400180131911199e34893012916199c3a880050149368e236813e822305c407081109b3f0d742dc4d9b8356078c35586a90ad1365e35786c69b27045c1604d918ff6071c3e54d8f8eea1d1c2704d8b8ae217943184d858b9a17b26c1c4c509c116262c4858b1a4936062f382ff0c6935ee2e585ec88e3121c24984709aef0b8c05882409aeb0bb418e4d73a3563c741cf91b49a77170469d4d718d1e493c14247c38f8602026b6c2e50cf3179433c4d67891616fc13d82f119fd35961118f929ac7028404e84829abb026c016801d013a347c6ae4d61981212e2189c313250235822ccc5990dd20ffa6b0c2e11abf026c016801d013a357608081629ab7071c33f4d59895218da6abc55f05ca18ca6aac7750d9250026a9c0f71a9f0a1c6a6c6d10efe497a6a5c09b003a027c01781d9048535262718d478d6a1b32682c2df1a09351613a82869a830f5414b4d3fa49e19fa69ec32d0c3534ee91a867e9a6b171430d4d338eea1b2433f4d31898a138a189c0c501860284305831300a134be0ff85529a5b1114695c3e10801347e050809d1a3d17762ee925a9a530f7c21984009a4b1004691c2870e471b443914d21813602740b04d1f87da121268bc01d005e074a68ac2df0136007404f802f247206641214d118d8a1b82687c6950d6a1382103c3d1040d341e00e802f03b1190e32185529a0b026c04f8dbe9a07182434b4cff8c1233aa329c5d10ca533ee92887988ca70a7c92f86530efd33e638987988e3b1c743474cf590e20ffa679c24f036e07ca678c3ab09be2732085d2c5021533be1248ce099db180c2ad8561251933ae2ad81ff0f0a4e7c16b4ce9837a06fc2dc4ce5812e4ffa670c1af03e518e603581a70c71337e198827099bb0f541a185090721336e04c83d30e1933662e9862699af06040664cd3881e115a327c64f0ee5334629c91f3229614248f34ccfa41617ba657c4c509cd0e262dd940f23f501fe03f838899573d7c0948f46993f0b142fe4c898436322264ec05d020132260529429289132162a683bc9843092c1384c098dde1a822b5c54d0ad5301604f825101992f561e38f5c977b09540f84b9d81ba03847a44b7780d2378a5b7c06109da07625b4c06100712d9e26885e90b7106a60d482190409151e111854696c70614075811c969305ac994810e968f122c25b873b0e7a1c6c3bb840708020e742c485ec9683493c37a4b3b85e247ec9009266966f02c40b24b3184960c4a595d1ff0c4928fe26184e28d5b1ab43a24a3989864a8a3cdc6ef0f35253620885b3248524fe1f68410921b0d541b248cb882216bc30d48c98c1a186a45dc5410bf122de2e1921890e709d4368828490e31ba4350485d8926121c25c485587da104a283c5590a0d205e1f684148f8f0bac16d47bb86da10523cac27505da0a7a3c6c4c10f170db427a47798dbe493ca00477186be10423b7c4cf007111d62498474877f025404c83bf07c21cbc38ec71d08011db62ad85548ed7172c92f472b84a20c3a383c77524bd1b9e07f84148dc7133c26680388d670fb423f46b184d603321dfc489077d1a662ba80cc8cd3508418e46438d8a1a522edc2e50639159e30a858524bd1526a0785ec8a3709dc16e45078132025c1e044c9a81e497a24bc4730e5e11de3bb925e878313142aa43bf87c211da1dbc25127c90e66035870726a207749aa8395801e078a1c3c09907aa1c321a5c01f03a50be60b480e108da002a156c2d305f10a6602e81d8840f0d0c1d281fd87160a6404041df830603320edd05d074a415a0ccc5c503b104f602180d70756020203fc29900fd03e607c9189075245fa07cc39f0746460a054c0a91dc2033c7c240a981aa034474a40898b7206d401c84cd03b5009601288eb011244ac31f8f03015242fc095812f024a) (ReplayFast.packedGroup 6 0x1a1c09887a2809b07346f6827300de01341c28d130f46186c1708dca870b070c1d0839d07660e14404853b0ff613ee26584f0876701cc0378eff28763be21c2c503100101360e68ded04e615ec1d9943b08be171c30d815102b60b84166806f00ca3c747888ed11d220f640268384876707342998ded04e637342e3861b09f60d7c1b682e3105611342f983b30db21df227dc0c700de10441f684a91e7a0e6c7944385812a158a15fc61b05c20b320e6cde70daa14cc29782bf00520e141cf83a309f62d1c2f987750efa1d1c36486ef097a12dc3098487039a070c1d7828b107a24fc41c41cd8a6637b4139807300e215ec0e68dd921ea410c30d8735051a37ba0e6c0d5032601cc03880650082073489e914d2096378c1e3816b00fa451c1c38656839b0734838908b078e0f64284907f1b520d0c1dd869d9cce1a8a0e6c1a700820354092873500fa0a4c32b8659050e4b4c34e81cd03c6130c27047bd80e2460c8ca905b220a0f1c1ec918d0d7702643a944fb84e620221d7c4ed05310e161398df70daa09cc404807500e6450c2c0918901ae01c483c85330192031c2f9877b0efa1aec37783af097a010c092816b0e6a141414684fb070a472236ac52f04e61b546a887bd0f8237dc5a447c18746380c8f847bd9aa201cc03a852b0abe37b41398071085650ec22f85c70f820e7c3f1913f1cc215fc6dd8b2b230a1ef486c47c184e6117c2e3807300ea14ac2af8ded00e239c48a2907d0afe36ec595918b21c21ef606b812502d614143de87410f81354613983ad074a11745a4c0c700ea35448f246d58a5e37b403a8b491c1e0eb41d586d51c2239b459590dc9c2337b41398075287639543dccb2b21ad1b561d5827300ea01c436a943b20de04943dc46d581aa0eac1d6807500e241e48eb8125079a1b547d947b98f7a14e43dc4e0f84e637dc03a827308ba479a5a4c273073e0e941d18b4908ba47725a4c3a3074a14bc6f6827328763a0c5a48b2b21d52d261d182730a5e50ec1d283cd1f72033c1e391ed07a20264039914b23e201c41cf87e3018e019409287b9070614245a491f30f0e47523f1d089287641ca297c7e30a5e0e7c1d28395204e403c1e383cd203e3d8c04c83d1007a033c70180711f9637b430d88011b2336446ea8fda9b2301946c8816b25493836364828a9c07031c6a8452f8fc609cc0638075202e406429788011aa336ec256452f8a722022295c52f0b4e14aa3f1c2731aa237dc29987e28fdb0f247ad47e3901217cc3bd877d0d761bbc1d784b706be122c24387e3102e1fb26a8cded073e0e540544825818e068a1cac02b0036171c2e283751aa102a62bd80a900e63f9c808850907b203240148395201a0d0c333854d042a3fc21cac0731fce16047fa80d7019200a41e4861b1eb20b8c1078ff104364daca138730815316041e383cd0c360e541718dd501510e560398fe31e9e0b8c0398feb1fd20324014820f1fc2086c2a68824815301c403280a91f9a3fe47ee90211eca035c092816b01320f4401e92a4815301c4037806507b2380c0548fd71f8e3fdc7ae812502d6024c01e83949c0714241ec80c900e2019401480990686199c2a6820f1f7e3d447f68fd1007a033c092816b072b01f49db8c88857f032403a807300520afc7ff8fe5073e0e947fe9005078e15ec800900707a20d0c28486670a9a08547f742bf872a380c6f68e071c660afa703c2731bed380e6f6827308be171c595439584e601c41ca844f1b7a0e7c701845f081e4184702c1252195380e833812521a10e56139807500e601c403283950f7a1e7c22691af20ce44d4868839f074a05ac06a91a50be646f42bd83c70ee646fc8db91ff07b214241a18d410a0a0e6433d8390872b09cc03a8455081e0e543afc75f07560e7c8d9475fa3420e948d4439580de01d42bd8d73018e01cc03880651c0246848d3912f20c2432c1ec8509095a03540b5861d0ada1d7c3549393072a0bd2700c07500e201941cf804320c6433406a816b00fa195c32c8387270646b41e480a71f4d36de2768db69bff4edc03e4dfd8b2e162c2124dfb80ea01c481a81211fa937e66c785f296930a545a44df7889a10d44504dbb8bca36ea6fac2eb24f937ce0638027250d37c6039806f1dfe01947a08743052d37be17082c89bdb031c037860b0c1a230e255866a905720ac42481c7118537ae3ba8de98d920a126aacd550be5379e139845c9bcb005c00281fc9bc3177c2fd4dd180e201bc6e84dd7890e1d6a3edc5c324291f4e2f182c30bf51f2e07b84068f8b0f7c1ff47838f060a123d4cd4705091d0e03a806f1e82142479742738f4637846eb82c5018e068c3e987c50f5201bc6ee82731b963b8a139c07300e21fd43ed87cb1b9612f481c873b0e86048436486f9050e0c7413982e50581378e039807100de3bfc825812521751f1606387c49bc31f4c2e180c70952377e17088c88fa7375c3d480711bba421c3e987a91bba01c484387e71bb6031c0d190e9024a1e8a6eec7e70f4610e43fa4ddb80ea01c40378f3d1d9610747984dd78f52375c0388075237646c4834841d0fcd375e06385fd0f8b177c25647a9818e1f1425687a89ba3373c6e88ea300e201bc6e9c11f1d7d37460388dcf00de3b6a6e7cdcf024a04ac7e04dcf9fa604848184dcd804e006c08047a98f46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd1c1078f00868f025c0d5863c8643011408cc0d1014d03e603a806f1a0202a632a8b2a802b0054004404d8b661052024c36d0641005603a806f1bba3cbc22e8273091a115c0388ec51a02195407a8b2b1dbe047c3da848f0f620fb423f83c70829002603a807100de0194026801501f200241a380a9069219547928ec51d4e05e45958edf0766186c0ad8e9302a2024c0688049014e3b4c33080e1023204ec24c8562876701bc03a865516563b7c90a87cf0f590d26054807500e601c403783d700560b3c1a48ef91d863cac59581790846140c76e83b31e1215fc295889c8767140c06c837987320e4400bc011002e1d721a4c2cf00560f5c054806f00ca0e747578b2b1dce186c0ad8e9902a2024c02485631db10d1e00480f9009a01d4039807100de019418c8cf71d463c4c77b8ebf1e220f5c1a3817908460cfc2bd85811ae63c1c28483910e120d2404980d305e90d261a48e9080571234063807100de00ac013860d0aca35fc94484230e4e2252054c06f004e006c2e3810119c500261bc83ab0152002400a8075076610641678e731656438220cc0a9001201d47138b2b21990ece1bc8043075602a407c8015009a01d40c983b30ebe36f42bd8e0123690ece0b780d500ea01c403283b31f8a4064092857b20360f6c03e865719b61c3480980930fd90ece004848d00ea01c416786d520fa04943da8dcd0816186c3d6848f0f62054424043af852a1cd21cac22301490de603a80f9015201c48378e5500121e8c09287b88643132c92142bf8ef617ca054c2bf074a0e7c00480f9002a01c419080a906f20494167907286f31b541678b2b21b10c8600480711c4a41845958e04857f013400a80f9073e0e9415f84230f5902a600483950152403a15fc00900e2418483985f700e235bc15f40f9802a009c00d929b01f10a6e038806f02de05e475a42938e36100a07cc06f0a9e03e43e0835f009a01c414984231d360e940548fca852701bc2a7804d01f21f041af8293074a02a414d423981921bb411c827085370a4c037854f07ae1f040388fcb078e0f340bc901f1ec602641a1803d019e0c8414d83908643033c04c80650c990a4e03783d700e601c40328e9b1d3e0a4c1e383cd02f23aa4746834306423abc28187490e02399c1dd846108da37cc74e432180de01cc74f80650af616047588ea119ba4d4464441f983fe47da07cc015009a12341d983c708ae1f04204847f079a01d403786550c3637cc6ea815c80f301e478983a9234101e61d1839b1e2101562e7925e802b106402680150836002406480c700ea01cc0388ddd00aa40548c48e6d20f2450c06b861b02f2055c86e81250e6a141414691c906420c2202ac3790af6377400480c900e200a41cf88390c3602a40ab80f901ae0ebc0fc807905c6056c107874300aa40e23a1c423024a20747c3821b21810ebe1eb807300e200a4825913d2176108c1d787a10ea643d20fcc0d7073e01c403280290e8640e4838816f075e0f348218f71008207e23a1c3d700ca05e421187a10d0d03e61cf8075005203e486383af0f791a1e06b870d16ee195c001807c86f337740388379074a1aec84443799bba01d40388065231241e43fa80d702f20f1c1e691e11f66336c1bc441b802a01d40268071083646bc35d9066883701d402680710746418c20d87e6802b1a1c20c804d1bba01d4039807100de01947868f2f1d923bfc1eb81790846005479f839d0a063c9c1e383cd1e6a3a5c3a480d3073100563d0806f1a1201cc77f8d0d00e23b2403a8f2f1a16198c03285330c3615ec0ab8f410e863b8c44e80d90ce2005445043a780ea01bc32a861a87430e841d38f248d0f01bc6ee8eaa883301d403784190d0e3a9c75583a10b023aba343c4190d0e0e941d1858120451a1e03a9015075a160480c4419809a106434346bb88461f9a20cc41900ea01cc03880291056055c2c0857f0a561aec1d283a3229642248f984230a12227235dc07500e21fd41e38cfd075a446c86e907923d21aec8f04cfd80ea01c48f5911f20fa43848f186bb87b61aea20cc07500e201bc0ab85810afe10647978ec51dbe106c25a8898883301cc03a852b00e201bc20c8ec91dfe1d0c211889c883301bc20c83a1113212d477347f58fea475c1d691d88feb0ea41d591e68d0f01d434387c10fea16045a38b499cda0ea472a4b47873e0e941d191dc8d0f1a1c30d483d8a1236a209cc1ab0eb90156038815b1ee201cc82580c9018e01940148151041e40ac829816900aa04e4146906d05c20c2241cc7c11cb920ae11a87209013193c40247fb9e660e6c79543818bd20b1a0fcc1a7044607e405283810cca4e4c0f147f580ea01bc6858d01073633f23f1c5df0bf11f06015801b0b8e17141ba46d99ad6188236ac0270036171c080468780e601bc0158d7f0a5f013c32d441d891234aa1e5cd4d28010ece2078dcc868f3c6c1ce8f10868b0f340ae404d809a1fd214dcd910c350a4e04980991d1a0f2c75440158a124d549a88391002a0d1c1a293a905360a4c2f683858c8a1dca0e6c41d0f59013603781cd04e6381c026845d1d5501366f68273039a01d4037804d1a020afc789404d809a37b41398dcd0b8e0afa026c1cd009a37b4037801b005233dc774861b05c6074a098c4c50ab2138a026c1cd04e601346fb84bd0e7a) (ReplayFast.packedGroup 6 0xd401181009a1303d409981629a03181426385cd299e2d2267ec1bb07c5339e175880519c749541f14cafa80249ec4024c8984a60a420dfc1bf036213c2250c55f0941317e93286268f43497c3ba86c90e361e82604cdeb0be51fb630187ec96931dd42f746198b9618643ab487190e210125a3c5f71db520760e1881c9677124c24a8c5e8f6311143d84b2b9c1a1dd2582cad3159e2b5456e8adf11430f8423885cb11412b268ff867a921f2d0418f48c38936467245ac02303b1228692b85ee913b166c30d48998a3606ec33f48958c9e497a43fc4c70ac2155a43bc7130eae155241ecb270cf62c12334c66923f520e60e884f49057493c14348258b7616fc57d481d84ba09123fac1c305151fb634b877510091f9e17580bc8f9f11042218c528f83101c391c72305151ef6004887e8f73177c31a47b58882110c2168c388f63110421689228f5b2f1c2b08bcc8f4310042cb82868f3f180c2e584c88f1f503c2f947818c121814564475f858e38ca3a7c43709911d262218445121d199e1ea86668e87175c59d474182de22d200cc53500311cc65a387f48e2f1224696470182ea368a37bc24b19ad11d624384748ddb0f443a746d58b761d0235dc487245901960c480648ccb1564657465981d636b231cc2ed0e310efe0c78780819f12241df40c7819e1cc2037c0950c1a02646cc92411b2a025c6c494631b0e2ebc6d085ad0b4a18e2015c0c700de01d432a860d0c1600ac46140f1831203c2326c5090729192e04a80970a3518e62848531100518be21683fe8453071c11446198eee17ba2b1c1af03e1151e07b8d28897f0bfc6d244a185ca369224cc24903ed01fe019801f03b1001e0038001002201fa237c1af03e911a62da852c8833049428243bb8b6e0af21d3c21908d10e566f2864a8643063c31784aa853706ac0f342358bd2132c29340f181e21c5a119c1a703c108361f6848083b716e41a8811989a600e206fc5cb252a1892052c51306c9019623e84aa808b03ac95c403f849207ca00dc433087210fc63740198b9a130c6c785ee802b14240f14009801201c403780190aca005400d839f014a186a00dc06f003201c467383950013006400a8009018e01cc038806f00ca375401f835f073e012c1ce8eb91d6a08cc76685810af63af476780d907b2142400d815307923acc76380df02d2002c2368d4108c21e44765401b80de01c42c08ebd1d6a036411980651d1e0f3c2b1801b1d660a6c6f9847d1d9500fe6ea807100de006400a800900ca00fc75a82331d860f341e38e8f1d8e01141e883430232198437d83bb08c237cc2b18eb2807f0e9401f861900e201bc2b28b2b041a0f340ed903b1ece16046db80cf205e151c81641db80e20f341d2803f00ea01cc06a812b06423dcc82681190cca4edca5a84a1208a08d40ed4321879a16046db857b064204ac06a803f00e601c403e86570cb24b4c9c181191ed620f47ba4321825600fc03980711ed240f4190903e841b01c403785650c322cac06480732066411c839812b0b0215ec82a90750942142432b92d326d636a4827820d20810e562b2861a814b01c43e08d6e803701bc03880650b023af4a359383072a029475b8217003508ce064807100de00a404b80931d7608cc747427389120f841ff401980320054139845c86ff12046a142738d7609ca1b0c6252402497a119c233041d07360d3875c81f7302425f40dd83a613d2068c5c70153170c22a40a787ee16e200cc019001204843d140198012006400a81230399006600a83a700320dfc3d64019874e01bc00480190f3e3b8c00a8065014e3cfc1ce8f27079a034474b40a782d601bc06e80c70b023c3406c8b770846376c2bd84ad0c3a37c200cc06f1a16198c1b08d3d00de005400483a708323a5c04980450326342c0398eff0cc6037406480650052029c79e922f08c2186c0a682e31dae083c0b88da71e0a1a3498081ab264600641bd810c814f002402280dd002a108c054889910ee19f49c192c1014e03ec069848b063e12fc20dc6ef0ded10660378d0b0cc60ada1d9c5a90b6e0b021d3c06f0012047c771806f1a16198c5954361801203d43d18dd100de0c6403883611ad22caa1b0c06f0f4600240908cf701ea374418c8b2a84730c6430d40d1808a024c0b5811901a24d8a07cd1c1237215348ae40a982f2108c0864015801201d4039807100de195400a803f01f208e4713913120c60484054875f0b0245dc06b84a10cb24e0c30d80a702b23e9a11cc23901531f0407c807500de02a211cc0f9002a01d4037865506c208e45954361802a03e403a8361104a0cb41d343618b8e48c45a44235846a006a1a3c61b05c6337a11cc0750f8239cc1d58e5481f30054004807501f243341a390c306c201d46d9806f0caa08e21b0c075007e3e0c067846f00ea3e0c06780f51bf600fc6ff4347801203e400a807500e240d406e80f51bf601cc85b84a10cae1964960938301ae00fc03280fb0766435c1b080a7068e3e0c85e8231216218e404c83c921b50ece03a83cd014e3e0a1a4c2eb10110c8608c9457094103e600a800902561e8a00dc01b0f1d0056037807500e23b14004801501f23b7c0b580dd023e043433e938300de01d40388ec51dbe03740398efb01ea03240328029166e0c8474983cd07923c94796804b0682)) (q (ReplayFast.packedGroup 6 0x2062792c1fb076a15522a8c4c50aa13c7e78086789e3b17a42944f1b803a04047474f0d838e2562785d1951f76088c8934f09898e154a73bc2751e1239da3a7c5bb0e9d3c262158f09082535c62de8d709e1303d47444c8d991a138a08cc4d102313c0e1b3841491eb114421b88f493b316f478148958b9622523d4c2bf09c51e0e24589d888ef19ec23b87988ee3071c2ae85bd0f060f740e385d104ea0a1436686d10d6a1dfc273877124bd19963d486649db31c3c927828b050a03d42ca8ed908293bee2ac8efa892f10dc24b4f058aba15645584f03838e159a780c5711b163bfe1018582857f1ad415f4d319a6217ca383c5d10e0d3bf62ae855915053bee2f68d31a41634c2651c5e10a7e17ea3c1c2750f0531c66518c709df312a43dc4ef788ae1f8a772c2c51bc134a613a8d289dc3071c4b44c6b8916121c6354ed986be139a39cc73909713b5e2458a7c811b124c0464ed58c7249946f34bf989262fe2530c56114c13b4e26285529c4b18147124c678916121c6334af38916121c5794ecf838e1ea46984ecba4de3b1e5a082869ae3071c6b845db891a176c3dc4ec590ce0d926d6c5bd1b59348e07b8d2280af057c0b0805702013b0e921806103a53af692f92010c4d125e2e7849691ef065c47b4ebb81de5202739ce7323e93ae62dd879e9c0b1cec7024c7d8a7a31f275ac1971ac13ace1f2848f24953ac607b8d230e2d3ab6019803707ed37c607b8df09d53097c2514ccd8c06181466644f3899613ca753c48d0c693a7e0cb831e9c1b491c92f4cb394f214e4557458b8c0a32ca2b3c5670da20a142c8858b0991318e4ef8539138930962228449189524d6638845112690a7613a85d105393006245848919412f865f08bee8e931d245768b1b08822bea3a4cc010e923832600cae7088e2bd25f0c44d17c124ce245848918011ed661287b51d2a006e499801b18c530966128dfb1d3d31a62438c68984b3184637843b18493a86919852a9d3f312c2178c8e9d3b419c89a8f1721a20ebc8cd4e9b81ee400a06ec0370046133406e4b11964e124c5884b0188ba1042484ce99121210fc5804e9988a210dc4834e978302057a3c7c5bb0f1d23fe47f8439151d3a562288437089a248a749c0c303463482493c927087e114c6184927924e10ec49b4e8f813a026c0b14e8ba1660c5c8824e898b8249822b3c77f0acd3a1e6a183ce81f7113c07d4d2b87ba165c6954bf9892a2fe2742c5cf087636f273fc5a9081217e23fac0f50fe939f6919852c81bf125421b80de9a5734ac20a4e7b836a074a659c6030c0e32ca73bc5d11b7939d600c8aaa9ce71c443974b7b8b9617445bd482b905616142c88d4e9ce320146f4d20d0eea16546f44c8d8b161ea24a1cc8d087e250a6a3cd47147d39be21b844d186d39ae2ae801890e715744394e6988ba368a641c4931905399e0e3895e9ccb14fc2b9852b1cc309242c14873838e21ca72fc5e909a616e272dc1c712cd396624d8493191d39262d985a91c9120ae2dd882a9caf2dac2438b649ca316ec2644e4d8a7626c2725c1c712b9325e2e685cf192d39260f685308a9316ec2a44e47a48a497a720d24f0e1e0a2472084e69c8b482c2f646198a7218646f1482b9b7a1a3c2c5882a9c87132c29e92429c2338443324e1b8ab2386a720c35f01ea105271fcd490515073606c81cc9c7b03d442a41db8bd2076a71dc3ed1c63018402e841490e717044394e2f8ac2378c95d8cd894fb29f42438a7e8ca319442f74e2b8ab638aa667c559199e360a6f7c25d1bdd38ae6f192bb1c3d38a62ae86969c4f071c4aa4da19b4217b2712d2371b05100607b84009c4317346de4e1f8ac2174c312470784ea533c3834c8b8936322a585c48909162c2a651c4890916328a70ec0f70b11386e2ad8a5e9c33108c7b04e178b8235c2203cd23080d1c4e24a862487f718142df85510eae1b1492787130d2a0fec1434e15838e384e26185cd26f128ae2ac855b14551dbe27b84f106e21dba708cd470515383e30185cb1b79383621b8af081f7065c07d4e078dde381624a84b69c071504700c5e31bff115c2fc4dfb8862111c6184cf58b7e33d26f9c5bf1be61a826fbc1c71b4f369c8fd4df38dd2151a6f8cd230a8d37be0c9831e9bbb2ca42b08b2095bf377456f4a2d945a28ca6f6c5df0c6137362e68dcc9bd7071c6f3c2750509367e1ad8d9e9bcb070c6e8435d806e008c1ae4de3898e15842a8487390e618521aec35d069e03723d0c5351b0916262c487a09bbb158456c4ddba4f617b26eac2e506353746265853d09e1373629a85ee880b1b3c36886e90c2a163c2024dcb8bce18d26dec5c1099136de4be898312fe158466c4db38ab21a5a6d6c605098a15646d4d23709c5369e13a8dea9b470f1c20883ef07da350a6d0c7750e5a47d26ccc53914152cae595925e9b2b03f401c4d91a4f617ca6c7c5d509361d6a6c4c79b096d361e6b98c471283114c4a04d73889a11444944c83892a320a373c36f0dcd11de2e584769adf0b7c92e477188561dc258fc5bb0b7a2c7a6b5c3c7082119a61738668911f00244474d5185da19a2446c009111921262dd85c110911d3e2e7874e9a9b00d46a1429181960a4269ec5d92421106e20d831e9a5b04cc28d4d2b81ea0a1a694c0f7050d0f062ac83c09a27175c17686269a1b) (q (ReplayFast.packedGroup 6 0x6ce2da81b31d8516760c39286869700cc1a5402b805605840b2809d0d9603a49c8805f00a215961a78038815702ac7ec8eab024a3f22190c26f048902ae0558ec9025640e2055c11f02423b8a00dc01b0b8a0b8439a861b0c1a4b3c18c8819064a0c9c320859d272e1eec055815f08ba05a4a3986630c7615946bc832101c21d0433547bb8b5e053c3dd48198b8a0b8430d83c900a11ef612882148f3f3dc451846d984021b62102c54d04091cd600d82e1259e171430d845f0f6a198a365c03700664b44345cd7f00a10b4615e82d10571006e2e283cd00361a2c22e88ca8d370fb4580468b80360f340ad862b88ba105a2bcce59190e1254650454596262a6c5e08f85196111c6365828488c72a642b08a9681bb170441240a7900a1dfc37c831b0ee647fc10c8ce71b6d006e3da801b01620f342e280dd00b2074c26792430792029a220c2590af1029e306861b014e054c934848281bb0f3472180b10866006c06e92cf013613d426780af007216cc0a2848108aa49a425680cb030606340f982cd1d3910ce3de8818856b032c256423194921254522419d971614e45bf4159a2e2188c8b640259ed2295200dc19d00b2070c06e80b1079a390c2e281d3099e490c2998441003610cc01283b5014e0b940ac8a65180e2b746088c1f1836121c2e08cec82b3201456d86d4814f160496780510c36054c0ad815908aa0b3434540259c562284582401b888214cc2bd83c900361ed402c81d3035e06cc0198231259e11c40d18471250e0b940e180570c2e118c012858b18020c2c146928305ca151415a80a688e30c2c146928305ca070c0c081870316118c2c58c010a8a009601284711bba158479c8b8703fe2ab22c5cf87150915162c585451ede3e1c2df869b0c563ce439a8b1116351cd605e827708da33ac658469b8f2e221434b45458a8a3ce47ce867f170e1b3c2a686ef096e330a2a2d0f1229e3d1439a908e88c716ec40288090daa1dd43bf86c90df20c7410e80250ac2118c3cf84b3163219fc3d644638ab615146808ce714590876402877f0df20c7436a88090b7608743cf846309661a6a10ec8050efe1be418d877323fe1dd436486d50a8628bc10e8db719ce26aa517cd010cfe28ba00dc5810af614cc028861b02b211541668f3114c231c400d47958bae1e52220c533038611025becbdf05ce2df20cec3cd09ee16041e684f709ea15ec05884cf04264b3c26a83c90f6a11541668f7303393ed6175831c88e3110436a862b0f2e1b243968981050a19fc2cb8bc108e22f2a220c4411f6a17cc50e4fb58eea1b244c1867f135d037605883cd01b938fe16988d88c33156c30c4e2b94ca38fc60f8e2b18353ece8e98f3d23ca476c175839f13393ec687491d3062e46427d7c2c71f593cbe1ce8f2e9f5b466c7d5d1bb0c4646fa597c30b058e2cba7d4d0ed232a0c5c36a4adf8286120256dc77515b61b2433f8ade9f3b37745924b119622124c2b08b0e8d17400c8518f1722f64344798868a9f232d2c5a8844316a93e2e7b4895697f32fe44dc4f2d9e5a402a7c3cbf5175631fc57d8f8583fe2e1a7c1c5a91cf93d9e2f48a910b713cce1758b2c98af46fc8de915b235e46dc1a184fd0a9a199a616cc2d18b6315c6268aef091618142ad8e2118b93a567b38996933326644d782e71385146e28d899a99eb3d9c9d2898698e310cc6388748924f3a544934c718b9620143ba86c918d60bac673867f04321942635cf3313b611345c9488d99ea22162ad8a1890eb2fd41758baa90b331ac6384849857a03bc2dc47bd8f7a223c424800910ea21644458885111a122c7bac2eb19d908be245822e9ee745ec887821922b53dc656581ff16493da67b4896694c3117c53d8a609ed314e44b14cb399662ad2557c1530c350d261a4836095230a047b44a87950e2abc1ef8a90833b0b3453d915b1e2e443c8db91bf008215340ce4a61a37e466c53082eb1a010d2653083491a0329342b08a4e94c329845314aaf94a62ad45598a33155e09dc2dd8d0094f729ec00d4f6f9542124c54d4f6ba3e6475431191f09ed30a0c01c4f6785da0bc44cd4f4384ae07ca75ec5cb1d790d862e583608d0f01ac3434c61a26e3c64834873521a52cee59d8c609e77123423f4c0d828a12125c6cc0f0ac2303256fcb8d0ac22e2a56dcadf15b51eb63d68bc89e732f6c2b08bd6807b3eac8bd91b7226a46bc78b80d30a0600f41034f3787ca126c93c4f35a3f200e407e84129e67111c2218b98998326f429c89b0995b14e44b84441888224d679989348c5718ac66c8cad0926330259cc27718112cbe59c919a923b0bac1768b2e88672474219444198ba32042208cc49e67111c2218c4c9e5b3cb48364f31a33645ec18b90d098cb0bac16b4c6198c2126c6324f2d82423c82795c48f12793ca624a849313cd001e036800696730bb41758b389c7f301c2498c10984b03bc1604bfd85060ae2187c181061d2e4664e8162970f19fc1758cfc970b068c0ae4b8185d63362450c8a10cfe1b443bf85ef100a173460e48a1970e2e145c088a117212f861fa8480886710cc5fa491d97c210c45f0844b123924860e38e3e8037006c6128f2888672ff421989209263111c22989308ee317443b84a7b94f6111c2188a6a94f729ec21d8a689e5324b4217893a9ce3071c73848198012) (ReplayFast.packedGroup 6 0x122c1398597111907a60128ccd00de006c29e81e9079e0ed42c089670426070c117421381ba162c109823109160d245658b211eea2c921a4ca190ab61e1434786af249e378c33f8bd683d314f40128ccd00de0d7c0f48a0706920e0624589e286bb307c56e8b8f1822156c33f848b24690d264e080dd04e6165c446887518fe33b463e4273935a28641758cfe84632f2c58d8f851985084e60f8add18362e3c2ad82770ba6131c2b083fa83d303745288a85154228c45568ab1091609dc2e984c70b320f7c547419d8b16300444683e10a8a301a053c13301ea19da044cb11238901968a88d6521f100f60508564804b0194037801b0b8a029c012888f0426390c6e884cb06d20dc41a581b303a600bc0d7819d251e3a840f482311f06074c0d7802f0696022472f851f08aa0b1c01e42318c2e01449688b9083d3223c01d81e88427009405380650036232c1188a86804b029c032806f003617140128e431ba2132c1b48371069606cc0e98029005e06bc0ce928f1d42157c75e82e500a207a422a8e7d24660e0401e41e99f0629220cec3c71c8500960538065004a12343148360804b09cc7c58c6303d201bc3b587750e361b2405380650036009423f83cf08aa0f741af821307fe070c245835d033a0bac1a4419d95aa19fc0ce435d8ed61dcc8ff87750d92261a012c0a703d222846b182731f16318c03784330ed61dcc8ff87750eaa1b241da835d004a1dbc0e1898705d613242458349978e14e45cc427380de029c22a82cd237907a6053806500361d041e7835f03d21dac3ba871b18c609cc7c586c908aa084c0e1834907fe165c1ef828515fd0d262458b0b0cfe2ee2109c21309e107a603280a70e82006c1e7835f00de07a4118c45523263ee4111821b224a1cd48b741e98ed61dd438d834908c6186452d40a7803614cc29e85f30eea1c6c0538231079e2a1c0f48c2c863f122c4f242318a6617cc3ba86c9014e1d5429e83b5063e006c38d8a87185a01940f4822f038619fc1428bdd175a2f345db859115b508be27a84550427133c109821d8eda45547cf821f220907a61af8a0913ca08bc4f940a78a6617cc3be86ef0a7a0ff4053848d06c2202417587ad091a12dc0acc48b133d029e1fe806f0a6617cc3b991ff0eea1b7429e843300ca006c2e280a70c1a358c4508159079e11fc241836906e213b42bd861b08aa04cc0a1814d007220940668fa903d236bc0fd82010f8e3ec43d6862310790566053860d07fa01bc29985f30ee647fc3ba86c90a7a019400d85c5121a0f1c2bd861b046208740e193330e6a11544c382e502b23ecc311919504363eea4c3cebd1b6e19fc3d6883d8cf62682412c30b1f5d08762f9877f0df213d4267845504260874785862306361db63b6821904463e5a3b6cf8d043643f2118c5f30ee647fc3ba86dd0d920d2441281c304620bac33f876d1d79209627a85b3090204cc0a6845504623ea4175851b04ee1db65148a2d107908768918fb704464642053c3fd00de14cc2f9877f0df21dd438d853d00ca006c3a083cf06be13b42bd846308aa029c0c98fb5134609cc4cf40a79f52087405382e50c463ec210ed1211d160872053c5f30ee647fc75e927d014e1eb424989a288c717cc3b991ff0eea1c6c1a48619148e2a5c2318b808c3309cc2498a7e8a370bac16c44e98c46448a1fec06f0a6617cc3be86ef0a7a006c41283fd079e0da41b884e909da146c246876c8a3714cc2f987750dba10cc6b188a108fe120c01c85b70266050c4c380cd03d207040fd851b12dd0ff6037853d076a14cc2f9877d0c32297452c83fd1c0d18664df89bd0c3226c24c3ca2f137e26e44d9899b1ace261a517ca410e5228d2412c5330a7a17cc3be86ef17f21db61b08b8d096e122c4d946d98c82014436c860087fb295c2458a5c87d70314138406594c201bc00d8065079e488c2c083eb110a2092032c06507fa325c92f43fd80de019454d890d076a0fac3ba86c90eaa2c140e18cef063e19fc5ec8ba108aa334218fcacd16462c9c51984c703fe1db2032ca9b00de0d746bf80a108660fac522825d003617143b5877f0df20c7c0c98b05069606cc5178c63078e490c2d985a706360224175805d02ba019422a8f8b1622132424583fd0f5a4092264c76b0efa172c30185bb0992156c5e48e0717652c468ed862323bd28be54d806f07d630840728a2e960b0f1c27b4a9b80de0fac52280e504ba14cc54d8a8713ca26bc5048a1b13e6182456dc48b0ab61d3a54dc5f30efe1be418d84ad08aa0b347d54a45948a29867218dd10a7a0da41b881d3035e15fc7504a4983b60b1c22a91bc948b01bc4e1806f07d630840728581198228be2568a2e804b067401289bf137a07fc43f4a2f88aa3daa465ccb3185a14e450b48a1828a2f82442c2470421209622a82cd18ad206630d944502c11eee25684828c7707fc16b426d98c607462218dfa81cb032c138406f85c20c5400d85c50c361834136821704de0c84977824103a20144a318baf1a9a487c1da924105224d2c33692870c82021433984ab07b201bc9e680e5255109b62e282e10c36183431d81a10c7e04541368641017201443a0c35d1a8502e610080b904361882136c60d04da4b8c6e180508c771714170861b0b5a00ac31d84f48e6b06c4109463b85c205840b286cb0e41)))) (q (q (ReplayFast.packedGroup 6 0xbb41758b3489073a542414bf9a3f62dd25dfc6070c122efa5dbc125021d2e1606c869e9187069c291803706c922f62e1826f059a33ec0688e3291530f6c386489b938a110c4e54887816205823afc5c30ebd220e1ed875290cb0cb4423c183034520de1768f3290572edc5b082e717fd1ffe4b78e2713751fc657394011731106e0cb841b09711e6e00e802f0fe11aee3cd86ba895f071c7c244538ab2157441341018ffe026c04e815d08a600b400e8101095e204c42344af895e14ec41b47dfa3f649548fb445388a61ffc04d809d1056219444187df02b9219624388869057114c3ff84af005a007429d882b02021f7c40988bd090e22a2415c09b013a0572229c4af08a6230c40987ff095e026c04e815d1a4203d441588651622226a415c53b1036157441548c38ffe026c016801d013a04040ae481386da1db23ffc0c303460b8468280a1013600b478d8e8f24fe4e2c0288599017102b604d809f01591fc60e98dd08fd72fe431c47df9a3e00b400e8100845b123c11647bb8186028404e87ba8faf121c6c747cd8b5616d429347c1a192049482f472184ee1f02257c80d1aea12bc29987d70c12178c061802d003a1f342e082770fbe03d408082871a3e3a4c36887f10ff2068c17184870bf21f2430a87210aba1ffa3efc0c3013602745c247d19a3e12a2257c4af1aea0b12257cd750a6637842fd8d65018612bc06283110fbe1f4440987d70fe21fac17388c29aeb14cc3e983128e43026c016801d005e02740ae8d210e42040420784f69a430b8c6904309818a030c189830888d316ac2344d679e9a137c7ac4d65814202742d484848eb70bc43ad470385c228d2026c36d0099090e1218703048935867228a309a830d9c1e183ce9a5f18345df483986e620e20e7c4cf039e1e2a691d20b09c9340623e922e99f7170c2e387b499f3399c5004ced8b2a0a12646c55d191933ae32b807c99bb15647124cd198ee1f3c65d4cb3888e32ca660cc470f9e309a659c44d18d932c62b9858289332ebc24c85829943171c90c469384ee1a4a23cc307022d0d6e1ad84791a85325e07a8c9690930ae415e818b1092045a64bd40108563642646c1c71721321e29f8f1e98fb0db42084c718c2e08f436c426184c252d262fd0b521ee411477a83af222d315e2e5855d1ce130b62e388c8984337b41019258869f1a2c1a78050983b017c2084b8b85e209ec16b4b45983a2e2c1788b448c9b0f643264c1f84a6085260dd1f705ce4fca603c8250c692fe66e28d7485f706345e484af05f6369258fca0f1cb62602093c127025e2c7a093cef1024e3ada5f0c2e102c10986a4a826097bb39442e885cf16992f5e1da847e979b173c72842d984f60b625e4c18d27692f0e15982ab06712f0604b80951eed1b5e25f8312873306dc12781f087171b5ca4040178732005c1c54baf84ae07da5d6c0f71b692e465c8858719192e466f485ee8e0f17043834b8d83da074a23bc43708ed18962e685610c492e1e67c92669703183492e4b7d85be52aa597c0610079176e3f1842b0d2e358437985da964f05f45e140bb80ce02ea592c09f013608fc3e44b21813e093c06648ab82f222aa566cacd0de52c7e092904296270b9475347e180121f82588c5cf079512f60cb84bc824304841434b058baa33ec33d4aff9b8a3ed256dc487096d2b3636e8aac95630b2c19a4aad84ee0b6254dc48b0886391a543c121023e3b9a53fc60904ee1912532c6c90c1209dc695864494c337546d24a5d84de160a52cc07500e601c452bc5e90aca16d4160404d809a13d2119cce90429069e2918f42810f069c0438232855b05cc1564a4981620f3a2a8c5590aa129162ac8ed2946b182c69a4a318ab2360a109c603042528be2e08b1e945b02646a04a2980d24c7a17cc3d305f11d8604a87609343142466e934d03c9243e4879400930f16f471448ff84d203322a3c54704ee348a268c4d1246515de2f285770c65232e6c585710cf214f477f488f9c66186a446c60b243121d6305861a907b09340ef482586060c0406647c19d8e3ed23dbd0031e2e0484833464f8c9e35ea3d6c4930e31016e02d805f02b91db604d80a1079d1d063988f271e5e3cfa39ac27705d611c233bc5a90b5603ca1b5c4cd06d6490a30cc11301e5114e229844d08a21eaa229c7b708a6221a2ccd2e300a1162e29085b88acb17a429644e9a22a13a4893454587da0fc49434239a8c601bc29441bf837e0852037c5730429006e00d82e300de0b342e2863f0471147e0be9286899305940b080e91939120e5be8c2288c7090c122826b042910ce24a822c87ff131c69743fb85d6317c33f422783fe1f1a012c1ff044d006e012842b00360fec1b68da3079d0ff647f8aa087f71ed401243e19b9e3b6c6e98ea286bb0fb4242815108290d266cb85528173190405c811484e709dc28d423183f604cc16d422f84320c6a109c6090c0a2f720f4c609159906761b68e42804b009400d836d1cd20f3a05ec67f014f08641f14025804a28740128ccd00de037400d85c503d2084c7218dd109960d7c1b88369038606cc0e9858b035e029c0ce835d0c1a3e0c72f8455165d029e5288aa114ca28c41758277017a122c3e080a708e1084e0f48025199a01bc00d8967045e13dc1e781c3076a084a117cccd01ba0d7c50389c113c6) (q (ReplayFast.packedGroup 6 0x35404a80291eb6005ca188f5900864a9200bc3db07a63d9400b8f5c8053001c7ab81871e9202540c78f6103163d1c02980031ec600047a7816707ae108c3438260800f000c7b1800704c1005e1aa80a4800f001c7a3817f1e9603540c28f49012a06347b080031ec600047a7806b02ce15ec2778f6511521af2003c0031ec6001c03d857b1ec9001e0008f4f00063d8c0b382f30a09000e0008f4f002e03547a5817f02fa06047a38f491eae0a54014800301161a0c28b800503ba197400384f903c900a600b80d71ea601ec2bf8f64802f01040008f4f02ce00a47ad8503074a005a014c0011e9e01040b38d1b1a3219bc7ae80990052014c7ab807d1e8e48cc01a88ad1ea901f614a88150a95014e0c0818b1e9604947a340298cde3d740148f6100a64e9c103405380023d3c035816719b6195a020c0b700523d841eb80411eb500a60008f4f02ce06340c781831e8e00a47ab404187a63412014c4191e95008606b800d8c7e3a32003c08307560e947ac92231eb5000e0bf817d1e8e1a247a440018002032c1078f54800318fc0038f651e8e3a3403d80010005001e7a380cb001a07c402981a7051a3d6c31f8e8d024a3d2c7aa817d030606047a48b9d1ec23d5c00388aa801b008490f800d00023d1a006c1af036e3d447a5817d03023d247ab82d30afe3d447a68f53047e08644a940078cfa1a149b68709000e06940d781b71e9a3d443a882170432337c7a9400783e6069c27c85151eb63d8c1eb83a503ed000e7a581811eae060c7b0817d1e92032c00181f303e2014c27c828d1eca1a2434186a50ec5000e7a581811eae05f47a481b71c7e3d42000ce8d01aa04940008f6500a606bc0db8f4d1ea2010403e86570cbe0c3498d80031eae001c1d38d828007059c0c38029173a0432000ce8d024a03540b38d6502060034000800314510036092810301aa059c087807d001a042a087c07b00ce059c06a92a480a7032c0f985151ec6069c7ad81f1051a13e40b380531d1a0e940978f6107ae09947a3842303ee1c14087412f831a063c0c18f47000e3d2a029cf63243e4a3c02984f31ace239a03dc07b1ebe32ac097817f1e9501ee03d8f63059e3d5217bc35708290bce06b82618b023d4a0cac8151eb501ee7aa8d65019606547a7807b1e8e083e1558db6832b13fc0b381951e8e05fc7a580d511620e941d58f5b040f50c47ac4195824a3d2c0c181811ec23d5c14a81e50d561aa43b1407b824a3d2c0c08f5703063d84311855f00d2065403d863713a907de211838e832b06047ab81831ec2188c1ed817d1e9202540b380cb09460bd4a5286a90ada13e40fb8cf3051a0ab47a84103851a032c0f88399035e3d447a680970206220c2808e8c82070a341cc8f51012e032c0f881af1e9a00840fb921f1d1a001c3a98f6307b214647ad401180223d441c884f919e5001e0ca81031eca3a3406a81670196019c68d8d19000e0a349368f4d00822ebc0f8839900fa13e429085231ea24edc0dc8f5b16d2081c1eb8f5d06b63d82003c1031eca3a3406a8167000e3d34020876900fa3d2432b8189061a3d845db842311863d6a003c1031eca3a3406a841f1eb60e9400394391ec2195c0c4830d05e63d220cace8d01aa3d5c0b380cb1ea60c5c0ca828d0f264cd20cace8d1eae0c5c06a85631e9a098410b82191ea206dc10741039d1a03547ab81670196040c7a481891ec2188c17b8f53032a13bc14686c10ac64edca5a8f4c85ef3a3406a81031e9206247b083db05ee0a349368f4d0ea60e6404b8f5085ef3d5c7b0862307b6157c06a8167266a1a943b184f90c6e33bc40887531e99065606a8317032a0bda20fc0cb0a463382003c0d502ce0e9421183d7000d040e0b38e8d012a040c7ad84fd07b24a72081c193020604cc0c880951d1a346c68c841f006e06bc7a683650a4a1d4c0dc83d506b63d7220fce8d083e0f54682441f81c202540b380cb083d306614681f0818301d408080cd180a09541258f511e9e3d4c04b81ab19aa035c060875c910706040c78f4b11063d82014c02f0052370c2918c189b8700dc017802906ca306660c8f5a9b6f07c401994809b6b0eac6d1c365069a3d626c1cd831ea5335608084ff19aa3d92672c4f9049e3d4412b8f6500d23394352856d03cf032c30e8623095a3d82088c1e7259a04426cbc23f0432255a1dfc325077d3646092811c9b1f16047b14d838afa3d8a5b4c09726a9219e433923286a30d445b44d7982ee3d541558f469aeb19647a4411d823a3d1a60cc1cb1c3118b610c826284cb0aac7aa41a98a9a025c0d482190d6e4db435486bf28d615ac177826488f70a9c7aa42b18cde3d6a09cc097027105b60308d1b1a32059c0b7816d02d605a47b08f571e8e3d24038809d01d612b42548b630c5a11ec15881b518311f0e2bd8f62818302d427f936b0d561aa4060854d0f863d72060c0c11acb0f641ea8f5b1a0b19bc7ae48b189fe003c72947c382ce01d427f8c051ea206ac9b588b125a6086432b8f4d078e3d6409e93331d19003e000800f0f85144e03a85131ec604042b981de98330d4401c4bff82ce4ed23bcc77915592efe3028bbe97b3112c2288c6c97a72794175899e96f32fc41758ba6968b2d145ec82e716f12d0e5ba8c1905ce2f4a599cb3316860bc45c44b3385da0bac5994b35968a) (ReplayFast.packedGroup 6 0xf641278007004218fc74684f903d600a47ae83c71eb2010c19f839f03f900a67b28f5104ba18fc746854d13a20e7c7ac8b6f1e9a08fc10c8964804f01cc00093031eba01cc0008b21019a3d4408087c31eca15344034007800e3d4a007c28d17fe3d1a003cd8f020202d40038101000213fc2818f651eb6093439f4007800e2004003807500e601c42998469001e17a415e80711e8e032431f8e8d1a36346404187a2801f3d54003800f00ea01cc299852b019200041df83251b160c42007c63f1d1a01cc7a7807100523d1c299800300023d5c52c81770a0a36447aa87371e95001e0038f65020214cc31f8e8d0002020403e8f4f0a560334034824b1eae009c0068f4702ee0a546b2800e804f18fc0138e8c80fb040403e40818202020405ac07d1e9d02960dc81f28103001c7b2863f1d1a00040848f5100d24dac969865701023d6c1ec808a810318fc7468db50c7e3a3404080431b45022e1d28394800f04040034083868e02da03ec0010df901de08b8f4680d300a4746400d80060032014c0d51e9600847a980010e6e3d52013c3ab040d0056000807316423d4432f931b0cae1bfc0338101019a1bf412b82551ea63d947ab802107aa0e1c13382ef0ad500467a58e8d002a004401880a102023d747b183d1014a3d6a00ac00100e63d3c1d787871ead00467a58e8d00fa095c12c8f4f075e3d5a001c03503363d6c00a8f4900060f5c1e880771ec1000e0148f4f00223d840cd8f5b0002000c01080831ea60304126824709523d947a8850905361a74013400380063d1c0088f61002a3d24034816b1e960514917406980523d3c0cd8f5b00d23d5c041825104b23d447b28097035614243ae406980063d1c0148f4f052a020c0088f61002a3d2401a8069013201de7ae847d1a8501a60148f4f00063d1c0349355272601dc7b2825327a63d4203bc19b1eb614240f2402980223d84041824f1ea2095c7b2809704923d4c01080031e8e01a412a8f5702ee0bd40478027000212a2013c0151e92066c7ad846108fa1bb47ae4011804e3d3c0088255010500467ab819b1eb6036c0018f47005222ac34287092646009c7a78179084601a403b93a916d2004203bc0211ea609240414029804e3d3c03b8f5300420a340018f4702f200cc0fa8ce503e1009e0148f5303363d6c0138f650a12020c0cd8f5b00063d1c06d824704963d447ab8295016a22aa013c029004e3d4a014c01f0052487c746403f8a120de2014c02100063d1c0bc819b1eb6108c01983790a12140c7b28f630052025c60f8f508053000c7a381791eaa066c7ad842301b62ddc9d4812519560a3414a8f4b1eae0c9c3244015802a00a47b28027804e00b4003c001000d00567a98083004200a47b2803f1e9e000c7a3817103363d6c06d803504b2094c7ab8f5105a60054085810e805300fc7a780031e8e05c40cd8f5b0a120f6404180291ea60084045829501d63d5a014c08303363d6c01f8f4f00063d1c0b880db0002091c1258f511eae06ac169829500521d2c7b086a325e60ee409f408b83363d6c1ec80031e8e05c404a803f1e9e14242a5403f806603bc0458021007e3d4a045c1030116093c12a8f51021e3d5a045c0ef0115040e0cd8f5b004e00b400083d91c163d92077c03301de095423d81f081df03bc7b1810300420982081c4f91eae03bc7b185150206066c7ad8f6507b2000c7a38171012a01a4013802d00024ffc0a3810d0199043e0018f47012a05c406d80690e2904361278f5103ce0ab2081c19b1eb63d941ec80031e8e05c404a806901b600d4000828d00ee3d4c010839928d64ffc7a892f30d4a0b4c09f84611a863d742a687010ade1e447b040ef8006066c099853301de095c04140ef8cee1f3429385b301e503ae12582511ea63d44010813881af3d5c6028f508183000c7a38027005a00041018f570dfa0a547a740b7824a3d2a007c00f0a9502d6966829a80ef09240198c18802b1a349c981ab052a0782001c035002a035c04180031eca095c7a7807704a63d449e9828d016d01de04180031eca095c7a7806b01d63d2412c8f5704a63d44169824d1ea6008405a809501b600d4351939325e6042c9aa40158106000c7b282571e9e094c7a881ab049a3d4c01082591eae03ac7a480ef01da346c68c84f90f4a3d6c086807703c5000e04180031ea6091c1248f511e9e0304351801509f24daa00ac0c10d46020c0018f5304923d3c1238f510356040c00a8f5a820700d41b240c181d63d2404180031ea6092c7ab82471ea20b4c1248f4f035602d406d803526da4bcc104813f0a9a040a001c0031e9e3d5415580b6800700d406083d90005030601080b501d63d2404a8035000248cc7ad85090dd6152a05ac08301d63d2407780ed006a009c0168001016a02fc0ba816902e63d847a58f57039618fc12a8f651d1a3d3c0608f5b0c9a0e7c7ac81a3078e121417d40c18002346c68c80c11ec614441b2410d82e6036c01a82d30272042e09f83d1020711846a18f5c81af0d947ad40b780024ed2045c03303e5020e013802d00fb0004066407b8a3a162a029c61d0ad901061408e491cbd00a621185090221005e7ab81771e8e05cc6ba400d8002045a003c24d0199000e9198f5a800300340008f4f00d6059c0018f63000e3d5c0c08187031e014c7a58f491ec2))) (q (ReplayFast.packedGroup 6 0x16cc3c543bb82660eea217c43507ca123c23544258ba6124c933441f8bf210ac1d3441d83f60b6a20cc5bd19b90e4617385f1072110166ed9400826b04d4996936087b320dc5d043d1995a25f21e2c2ef15d50ee617583b8877f1cec379819724de2c4c25c43bb959a0c72094cea502523f0a1dcc31d28422012124c1f319e6092411f439585be51341ca43af9c9a26ea14ac07104aa0a521d3cdc108390e660798118872b1cac11f439185ce0b621c7cfdb150e40ea1c3c2eb135507960f2876a870b0b340ba437983861f9a1abc2eb11290d465998b42868f16ac2d185b10b6e08ca11cc5b50b5616c42db8ce904710d061f2849b08490cfe178867a864b17442e58b60864315e465a4209885e082209fc197027d0c5e2ea8712804b156c01242f58b660bd2177c2ef0cf10a262cf828881734bbc05c431184de0f12186c09317810bee2e0856685ef16fc20242f587e63e0a015c61700550bce2ad8ece8453157411442ef9b763c0215dc2df06410ae61408e5e856314ec6cc42ad869a0bda155cc2f188a125461e407588fa01d214dc05d24e90a5e13b8384852b16a41dd417b82f6188c14b42898b4e16d42d68ec484cf03fc07e8118827f3ed4a10813e84cb0b9c0fe426386da0dac92185b3099e10543738d9484c312543ad424f8ae212fa107c107041d0936381801a845b06c460f422384de51e4190421b85c230b2107c2f104f62c12104c48b1c0d081e0f681c083fb09ec2ee41f78baa0baca208dc524cd07ae264824483cf16ec3f641e5a8423ed2034c2df00d1006600c835f1b9a1dd4532877283c7071c51f41e18f823c3a0eec5590aba298a0d4c5e7057211e415e41a78b7a16fc61341a589a608520cdc89b087624c20cac40f0205061604b926282f309dc14441778bc614fc33c85711bc20a9c294417585760af412a80a482e316fc38e4105820a18d20b6c5bb2821059e304827b299d051e2ae81c70e8e1b2467684e2827b0bac75c876b112a1dfc259813c827f11443b5413d8df23ed209ccd330ed504be21b8054823b0bac33d411198ba313421b8c3a821f4934004410d806e39f2085c487086a08b2084c5350b9a4e52082c335066620f4319400587aa0012081c05f1a1a0dd2051c0a304360192077c255067903ae2f2863481b70b9c1788bea81af0174a0e40c98d1e163427040c18aa6344416b40bf85be30b205dc91d167d02de2498738816b15e4662408b88861522041c18f0cf102062e0921c80fb0dbc20a40778b9e279a003c0071f423e3c10c8f9880eb062425440738f6e01cc7e0812d1d7d01ce09481231d4501c62d485b7057501a6137833280a73cf47a086231e41000e0398002808704cc1698485076a38ba01fc55f14b900a60ff8b8a804f1174209402184ea2eb43ba91fc802f00e48fc8f02802b30046348c6e802302bc1b783ce801f096466b400da42a09c2004c2e1066d001e0039157043e441a003c223043643fa002c3411909000e0d78350800300240028f5b00ea001c00a8f4f0c7e3a3401080670002000c3e18101019a094c7a88097001a4d5409c93b709f204f46d1400d800600147ad807500021f0c08080cd04b2005a001c0051eb620540068f5d1eca00147ad800100ea000c0078c051ea2153400a8f4f0012366a001c00d1eba02640028f5b001201d400380151e9e008400080110272000c06b4011800a0652001c009000e00547a7802100060004013854a801f3d5c000817b1ec20e5c33c84ac801b00141584009800a3d6c03a80011aca3d940048f6107a63d749818573121900266b28f65001a3d1c0028f5b0c7e00442898396800b000c0008009017e0012004c00300020024146811d005200240078f57000205ac7a588571ea90026014863f1d1a001c01080151e9e002404587c31eca0e541cf8f59007e010c4d08bd48087000c000810500ed00fe00a8f4f001218fc746800703ca1aac35480290042022c3e18f65072a0e7c7ac800300021d947a6816d1e96045c7a381791ec2014c12d402980060004002c1170009002628485030f863d92002c007002a3d3c31f8e8d00423d1c7aa800509f200247b287c301161d641eb8f5d1ec20044680886502c5002600284f90c7e3a3400380151e9e3d1c01080010c9a0f6401f80090272108c7a88f61095a301433c40059e8e001c00a8f4f0c7e3a34010806700523d9428483d9007e200c3ae854b0e1a00140838cea8053001c00a8f4f0c7e3a3400087c30a060e943ac8f5d00523d449b592d30cae010a014c88b1881009e14a8076801f05dc0074015804e093c7a882571eca001c010863f1d1a00a47b180151e9a1a7c316854d0d823d749db8043878e04f47ac4015800e009c0148f630c7e3a341278f5100e6008400181af002a2cbc7ac83ab027a197c021931b04c607fc4ce40438c7e3a341e38f590756274200ac1af000e18fc7468027049e3d4412b8f65018a01cc0018f5d0a9a005409e8f5900c200e41a68f5b074a2742014c02910c23d6a014c02917aa009c1278f5104ae3d9401483d904aa3d5c00380210c7e3a34033804303523d32021c1af16dd00a631f8e8d1eb20e7c0148027049e3d44003825d008611bc6cb8f4c808718fc7468f59073e010c01382571eca0f641278f51012e09547ab8007004218fc7468d79017500a601382571eca) (q (ReplayFast.packedGroup 6 0x11da329cb7d0dc519265cc8b9303262a6c24a8b9487b304fc084856d16ae2d4c5a58f9116a21dac245877507b20b944c38a3716fa064c2e58b5116962a6c24a8b4c87b304243248b56859307ec18842ab8212275209fc10901b60b2433486ed0cee11f409f41e58556124c24d8c30827f09ec8fd81e507b2194c3ba811f027e1b243f846ed8212036c16486ed0cd111de23b8b948ddb2dfc48a8715122a47ec3b986d3172a041c3ca8aba8cd304245f58ba1125e19a421f8c3a8cd309ec2e886530cd2047c6a78aee8cef2f9423b8be287b309ec8fd87430a02079432987750efe0f6c36e86f90a360f64a2043cb85c6221a173c44b07950b260848b530616036c5ab8b2d05ce171c1648e23243219da173c5cb156e2d2c17383cb122119265a8847716990b6617891ff273e0b6438c458d820e2c1216cc48d0b1a0b622d8c4931bad0e463f58391091a1636099820c87b303643b042e78b1a2d2a06dc2e7167a0b9c06d8b7e85cf0f64173883716ad04263248108871316f4687410982120e2437683ed0e6e27344d8899d0b62272c4b8895711ba274413b81c7032e07fc2388ed905ca1d5c92c855f14891bb61c489cd0e6e177c4d8899d0b62272c4b889c911ba271c24384390dd9195e17386568e6f182c65081088e2712943dc818704191c360ff887687130e24324c10909c3171c3059214871313841c4892c8033130c2e685bb003113861c481090c16138465088f289c3240c3d589290aba13846468e130a660bbc495438987120424389860b194219245f48a770d522bb46258b9f0cfe09dc0cb86cd08e21b14172870d1b4a31642af871d83fe291235ecb51090e2d3a324c60b194211f422e871d0e6e1af4379877523fa1e843248c350cf20b949378be28d7b1b243aa8d5b0c161af41f6885524fe25fc0a881ff07820ed4242473795762e645ca81c7090e173c5958e3d172d1c765118a6f14d6290c2438b111c7a29b2389c1090712311c5748487187e2e6c3898c5308ba30cc42a80f516211c5621f8b948cef2adc51b8b2d0e2a071c69943898212182c650867707121c74389855d14ee1144537471d8e6e157452a8a7714de1c74521473797ce314c6238b9b0e3b065c33443898cee11f43058109194228bc2b683890c2a1a5c368877523f629dc6f58aec871315b41c48c528cef182c0848ca10cee16c4538855b18a119de23e8109145e1ce43058ca10ada1a5c3ba871d0e6e179c33b8be915da1bb46254677a3fa19da39cc56d17ce2d4c62385e70dd51cde2b68bdd16a91c762b68b9f179a2e5238acb55122247f45a6471398a635cc62340f383fe0f0203ec0f300fa00e2386cb9f17d20b9c5aa470984ee0bca382c2ff06130c24341451f8a3e058a25dc48f09751c066f38d4503861bfe07a86c08dfb0d7c37bcd2b0e0d1bb62de856d1a761bac0e388f28dd71a5c1df41fd85ce065c6d881fc8dc72cb45218df715751b0659b8def1b7d1af6573848715c91ac6698897e8d531aa457646ab85c6512a237c5b30b6e11ba354c1c714ed1a8e0c38e9687eb1f841fa43f38fc20fca1ccc7e107310a6e3f0829a89df1f8427742678fc2099a082c7e10209098e3f0826282331f8408c469f8fc2321a087c7e1021d1a763f08b2e801f1f8400740178fc2005a34cc7e11ecd1a3e3f086e28d1b1f8460346898fc2232a343c7e118411a163f088fe8d071f84412403d8fc200f233ec7e11e69197e3f08a908cbb1f8434c46378fc21dba0edc7e103b513f63f086f6878b1f8435843938fc20e4a0efc7e103bd072e3f081ca84071f8410142978fc24932066c7e1019900e63f08038834f1f848fc4109938a182c08488b7133a069c4e689cb0b62122c14b856d091613f44b842978fc216c42b6881b14ea29ac5118c87098a0f7c13b8d3d14e504264ce8109133a069c2b685f10c6e16c414b8c4b14ee197457642978ada1ed41e2848b18623124573864907be173c2628296878b16c42b6868f0f0a1ddc3d086490cbe131433b85cf078a0404045467794d6276457143c58ada0f7c2e78645011609dc29983c48cbf15b43a78c368c930154618463798a6311c3248a7115d23144245855b0c6d197624584fc8caf07fc060464d863607ec12e8d768213309c61585f114d22b844408277038e3234084853305de30a2324c7cf188d18de444856d1c421e3c2b78c4e8be3182c90c859b117a17766df8d770362094610a8c1f04a218ca2d8c55d0ab229d22c6c4311699162e29a89ce8adf14cc17744e19206071c494447d89c211f22b6c609133903ae2f280eb0c620b942af82d70b2a154a28fc51f02c915ae1b3841084d71f840588dbf04d62cdc59381628acf07b478e43cb81ee0f2a2a6c2ff058108be173822f23ed152e171823c8a4b274c507853714290d1e128834685ef0bdc14385910b2e21c2291c4cf035e13c2290ccb903fe2f1228eccf912f114662e387b51d0502ce059868a8a2f02cc028451584323e2227dc4fb06e9144e04980991ef50c962e7832487eb47e420a43f387ea0fcc01c43998b660e62288c05903b114166458cbc8a0347ec9008d1289ff51fc16044fd838e34ea279cee1130513be319883d0c6913864938c4b087224b225cc443131511f6493893b1872113c647447b8b5616d429444799e0a2a9c2ad8cc888df219c298443b98fa) (ReplayFast.packedGroup 6 0xbb43bf86f90da61dd4364897b0ffa379c3ca829d1aa20c6c0b581cc8353000c4c8400d8a76194c006897b13ba09d46a940e7800617ac088853b00a600344bd8a0d12c20bc40ff8ce30ed5003600189890a762642001c0e7055e182c65084eb055e003407385eb0a660d2c0d985e70c1617140808703059a0dac00181a889d7039c006836d0a21133e3048605149d132e76b8a7d09122a4a1fbc36924850d362f384ff1b010cb602c805d02c90ac62658db9069a39f2073c0e702020abc0068689060a179c30585c5056213ac03083690cbe16e41968385860e0332196c3050bce14cc31a832d07ee00cc23d8c24865b040417dc4a501990ac618282b1060e14aa158c30502021a242f386350a660ac40c6852a8227063416040e782020abc006868907a217ac22a800d055e044c08086890a6609b463184f105f60e14073832d059a3a6a1c2c5eb02020abc00686890a66133c23d85b50b6617141c241138a66040434484f1099e11ec2da83050bce0bfc6c082c109fe044c06643858bce182c2a683848a5704040664305860a15d46d2452986da490a288c53309ed14166f184df891a2f5a26eca030916277a26dc5eb00350dae299836b0b8a040492185b30b5a169c26d42bd82260af226bc1db00a1134607e841488f707cc7a18e6086c32cec4f241ef8bd215cc0f7852885eb16d417a4357a6664a3c27b432d91ba14e4474432b86da2532158c4f7248616d42d384cf05620b0217dc1010a6613dc1b4863685eb06cc27842b19e8633bc2c142af8bd6006c00642ab8ed61dfc37c87750dba0bac09c80a7288107962ae85591555070630482aa80e301c405241038a0a326a055cbd911cd01ce0d08334801b003402ac2b10b160ac44e640538d7a2672006c05300aa17ac9c584d101960bf4039866908be198c05581d502060684004800d1cba342c6788dd881570bf41ab407380aa134417e85330bd2014c08082670342002410d92810afe0144920852680a70154268805303060aba029c05509a20bf423d81d5038219a412784e90ed61dd436485eb08be18fc33185e90a66014c2af857f06c2079417d80ab02fe05f40398481065a4822055c0ab0cb22f0c17a848085f70bec32484dd092a33e433f40538cc614cc7d6858300a60caca1885270b3e186a268c1010a660a5c65880cc88f707043348055049e13a4080853314ba157c2b98ebd019a0b941abc1a116f90abe0c487888473392c4bb41c18bd618ac02a85eb020214cc1b78367079a197c11181d50382069c01341c189a60702111c2df044507060f68567023607020edc52f017103e618280cc80ab03e42da85b700aa17ac08082cd08ba2c041b3869281f303e42b884e90abe076c246892706c103e602a85c7075e14cc1ab85b708f61f3415782a30cde19e411c80f90847129c2568189090903e627486b303ca467407c838686af01542f485eb08ba171c2f581010a660b344938e370566219c29342b38b66099c20941db9b1601542e385eb02020b3422e8927056638dc0f288a107da24fc33b81da856717ac166845d124e46ea0f2c4e903ca14ec6418a0080ab19a4159855f0ae213a475e83af05d6015216cc52b09a214a211ec23d0a220902159c3af0bd6040429987b505de13a4159848d112a0d5c02ac4df09ae137402a82d917890ace29985eb059a1ed422d8e331c6e1b8c08082ef09d217a47d682af0566419c43385eb059a13a47d591bb0ed61dfc37c83af235e108c17d926f13d11b8e2f4852b08f6219a35ec53b134d13a627489d48d5312242458bb889d314ec5084089945625fa029c08900a633c427446938b8e104c33b938b06321a6233bcc1d082519a644d86538a7632ca324c9030a76242a1ecc5cb090e0f6226fcb790a762e4a26ec9150a76246a26dc29b0829135e55d853b15890bee491853b12710a4e1498905087e2bc2149c4310896241a0e8c44d0a76250202ac1d100aa122c16c82fb127a245c70784dd027101560e88055126e32442e5829280ab173c26d89190c120f7c21885bb00aa135c3ba429381ee497c5958d4f0eea137c2cb829289af1b2413b867f09ae533a26dc3df01ee173c02a87750e36100c26f8b2a85f701543ba871b0f8a136c26f82fa88ef19fc5a09440872307b42b242d989163872164ce351b790aae3028bd084c3070c355416782ce044462985bd16aa2e7c0848c5d05e2175c1708c4b04c231642ac85b1185a310a130cc5315da15b4615848b04c229dc354855d1a750986137810918ba0bc46bb8dbf03f6070c34941678222312c0848c5d17d22e7c5aa8c53055630ac1308aed0b7a0bc42eb85b102ce310c1c884b31b923b5412e81c31b7e1aa2155c5bd0916059c130c55918b1059e2eb8261187104fe1ed92a6822304fc08482ab02ce04445af89cb086e2e546198e6f098a156417884510b9616ec2b689030ee216c447980bf1249059e17081670ed61dcc8ff8477133a0bc432489cb0f5a0b64178876b0eea1b7457281391bee0f8c0e182c914d911de6168b510b962d3c35e83d9892638320b3c5bb021215b45d08c5516ae313462d85d10ab2131492f877502ce0f745778df71cee29e424380bf18890aae44d83d9055611dc3b5877323fe272c19f89c68c931dac3b991ff188e0cfc6194477827e0f6415585d117362e64324865305ca))))) (q (q (q (ReplayFast.packedGroup 6 0x6f60de829e840f134c103456b87de15aa0a5c60d0c16488402885990172052c393407d8ade01f2217c607085d0d3617f834c8a33170c28c4165873e3972074c16501d2167238cc27504ee26121a8c35116111c5673789428e1b157c7844707800620143ba8603130d1c06774839f22191bf617082cb06651bde0e389628ddb0f7c26646e3803e03fc28f42078502081a369cbfd28fe08aa35ec2ff0bce0412045c979011625ca359c60d03a11ab613d82dc8d4f2f4c4d9469392be122c4ac43a18af60e8221fc09b087d001e04f8006887f087459240078202026c00342ef8ae20bbc1f58582800f001c59243fd887e0ff207cc30701f11a3e0ff8cff1aae158a2bbc60b19d20942228c3010aed0436228810c873316d41cc4677898a131c505445188a210dc48b443f91ea23e421f8a8a8cd342d482281251de901262ad80488ca737b443492588c9318243028bda8403046c10086328c73129456f463590d218c2280c48b17890e3e1c785011d5d16e679c8bde8b57130c28586ad09c502ee41580bb05e224745c14579998232cc66845498b7a36a2292d45119510c862568480816b15e405a8321091e32621c7c38f025604947e543a18e821cc41d085488a032a1c766447d88fa249c292407980f214022cfc301019915ce8bb9175073e3c1a2a4c7310ff51496292844f086a24ea292c945087a323a280d1a51e2e0e7c8d744eb9dce2d1c771437386e603fc40b426d90260db413644df96ce046434c42479b7e1aac123823289b3184c6f184df1c3d11760a280388897117442a43518b9e10dc2a440c98bde1dd43bb874701910d1e2628ccf0b3e04c2056c0ad01990bb62258c670912326a14fc5ab183e0d1c3194265957a122c561422f8c0a16ec6d94021924e00844ca8265053e00342e885ed0efe1be43ba86dd0d9200844bf8de712ca08bc4d54265804225fc14f800d04c90a7e4df80218042235c14f8021001a0bb44b589850c72262a176c00d05da00342f987750d9225ac4c294010a4a19fa176c99112a232344b5429f853e17ac037429f801a00842f987750eaa1d1c4c88559098a1ea414ec59f1461041e22e843a804300842e885eb001a17b43ba86c90dba01bc08381c31bce0bb44b74107804217ac006806f0ba217b43ba86dd0d92041c14f829d05da34a44ac81f9133d0bb64a781f912d90a7646c829d11a50a7e00685d10bda1dd436481071366236c694896e820f0084026878b01fe03f4409868e8043041c010800d0ba217b43b986d3053e15cc581429f8042041c00682650ba217b43ba86dd12c207e44d342658ba217b43ba86c90efe1be43804107804200342e885ed0ee61b4c3ba86dd04ca0a7c17685b9020d0bb62ac82ec853f17442f687750e8e04c40e186c91a8a37ac31a80f504d62562132c00d004217442f687750e8e28c430286c909b21dcc36986dd0c9213ac083c50104ca25b2010c00d0ba217b43ba8747004226ec3ff8130804300342e885ed0ee61b4c3298bfb15ae247c010810704ea0ebc1a8829e8ca700342dc46498ba216e62f687750eaa16e2010c02117f5190e0ff8561148918e607b8d548c6f156c04546358ab247ec3b986050ba209d41fc8dbc8b73156477d84c51ac2167e0e1858b86be13fa176c7550dba003477d84c51ac2070c1af84ff05d900865f8802115ad15ce4858265158913ae00684eb05d914960e180f5009913666d3835f09b21bda266c5c114fd09ae171826a80ab015429243418baa0d021fbc4cd07ed144e04a85128adf0fbc78145678b8229922b1c6050c8503262de80c88217181c085408780d6021a2a6c603170d02de24380b68117122c04540a384ba028a295c6091a7514466bf925c84c7204c131450191e207e448044ff8d563c9452444eb8be61dd436487470c0a131437e8a3088df16a42374063815e018a1fcc5bb098a333c1fc864489d331e42458cbc89a32d6c2458b6a89732e8c2438ba48897319c6364447891628021e8cb1909162be2126c4b904990ebe3058ca08207320c081436b8ba217345b8431f917a186a188cb3516890bb64bf8ad1157e28940fc8ab8855f302c2458bf084db16cc268868e849b244c2258b5883a3171490a41b39826122c5fb41a9863e2822023c0470d4d05ee1ed817a834b069451d8559147906962ad855d16e505ae0ee8e1b182d04462ad8cca821b2ec421f891881cf3bf4540855b18e9012613d870c801b0124080853304c60032024c0490bd60034037c5c5111a006a006c00d00a9014e51a801a80930034136800d00a601242b683d118c601542998da7038613c4260870707be271a029c00d18c6015400185eb0a72111c4b18a131352264c14e824d137901260018988801b14cc006804900a6000c08840538a66039c02981b309f214ec0d483af140213a4226816a80a7000c029853314ba15cc2f5800d00de158c65085af0b4a16b458094310a5901be52e857305be0c4493f806f28c606942d2810c80a714cc02980e780920032029c1d10a7625ec15785d124be1dd436e853b12c2283402980e703fe13a46b683e2855f14ec0d441cd84ba18a2006c00d02021a2426d400d83660032088c5eb022100360e6800d13990a760ff87de801b07340018325001a239a0e6c0030bd614ec08841b3820215ba0b5c76b0ee647fc31c850107b6) (ReplayFast.packedGroup 6 0xde2088c5bf05ed036e2eb82f10b610356a318305037a36041288201058206340d88393057502e62e08d02811f035444f405780fe0cb4047805703b1023e11d81d4810b10f493c406b892a362418b40538f8a1c6c702404f88c2129a01ec2930156323453d4035865a074a011ce5b141d003e0888aa8800b008c01a8031006e182c306921f009e014c30f806b007a014432d852f06161ef42ce80990c820c543108c71035616149488217000a09640e5800f05aa19ac98c939707a64aa2002c2170c4219b42c1820509da1adc323808f000900f630f806b0c2e18342d685a50c16008c01a8037076a490401e86730c8e0e741e4803b022a16042bd80930c8202e43368531273a0214284831102f60cdc910866a80a71834305946303ea2ef434081f10c4213e404280510c82032c12b8097076a4e74336867300da12ac0bd866a809f008c90f8319133a008c90f803700a614cc0b3861f0c1a16b42d2860b03ae481433a852f009e021431092410ce6036c169852d0a0609bc21381ff14e5075e02985330046487c30b860d0c1600d401880370b06307c310898913a227544e481ff05e2255c04282410b3a072c1e4872682cf1a04a3081f080a7008c90f805302ce00ec29f89890046487c4e7899d0c1627444ea856105e2075c220808480a7185c029854106ae00ea053c0a70ca1176e67e94008b1b0bc42c64401891603dc22283bf0d921c6c200456595fe047229ac2df14691006143859708010d262ad81ff0692500228bc55b0cad04fe17585350772323436a88090ca203640b7813e88a7000c62b4389801a079a194c2c50bc60b3215fc49503ed0ace28e81970ffd07b60cb85da80831e2c08685e90081076e5c886b08083171c2f580410c1a0fb410d8d1f0dce00840ed85170d31076e0208d1f0c1a171c10d80210e2a0fb42608267082a0d7c90c81ec808301042d984c12492076c1598267085610541af81ed04d6070c69185f283db10ac0f6855d1bf107b621582bf146225920edc76d1d260d7c1718453177e07b41c4404189aa17ac02081db0a2e159404f876d06be341c35583288acb1b9c2e386990219145e1b38b0083b71b9c90f803b0af616040ed83c71601076e028851703b602c40ea86d880830fbc2db85af0b8e13544338d43002201040d3876d06be1034683826b0653114c06481ed865232343e440418b8e043402081ed0af615923c5c0030219149678a8f1908da3b42081c52502063252343c687073a0eac76f4789886e368234acb5d09162db220cc5590b7a10646d6869506be070c36284fe8f0f071c13b866484db09b43c547839d5a06d2292c1030a491dc60c081830f711dbe67a899881df49640778dec8d0f435c1d28edc825315fc34341239e5a04a409681231d811d4e2de87528ed33e9c748839f1f491c06380910a80c703fc031476594be23ec54e45498b5215223b1c0030da918de08088070ff218dc3f246a78b0235da0f5c2e303d506ee1718ca1185a1a9a0bcc1bb02f11d862d98839034d1d763068d6e8977181c25d44a18b862232158c4a10aa501862f48e430a7a3744158806117191d6e1f6860d0b8e38ec73d42898512488c92140578d96015a3acc5c112f50dc60f98ead01490da61b483710cbd1d4e2df85c115ed1d463ce867a8e97481c2a2474198fe122c66143818702281a39fc73913b612244fa4739890e1e0a39bc2e317011c561f682b908651c162e985d513d91a9e253866a85cf26cc24589b883c7183c30981e312f2276c4f48a0305ce26920f1c613091627944eb897303c61a9c56487448dc7135428e848b0dc61a4a173c27705cd1b8e0e389728d4725fc0e3896480e3178c2e1807104550c9619288d28cfb12a46c0459f894a360217eccc509163202039c2e105fa01ca2a4c5b30b6e2122219c56b0cfa0dbc07f8416880b2c6c2458afa87fb2fd42458c108677157419d42e787be0b9a1dbc60308650dd61c982408677071c2a443358cde50c41e7432187da0c82173c5d905cd018e1b780628653210c2438840864b071c46a42e78b7a28e2082c93302090a7e58e848b15f906665f9848b181d062e0e180f504d5007600e803106ea1db2086c027004104165f6848717dd035e5858af315e9009e0068026817f3534943402789aa035c01380b105c209bc15d80bf1aee06c437181d8804f035c17085eb004e49fc90b86e71602487c18c8327069d009e39885eb05c2035c01380f5021a0c9408285ed0eea1d1c0cc8a31242e057e1af8b00804f057c3518545004d043627080d6820b17ac086871507fa1c2448440d781ae0b842f5818b0342357c16582f90b3e04120ccc97f028e1014527418b81ae1c1439840d785c2062c05882e7053e0ca4a018d771b7e48641db81b101ae066214fc18b0bd60a7a173c18b01622f841378b7d076e35da0c5c18b05ce1cdc17085eb06760c9c19a47378bd631ac53d824d052609ec179433b83420c4c2f582970df90cd622f8e37111d0b9e4bf8b7b191a23f454182e7149d0be62d2889c831717ac90b82e105960cd419d8b310d46063c0c3818b1a1a4c1c1bf83190c3636ac71c8d8d1ad233dc71680d505f11cc617085eb156105960b28e6c8b3319fc5274585806e22d211dc23b099115be00c8aaa853f0b2c03440c98b7603242c385851a1d078e4ef81e312b1)) (q (ReplayFast.packedGroup 6 0x160c29980eb09c5010e0558043001601cc13d803d002a029c15781ff038e37ac17986cd0a6604dc3628025039a2912055c143008601cc005801503f21b7c92780eb0cfd010e01e82e7002a01cc06080ab0e7e050c0d480431f0a379426e40c180160a3401e80210a820e02055c03d05ce002c039827b007a005410b814305de13740ff84c71836073428b400b80160b52053c03d0331002e005873f014e380405580030701029e053853301570054230803d03520e0403982e705d620141dc80c10ec61dd43bf84b307b605bc36e86f90fee1fcca208a051d5207fc113930118ca038c09d40a78a6614fc2a080eb02c6005410b803d03c5002e005853300063bdc1c0400b814e002c70183808017002c055861301d6058c51f874d0da219fc03940ab92f2122c4b9400b81560bdc00a82170dc625fc09887450e9a1abc00540ab802a058c06b80ab04ee0bcc08240d780e6184c00a81c70cfe1b3435a84e3098209dc17981770e81029e00a821701ae029c26e819b00c201cc0758b38814f17342f787750dba1b2400a873f01ae00f430782e70c6e01cc33f80a705ca372c6d284a50cb9046e15883e281af25fc06b87750efe1d5400540d7852617ca005c6e50df2005406b826503fe1184045861302360b9418d831d05ae0b6c0b4859504fe154c2aa83d504be002a08dc01504ca07fc30986791b4a1c341e8408b83ea00f608d85eb0e7e0b8400a82170116000c0d588c903aa03ac01e845f1bb103ae00a82170dc6147424589dc8117046c013808b0e7e00542f5860d05c234d41a984d109d200340ac8029273e1dcc2bc8d7a8117022c39f80150236184c3818451001a06c4189802706a613440ac85d103fe2d2422886dd0eaa0bec07541b185c2167c6af80cc81170b8404587030362168443a41b18236003439f80150c2606c4013835309a20dac0ac827b0bde07fc3ba86dd0eaa0b740998485076a15542638cb7091631ca0d8c11b001a12fc03984dd0abe077a045c73f0236003430681d1002a183c309807309ba17340d881df011615846468a1083bf005430985cd0bde1dd43aa83ff0363005430981591c2a25fa0d5c6b30e7d046e08d81ab0809046e39f860d03a2046c1bc81ab8e7e05e630687da82c7111c4ee41599972122c63a411b85c21cfc306925d002a0cb40e3811b0a661c243a0411b85c21cfc306925d1192005410b832d0e8207fc08d8583110a056208dc015042e0cb43a081ff023605660ea8dc68287281424589e0820b32fc2458c7a81572ea42458bc680e705644d24069804a34fc35c403f8006323200ac73f002a1a4c082803f097e094c039822c807f00540828693016206ac17087bb007e168c2cd806900e635dc6df92ed03d6518c03f81a11b2501ce05882e10662221c2648143048501a605882e100e61a149768332807f377c0824015807e041434981ab00d2005401382ec807f1a4c082803f247234542d0859b0c721a142ee403f820a1a4c0d58069007e13a401382fc807f1a4c03481050156009c34a85d70e820cb417881790a66058c09987290dca1e7401f862682f3184c349817900d204140138695171607ec0d84179898a1b7c370870f0d8a0a74098416380d21a543dd869301620414170888702c603d419781df04d235dc6df81fb03860cb42028179171502ae0828693035601a41bc84d1001a172c05585ed0eea1b7418f83538a022e9a197c105242e120218fc60d05c20bc4327848d17161ca40fd81331aee221c24085a1065d0bde58b848b15ed094e1708d5f0d7901a603481050b860b841294069820a35bc05882f700a201a416180051afd0bde13792ee8367058c0fd8d2c820b04140d983530d2506ce0d981050d260bdc1ab82e3063e0f4c0e18dbf117a232439f431f8e720b8c306831f0c262e4414941b3820a281c082869305ee0d5c30983bb0be206cc2e588050eea1d1c3aa8347181d0c7e0e1831f1b7d0eee4d281050d2617c41dd43d38c26076a1ddc357072624d40bd8b1c87270b8c40283b905d61dd43bf81930dba1be444383bb06350bde0e58357055e0de417b8bc507262c5a1ddc25d026610746bb4393839602ac0bdc2770be63554604817b0efd0bde24585f105ed0de663b848b19750d5e006835387fa0b8c202832d022a17c417e4337a8021b1c9cf827705c61aac6df81fb04ba0b7448781330326221a196cbab09162f2a188c3f3181a00e2060c0031011010e13b82eb0c1e184c30885d30ac2131c66c80c10f2e1b74a67827307ba010a17bc1cb05c60abc2748ba7022a2bda16ac98b0916263a15dc771034508ee0c684ac845b36fc1168d76820b170c11d8253116e183408286a90971041645b860d01ae22dc305860d10b2041412cc2eb02cd094e46484ca84770b8c34942058c26141431241f5959e122c56a41d7890a074e6d783f283971714037c2e3016201bc4439219103216b401586cb0196490c10a86a680df02c4171806f24ba15045c0940307ee350c02841ab8356150403741bf81620aea0d5c1ab036309bc6bb41ab837e094c52e40818b820d4c0408615032609743688b370fea36fa0bdc1c30df21bfa0b3c16701ea500436386c9273e1bcc32683e282cf02c41718b3702c6064c1dd411585d602c408a86f30d921b74a008d09155904567da9441032609744438dbf0266) (q (ReplayFast.packedGroup 6 0x65c42e40c9886e35ec3b9872501be0d040bb8f3706f6199a01fc15f02da00fc2ae8217021a000c646897901920d7c1348487162a24fc21584f303b503260868003191a21442e3855d1cd603245918487162a18341f682b9086610ac2f987750e8e28c44bf416d849a009c00185cb0c0615740b68253049a009c229815f12f2012c3ba8755090e2b044bf84870c8601045874253849a086c0af424d82be0934086845300961dd43b9875523fe094c4bc848715a60fb44bf820500822b62129c707021909363c585cb0bde1dcc8ff87750eaa1574301816d18ae057c4bc8487008204f45608ac707da13644bf413d827a12c46fa415f807e002c2ae815f126a276401f815f001615744bc8b0903d21d3a0afc00b0aba17ac0af87491d71057e301800b0aba114c439824d1d7100fe01f878b191900fe3c5803f04de17cc3ba877f0e8e1d5437c82530016121c0af810d12fe066c518835f04da0ed41e085510432157c530426d8eda171c43a80d706ba157c38e8ac082bf00fc243800b04da17ac56983ed12fe057c51842538aba094c137ce99007d09b60138003191a25fc30289270be61dd44c384e1001500fe086803f12f109a60f38269162a181c1a84269927e10ac129c7810f1d08261048978848b51dc12241d99c62076200fc01f0066108203fce8904ee26b2037cc9d069601bc03f40b3805202cc1298265887a0422129c2530fb5077e947938b082d02ce33892770fb618fc2d2800504a617e44e3836503be0e6c32385810af60f1c1e680b309ad094e31f8662848713f4277422d8b7a1d62104d4011349044607b8110837719fc4d2419b92fe0034098417389860cea083c5f9065217fa06dc0030bdd030605c8567001502061618318805300a4477810701b6177c040861311aa030447388e5090e238c25083ed11b2234c082827711d6131472086df0eae07aa014c0810182187401488eb0c7e06ea014c8eb11aa020446f80c111ce036c2e188d904ee1224471860d2432041414286c7273e1b3435a88d302623e14014853311b61f4c46b40db82e623bc0cd80c111aa239c040861311da05cc47780db11d2006446c417391da020430988d50182239c084853b172204141d781078016020206dc8ed0182239c06d804111bd036e47688d50182239c08688d90006114c4708caf11a610c40b9408191aa030447380db11b60204476810d00063234469810702f62362083c47d0103041c06088e701021564475408191de036c46d80c111b2180c46a82eb0a560204082410791aa030447384a111b2234c082855d0a55036e46a80c111ce23ac2ac80db020a14ac46c40db91ca030447388eb098a181420c80c111ce23ac2ac85bd0a66003447687d309421d7446b88ef11c6036c46c40c191c2239406088ef020e125410485e111d208b44754209820e089c45d40c1820e089c060410788fa082408381c311da082446a82530eea1b241214253a4be17cc2e8800311ad090e14580f506da18aa104c24311de066e476819b11be2394084876b0efa0824470424391aa23b40e588d30e060b340cd800b11c211642e782c90ab623aa116c541044e1f8c2fc88ef0b4e387c921879706be1c6c19588e511be002c1ef862e8377239447088ef092a23542e3848711c623646ef81bb11b6234c0828f84845315746a38dea844f06a422b41b38d0e06ca0fac5a103e905de2e7878881db03b40bb422589a60e420acc5cd02b100d630b86cb006a510c0e581d883fb18141fc40498c0a012204fc09f087d07d62d7846e821325c44e3899d11ba04244e2800b0a8d04264e389cb11ba25c44ce827701a604244d882e10c7e07d44ea858d13120b0c18c925c83eb04240fa89b0821325c446e89cb133a271c069856d032e07f42b2898913aa178c08483af12ae07e44e483730eb609b20fcc4390b82121c24783bf1d6a106c36482250cfd05ce07a80aa81a705cc4b889d3001a07e4113819d06da273c2e685ef0eea1dcc3648d2b01a62672113c9cb044e10dc4e34227801a089c4d841f993a600344d889cb0ada271400584430f1e07e4113c9cd191a255c0bd899c83f3072c4ab855b13a105ce4e9800d02e627540fac703021105ce30e8173003627320b9c9d312e220143ba87550e8e172c646895713a204de2ac834681a719fc26681c30f19012e0018804804b071c262855b04ee07fc33f88990cca1b34363804b026e1b149cf8229004a154c2aa83e301a60f540b9936483d71c746ab863a83c737c42c88df283bf18fc32a41cd8e46100a0d9d0e121b20e7c77341b19ce63aca0d5c0c30cfa0c4a0d4c54104c5066632e84a50d1905de152948082d3156c1c441638dae0faa0acc5d30bb232620a1c541003504e650a89f10706274a082c32511cd03ae21685bf076d038e341925881af0c141c28da4818315043f140ab82721dac0e187750dba029e17180b103661aaa047c2eb0ec5022e13782df05fe36042f3830516fa060c06a837480e702540b4808e808711846a1403d816a043408140158bbe37b419e86328017002c039808b002a050c0fc804303fe306c01e86e50f3a029c12e827b0a82160c2af8d130a2e131c14f857107a1022e021808a807b002c146803d00420e02053c073001600540a181ff183609740fc86e10d8a1b7c38780430c260bdc2628a450abe) (ReplayFast.packedGroup 6 0x2a32074c03f0ab62832069c4cf007e0702048c7810d2e00b404440498bce0124042c0090041012602485df1301012602485df13c5012604885df0bca285404280dd0bce17242d481cb0c92265c13a8a0713e2259c50c80d3135a0f7c2638049085e11ac1da8f3b13f9024604885df141d024604882750bbe179450a84c30b36182c4f889e3135a06ec36382852432396a048c5df0bce265a042c5df0f69019603280910a2a3e6a004c009010a0c0c0d08730810b02140048313027e0332070c2e101d22f8206ac189079500262708d81097e0bfc2f38003051a0b8430583151abe087c00480d5021e186c2be818d031238247278d7d1b3a0384169946e843f068432e42178a3a05c210ac6830c65021604282e11aba085425285eb0d06033418286fc810b0b846ae8085042b3604170831305f21a32101c6bb0849076e22b80b2820f150411380b3020d06ee2ec86ec835706ac17185c51192129a0d5c2e31469060e2c18633040618c20b8c1bb12f1044e2f38112823f15ec06b409f8ec2085203cc4a51b950186303849080bb1704375402f839600ba02cce890b2e05c2017c217005a06a41448ef70f6a115416591bd235e003409c402d805a06a4701402d843e0c140d487b500c2016403c805d005e00b468b81f3069a0fac04f40798b6a08a40308397023e060c27681090bce0e8403c82a10c65060e0d487b50b6e16d411a809d0142345c242809f03560faa02ec305019901662f3806103520c1430585c501860c1c6e584a5030606240c6837105820ecc12681db00ba01640ae424d8b6a08d61b484f484534ccc94784f4823f179c11482f5023e044e18381131b95047e18280cd045200b468b811f09e108ce13885828453148c10b847a843f06a422a411f8b6a0d3408f42178f361a220d4c1a906da085c58085b307da14a42bd86350c65085e2d485df042b0db4580405d80ba076e3058e7a827f032c18085751ab1020600180808003000409f40878002021a0e8c0010c7906c600084a2831f0004a35417980024eca0b6c3e10051047e1f58006819f033c1f140bf94b623dc54940a38942028c05f8239023d02fe33c853f194602fc1538ee4823f27e4250895d0aba042408f8977147e1d34368867f1345020e0418d8a8147128408485df09aa02cc0ea82390146047c0b680c30ee20c0c346818d02520ce42fb82c30c7e126462f416d8212028c08f84a1047219f44ae897713f208a44c640a38c3a19e40518ca2823f14dc4fc40db830e06243dc40bf8bbe15c429f82d8814f08cc756821481470b0c18489fe813302cc64f40978ab609dc3474095814e49cc3604093993a171c14d409180ca028c10f9100810b129414b402580020092025c0f5014d00060258001001a021406d8506810b02443ba808481231b74049404b8132025404b8091119e02fc00083150042012c3ba86dd0f8e21aa04cc001001a026406dc7570eee020204cc001017e0c540108091023e200c04a80970132161c2ca80db0eea1b2436e816d1ba2070c16e8285106505b605f8097118e31944314099800202fc18a80210122047c4018099012e155c2af816d118e05e43ba804a82f302fc04a80970dba1f1c431416d800202fc18a80210a7a390ca188234823f026404b84c710fe1554463855b039620ba048c001017e0c540108091010a1dd436e8755023e200c049816d02ef157c06b416d8132025c0b6411f810a1dd436e80910d12047a05fc0bf000202543f787f7092e1fa205fc60d0fba00040e880bf004e1ff205fc0bf0002012c4088001000602fc3ee824f124e361440140bf8fba02fc3ba87550dba047c2838092823f21143258862817f1f543ba86dd017e17143aa8099012e047c25f824f0abe024c401816d898e155a08fc7750dba192c4bc872d012a026442784751bbe20fa05fc6dd012a025c3ea864b0d5a20c2049c97f0c9621aa042c001001a020649385f2808b49cca204001901602043ee87f7000201143cb87d5023a1fa2022c095012e1b743e387d480032044000808502da01141e4830c808b177c10040018bbe0214100816d02ee01d42e18093012e1ee40c38f93008a3db405f88c902a205340008f81023e00a20b6c0850bbe025404c809702da080484b416d810a05b40bbc60b0b862aba0b6c5df0132024c04b82011f29021605880850126026469b88b6810b02c40428093012e349c45b408582ee1cdc6448ded02f21cac04281771bda1cdc058809501263df47bf816d1ef105e639b829082db188c0b688c1091e22e20bbc73701620254049809702ee06240c785131eee322492c84a682ef1cdc254416d90f22294175885a82bf058410681830641033e3728750810b0a4405f408182be1fdc04087bf0fee057c04088b3012a026442580851126138446884750e661b94325886c810b03dc22280ce810302540b6808501021ebc23987330dca05da040c0850132025404091f508ea02cc22b84e11149020639986e50c96216c05980990362115c42992810c7e0202042c0950132235441d883507ca123c23981b10e5e20c438882c3010a328c40141778c961e9a0b6c8970f6620fc04a809702da224442f864b11321b7c37081c3249e1b14a0080f5009a22bc28388a682db122c2a3885e82bf05e4306884b119a21b432586e10d8a141c0e888c481bf)))) (q (q (ReplayFast.packedGroup 6 0x410981bf0b76002c34b4019842616ec0ee8a671482288453189b30d2e172c0874001807e0304020810d01021dcc8ff8777000606fc26a8001143e2884519808901c204f44bc400189aa16ec00080d3001a01844d280190151000626a855903ca05ac55988230002293a069c3ed04261d543a385bb03ce1a5c1af893f102e10ac07a8d5514a6293c1028a4c8183043400181bf0e8e02140608d1f013600c4743803f06be28c441340c1821a0c1404280810eee16ec01f80c1134a293c2ac8061044e0032060c4d5021a034c0df86c90182156409f8088818300fc0428041060a02043b980030e8e13542dd869703ce0d7c0f480c1044f0fb431c80cc83d315bc4bf41e7946239d20dfc77501020432070c5bb0d2e079c0f44035806a06fa028c4630d96058201ad3330632072c0708051079200d417080510c1a09146a682990a3d00d61708331046e00d40b040e18c1a0c9c05880e084470b840c24045808a09ca110c4870c0a1dd43b9872d0d2e47fc8fa8543062d087e8d391a308da4272053c00d0c1a06d2025c67f2802070c025403d807a029a037c03d00dd015e01e8056843300f43c14215807a1522052c03d014907f601e857683c300f46cf41db807a23220e7c03d048d070601e84de82eb00f40ba41bb807a21f20dcc03d10cd01ee01e807a836b00f490c41b1807a0ada0d6c03d0571069601e81b8834300f40da418f807a186a0c5cb2904ee2f7a0c2c03d10e905be4f8810d13d504ee1518468826f018410b411b804a0d22060c00d090e25e454e8a8b134a13142e780c0822f1d9c08b83f10829031e0bf815c817f00842f580bf010a006a05fc021017b17ac047c1a9003501dea20821918c900860108027001202d40478d8700ee2dd472b81a51d7101de0138077011e02d40068d87001202f43ba87770b7602fc03083d9001d02fe3648de70dba32f454e89a517161ca43a1822108ca02e205ec76b17f102d630680a3807a4852047c03d0bd60b2c31f8319243101de013897a802700a43b781e0801b004c4db807703b6003203bc00d020e1f6c2d780770dce02c4111407783aa0b84006863f24ba13840c589ff094e08e428e8c830cd501b60b082310481004e4bb80770052004c4fa819700da071c39a89a280ef01dc036861d001a129c4fa8f29116e18fc335408d889e042203bc06d062a2a4c05f8a890aca291a036c00d13fe028c009c00d020e27da006c9fd00da004c4ff8085035200345b280810eea1d5436e83af152a2c3403b8bbb194e07fc2ad84c70235003600989fd13fe02141d781a9016a01dc009810913fa14e44ff8085075e06a4646800c80ef004c4ff89fd010a0ebc08480770a76010454b8c8d161d01de036801313fe27f404283af0352031c5868c0316ca2a5465280810cf21dd43bf82e50d921b7437c831b017a2eea036c9fd018e0a3401040138c3a004c00d89f6802727f408689fd00da00fc009806d0c3a27f40b480770286098c005407780da004c03b81ff13fa000c0638c0319ce2c3203bc61d00362eea036c06d00ee02340e58bba811b01b44fe80810eea1b24074807700da072c586407780da004c4fe80810eea1d543a380030b9604da036ca47018e296c4fe80810ee647fc6fa808d1525004e4fe80810efe1be43b991ff0ef61b0c3ba86dd00060a342e580c700ee068452d881f148e0ee4a20808f1bea05bc06c83db00da063c0c292f3002606b409d851a834327f4040861d003600fc3ba86c9018e300c5dd8b0d02f319fc13b80d080ef00f403b8d2f243101de0d0807680db0bac63282db0b2a09fc13e813b0d224c043528179036215a4036850e834327f40408775031b1b24074407793fa000c063839315a5003654c89fd018e008404087750e8e003454a8a3106be13143648773010a34ac52380770999031e06389fd031a009c04087750eaa1d1c001800913fe172c09b89fa818f27f40c68027001227fc04087750e8e000c26a82390262031c0cd418d93ee27f4004801a80d313140e380250e1201a436d8348812b025419b41658aba35c2081c363021103463bf86f90eea1b747da9441170a3192026c00d0876325c02640c79532114c65340b5944e00fc58640a9996e00fc54f403d8c7e33ec01e80d11a1500f6054803d01a250c472e403d815204241d580d11d0615ec01e80d10b8e171400e859b0b4219bc05a8422815302a408480d102c902a62e185c7031a171c2e2801d02120e94054803d0b423a0c1e384230af6166c05ac215023e1d7a01ec5c50b36170c2e385a1038204240e780d1034205941af83c7079a11fc3da8e6d1cf234e41eb83a5068614642bd8631007a040c05a803f0102031c3ba86610e8e1bec51883bc82cb05941d483a31ca9068606881cf021207042e2859b0b8e1684a1881a10af648cc318835508fe33ec72e810306c60d820d0c1bb0341073e2e185c701a21ed474041c18b86171c67d84591a1506ee1d683a91cc5068672e83ab1d05063622d8e6c807b17142e1803c812b03d404a418ba50218fc300410f84ee07f204fc813039e027a074d401031619fa073c1c304d502462498ada8003172c0004085810a17c42dd800b01021dd404886c9005a034c34b80e701d2043c2ac8189949e04fe351867e821f20845258aa5021e15c406b410f81021dcc55184c70376) (q (ReplayFast.packedGroup 6 0x13612e8003001a00542f3805b00da01343e985f90856039403a805d13ba00a407b8083083e2692041ceb1080209dc5c4405d8016181c0418965005228144df855d00b9020e2ac800b0c0e00a4041827700922564758895e8107269402e899a80eb00543e987530016000c006860701123be4172921d12dd0136036805b001600540268065846e0192036c0150bce01b40b883c501f2090c06a8dca80db005403683c501b6022c15d83ca80db005404582bb1a41016e1d7801500b60134001800d046e05ec243806580da02f202dc015060a1f4c138404780f200040a380e10092086a001c015000600b40d58dcb1ac603e2001c04700060b8c6a5404780060754003857f02c5000e00a8305000500560238023002a15ec32940478046177c2fd82230589005601181070106008c2ef80150af6027c32e4015804604a406281850be2007c00a81071bda03bc0ea80af008e0d6c0e980f1079e211c02d4047872e211c0238b6300ea05441e7928f058a05b2023c10902ba12141e3938b03aa0b143b480650e02011c2b940af82a60f2405781d6818b177c0cc80e2813f1c4c6ff409b8342076200ac0230bbe07f41f6820104a2082c3ae80150af637fa024c1c70cfe1b3436386c5273e09dc0f540238c1606d405e801f047201e426380490352015400080230462352404d40498b82007c11c84c7001601240648097017d026e33f80c8812725e43bc89a4803f182c0da801e8107347c00e401f8cf2007c12581150309007e2b885830a7e020c00f81710199007e2b885830a7e020c33c8d1d01360c0418282c7003e4ccc032823f017d007e2b885830a7e0c1433c8301058e095406280831a3a14f404d85e50c16035c04f823f03ea161400f809301bd035e0ea8065017d026e2f285710c16026c34481830d3e000429980d7031e01e405e871905e60b8c05f4115864609c206fd45b02d9027e04f92e30369027e0c0809f0be21cac6bb409f804e0b7c22f87b50c7e198c0c7406d8a560322030c0b1013e0b8c6a5802700f200042ac8a2f00c2037c0368227027a26940f481150335037e08480b105c601e4036813d134a07a421a811d0e761e5c18b822f0bd2037c006860d07da35040af81ad039e1b9c58081450d3a0c4206fc0df0051047608480b105c6156430287470d2e121c006860d07da35040af86e71602197c0a2835f038228c429b8238822b175433d85b10f321e7400686f907da0c6c40e8ed880db02c4171809501a225e40f382eb057e159408e825d03261e5c36e806c812b0b8c2ac811504ee025409781c30a561994074c48706be1a6c0064061804e13142ac813f037e07740f289b50baa12540fd8221031a1e5c70f823901d202c417186c7249e133403083dd001a1b9c3068d4102be06b422e41fb84ee12542ea867b019e15343cc81fb07ba098472040018002283a0c5c001031501fe000807e8273000409c40238002008a11cc001142908de0008b1e846b00043cf4231800211e2117c0010b7108a60008ccc844f0004241422180023a5210dc0011099085600088288427000445f420d8002228a102c00110f507a60008bb483cf000458341e580022e3a0eec001182106fe0008adc83370004565418980022bea0bdc001140d05e60008a1c82e30004406416f80022a120b5c001154105a60008ab4828f0004416413f8002308a09ec00117bd04de0008c98825f0004662410f80023202086c00114a1039e0008baa81c3000443740d180022ca2064c001135903060008a8e817f00044b340bd80022602055c001138102a600089e2810b086c00640818a6e042203cc00114310136000802d08f100861f6800c80132f442ad8a4a800703e403c80cc8003013400080bf0152269c00180850016277450884430b121dac07a877d0dde02ac0488961001a0aac30680a31375000e0548001017a284400489bb017e269c02685eb0b760424010844d000602046aa817b0eee03d44b08a0d0ab60184225800c817b013408480c1000602fc00080a9134e02f43ba86c9280203d42f585bb13d6112c00682210191030600080a9134e02f43b991ff009a264419f89ea817b01342f58081025e05ba054c0bd015102fe2f580bf011e00044bd40bf800225ec054c08509b5013605f80810eea1b240008979140203044dc80a912be26940b8827703860134042800b141205a406840c1800228040e58a05001228240008a01017e25e404087750d92257c4d2867f02d2070c026800a815300040e58a008097205c0064027806a3282000c027021a02043ba87550e8e000c000804b0c262e440e180c1098a02a2025c027021a02043ba86dd0d92000407080e700962eca073c10d010208bc3ba40e18212009c06086050ab23a12060c027021a02043ba86c9018204340408775004e1b24070867f1355038607a80e70001034e3b683f4818350044d540a98b1628c2013c10d000602043ba874712fe28c41af819b03861d542ac8001098a13fa000c0a90002009c0408775000603040a3897e818302a4000802701021dd4364818912fd02d605a800c815302a40068001004e02043ba85590d921ddc26a85bb026d02a605a8000808316bc10a403f88fe003200cc20d0019000626a81bf0d92043400180810ee60304000803f003201042ac8089156605e452740418182) (ReplayFast.packedGroup 6 0x26fa062c0051829030600289b8817f00144de40bd8bfa000205cc00512a902d6002899a8167126c24989e8815b001416240ab800a26d2054c157031d028e02880a182a2063a04ec00512dd0266001802e812b05340c74007800210ac02385330bee001c27580ad219500be000810713062844014802f012a27cc4f2800b03c500be504802f012b156450d402f800a270c0cb89f30b8200bc0288021012a279408181b512d226bc3c38a1a812b0004504880f116e26bc4b484f304ee157414284711db21b3417486f50eae1ad474f8a1b0262097c262811b01e602045164091a51e4e2c025408b8002011488885f72251021e04c800080d3000408389dc802b00544f5808113d9017e886910b015a3ba2002c0010166028c0348004806b017c27d400580a218fc01d80050caa022c32383cd078e052c0154005800216b43e985a50bf650c49218377000a00d431f81d50ce60ed434592050db10216651800080ff19a4062808901163bba03cc08b0ca9015602a821e80d317dc31f831880cb46fc25a91c08093012479589468093126c02440618a7e000202ac525015a031a024c493126d011688e9123013e18fc77940238ce2000200fc1070001006e04e80a08003007c02480bd00aa006c00f800300f2018400080c90ab216f41758023095e03043eb816a80470bac13b84c50b7a007c0108b0106be1e1c10a80c102d6008c33285d5008a1594067854d038a072406c83e907ce074435f862c80ab006c0018229003e000409e818b025e01e404a805502d1006e00d80aa808b07dc022848d093604cc00c405582ca03a43c340279e2e469405691ae8037006c00f802700aa0674000855d00f2019403f8979042601a44d2407f803e121c0424055803e009c05f401b8036015203bc021007d015600f8027046201e411b823900060564000805502f204e42b085aa804705ac24a80c0803f02a401180e3003d008e00182290016037406b80d112f21a843778749012202d4011401f81ba035c0058003045201dc35086e912f2062401182e100521c5c00f4077800608a400580d700fd01b630185bf07be1754322403d84f2021a011c0bd0156008c036803d01ba035c00586090f0a4e7c05c86f304ee000c29580e7021e01dc0b740e78016035c29580dd0c121a843748785273e02e437982770006039c3e2842d14f601dc09740e7826e01dc06040238006035c07389a5004604f2036c0d7007a002c0368111005101b6055806d01cd038e07b8028807b00f4054406d80060964087403d817a00f40e5806c807b035c0bd80030452122c1af803d1c2e14ac0c58023804607a201ec1c3046e00f427b40d7803600042ac8078818f46c484f846d23590286050805c818b42bc7768125208101b60818000803b130c00e8172802f14cc03680c50bc204041b780e3018e328c2fc840f2862089409d801701ae050430c40c7a86201b41b780c5020203bc13383cd01ae04640a080c7073103be03680e30a6603142f0928f0a4e14b412b81f101d700dc0d281b7035e35fc2bf8c7081c701b42998e7e81c30f1c21140d79cca0332036c36d06be0004001806d00c208da036c0bd00f2199413b80c880d701b403540c5818a0db402a40c5818a035c04089ed0006285c5018029041e26a206bc107000628044f58a110052083c4d340c581c214cc1af8003020e035c2f187d30bf2020421589eb142226ec0148705140225ec0398495097a1cec39e86c90e161c4406284291bfa0482070c0e101af041c06b40e18a661f4c4f68003137a285c5018029032e15944d440df832e15945e740db8042104a06bc9930102264206ac149003103161d88108815f0df408440ad873e042204fc3a30211025e1d28108811f0ea4084408b873a0422044c3ab0211020e224810880eb0e6c084407387060422036c4350211019e2309286801b1204006405d890a003202dc3c300190146306800c805b04ac016404d85c60142024c107011d00f60018142805f121c25d402d80ce01ca011c48b01d5006e001801a803f076c006401d8c26248200ac9ed12b627ac0b98974800700540018023020e15ec08f8ded01861f4400e4007a19a17dc86e4003802a179c001800d005e041c3e98007003e00b43518a05137e00a44bf85c10bf210ac303848703da0efc2ae86c90b3100b64bf860717a22a944a58cb9182e07e4649401f8006005418285e70c1600b41d7803c800f001c00a85e7005e1f4c0838003001a007c305822d12f619dc4738a011376269c200848713ba025c6508960808f06cc0844007802a0c14003802d28c606f49748113015900b600a802f0bce00b408380030c160b8c1d7854b043208f2003c4c50ab216f400a85e7005e1f4c083802d000600340ea8007008e016c02481ff12f2121c026405b8c0e016c243895e80b716f430a86d1042e00a40f68954808f16f42ac8003001a26942438015005e00a43e986070212042c07d89b4805f000c0068607003e08e401780010be2011c02d89a5021a121c040817280b700542f38079005e00042f88047009202fa023c003001a25e424385f1046a00542f3802f008e01e40008559145e007c11c84c7009b05dc2b1402d8006003400a801f04ba0134083802d035614d411c80791b96131c17280f9040a038410d820d06360f942ec84cd0de1))) (q (ReplayFast.packedGroup 6 0x10ac504800d06ee0d0400340138c7e00cc0da40118082004400a8411082600dc1e58041002a1044a1880130019005600280dd0b5e16dc0dc8041001a3284009c04f003e07540068001008a001c28e826500de448a008c0410a660034002863f0002037432c80110b5e16dc07885450372032c0c389a51412001c01f83b305d601bc00f802319423384080808a802301042088413029205440a7802b031d00360288021001a010406d805d004201046b5400d8002282400680c1003204cc4d282eb012603d4038400d800a0374008800d0042014431f80e10476011c00f818f013600a403f82e302290046010866f007201da006c25b0085001e4f480018036018c020800d000a18fc00883c70cde001c00b83c902ba102c33783c7009e037413183c9079605840ea80130c2e00040f0837e8003000400a40178c7e19bc1e380070082005c20a80fd02a2019c0c3801f01e6063c2c2802d0026180200bc6590c7e19bc1e380070082012c90d81d50026005603f80288023018c31f8041001a004432c80150062005c1c78028806310542d7818f02a60f3a00ac40f00b50046031863f0036013c393818f00760014006801b00c618fc0278727031e0b8c024801f008203942c1855f002200c4243860702ba0f340698225005e01ac00a4049801a006c031863f009e1c9c0c782e30062010402a815d079a001c08b84150b66490c0ea801300fe01248948ef30112446202ac01b00c618fc0278727031e00ee207815b079d00c600280630c7e006c0278041001a03741cb9431246600c41ac82ad00b61c9c0dc805503de00ec0c880cc80b7053c1e7404b8082098a01cc66f0845006e00280910042006c0288063008203740329269056a0384211823b0096016c07e80ff1942197c01c811301d60b02032c06500e301dc1e3804a80cb028c00c4063801a077c031866300ca008406d841101c2028400c4065809e00a40178487092612dc79e90e90e7604ac0cb86c9016a500404e4063811a00a202ec0a100b9003600280dd00c603a412d800d004e0e5c087863f0b02032400f856b018605fc34584331942063c0d88281008a07540ab82c1011a048c679821d0211018e01780410856009c12d863f0222064c3828063092a19ac02180b70abe32840894063804e1c14215825b032627b400e80b70087014404a8018807f013c0378f2323a6027c8e5401d803a018c0218041010d007601f856112fe018c02085330c0601c401480650c7e007c0ea8a0d12ca1a8c00e8eeb025a4452038c56112fe01940638167135501962b08387018d00fe0318561007e0b944bf8041018e00a400f8a0d135618fc0b3897f03aa1a8c093873480c71584031897f003e2834314825d13560bac23b81670d45018e2b080c680bf0a34002400181da000202ac1bb0001010e073800080830b3c000403f8552000201dc2a1000100de9c5840d078e03ec0a4805d0e4e02a2013c061004e00dc919833502aa0ab201bc001004e008c06480c3022218fc0c0802d0422001400f81d5040e018c0d3811302fa041c09d8a5700fa01ec6698033807601e4323402d836a02c41a7803b0c8e0cd403c402788ae008a006c0d501b5001605680018006021400280dd004e115c31f831900660004204800d0186032c052836706de00e432f82bc801b00b400080270c7e1354014819501920f8401380c9032a19641a24001800a18fc01383970002115c0838007006e0c6401684d501ba026c014805f036a0452000c0050c7e0c6400682b524d20002006c63f063200dc0138457007e012c050800c807f00dc0198005004e0e5c31f831908ae00b406e828d007e0294082800718c201bc08c8048807f001418c80dd02ea0a0c26a802701960444033800724fe015404d83c900be00fc1248395045500fe26a8115064900de0198005004e0e5c31f845707de0084020804f03e6010c14a4033800a009c1cb863f0632115c06e8033006e0a0416881a508120084027803f0e960012021c659007f010c02a402d803e00bc0138457000a0374016804f056a014401080a524d21b4a016c02d007e27ac24a8a00807f0e5c8d8807313d500b64f68cb7018a331c06f8948800b00141c5810716c62f2475d8003280e119c0068071005e4674787909b1ff64324249849d00590016042863f063206d400180cf003e075431f80050b0201c41cb8f0f233e025c8cb4005819e0c640389173221204d47d181b10009009e31f802700460e5c03a80bd0b5203e41e38423007e01940378f19013e46c2032c02301de009c1cb8075017a16a41e380f9084600fc2bd80dd13da03e401780bb13d227bc2b080650405009e01180bd0b5203e431f802f072e009c1e38423237602cc01f407580ea3c4c04791a080eb01d404f8f10820b042c1154045803e07540018049020a0112037c48f0936282201acd0d00de00d208cc9e9032e02aa009c115020900160028012822b00141594113800a08ca088c005093d043e002819e821b00143b24071800a1dba000c071000102ee00280ba821700141874109800a0e32083c005051d040600287fe81f7001442340f9a4520002072c00501c903ce288800081df17fc00040e98bf20002073c5f5000103762f1800081b300144dd40d7800a1f62068c0051365033e002830a819300140d140c7800a) (q (ReplayFast.packedGroup 4 0x56005800d004610ac0098103000e254c13b80e3080d004e04c80150022001c00d801304b200847c28016801b003400c8029004a040c003800d010603dc01580a7005a09dca0084070d9a1b3c30986b50dd2100c2c986f709cd00b600689a88057001c07b8083001a0e9c4d44025801a282a000c001006900860008f0c80170004005401d8002015a00dc00113c1006600089de802f00044ac401580022772009c001133d004606c80070026009c001802f018e035c05a84c504ee004407a8025166e02e2008c00101a200441434013817e003604c800d000e174c00e8013003e00a407b80150c4e1e5c3649401134d005600f80d905d6269a009c00100d200360008013003a174c00680d1000e267c12c8f0d07f5004e006800100062792008c0ab00da1b1a006c0010016001c0148003005e017c07b801d0ba6130c040810301061f2c38f86b50d861394285850d039202bc01e8406800f25d4000897312f21ec40058003005e007c4bd810300a5001602c858f0b223492000c003000a00040088013002a1b1c39280dd01d210ac006804f141218fc003806f0682007c0ea851d2252025c7794015803e085a009c013166e004431f80168027001406e801101d2103c00a8012802f043c01640158002001406e801101ea0824363872501d2) (ReplayFast.packedGroup 2 0xf8007002200340098003004610ac0008015001600a407b8005001e002413b82eb0e42176c765852102190056006802705c606d4058801d0099000600a8013020600340308007005206d431f80f70a9e0004323401580260034011842b000e005407181c7020638440e683df13dd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39418 : (runProg 6 (evenMask 217) (s39418,get4 s39418 0) p39418).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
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
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [34, 36] [57] 0 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h23 h28 h30 h64 h76 h78 h84 h90 h93 h102 h104 h107 h117 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s39418 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4170 u20 20) u84 84),(R Z7131 u28 28),(R u1 Z4 1)⟩,⟨Z1041,(R (R (R Z5172 u20 20) u84 84) u112 112),Z1041,Z1041⟩,⟨Z2159,(R Z5625 u112 112),Z2159,Z2159⟩,⟨Z3124,Z6468,Z3124,Z3124⟩⟩,⟨⟨(R Z164 u20 20),(R Z4476 u100 100),Z7280,(R Z164 u20 20)⟩,⟨(R u121 Z1276 121),Z5271,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2344 u110 110),Z5788,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3427,Z6690,Z3427,Z3427⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4785 u76 76) u90 90) u93 93),(R Z7512 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨Z1588,(R (R (R Z5383 u90 90) u107 107) u112 112),Z1588,Z1588⟩,⟨Z2622,Z6002,Z2622,Z2622⟩,⟨Z3644,Z6822,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5086 u20 20) u84 84) u90 90),Z7706,(R u71 Z739 71)⟩,⟨Z1771,(R Z5511 u93 93),Z1771,Z1771⟩,⟨(R u120 (R u104 Z2923 104) 120),Z6232,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,⟨Z3866,Z6934,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4232,Z7162,(R u65 Z22 65)⟩,⟨Z1083,(R Z5195 u90 90),Z1083,Z1083⟩,⟨Z2206,(R Z5649 u117 117),Z2206,Z2206⟩,⟨Z3230,Z6532,Z3230,Z3230⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4614 u107 107),(R Z7356 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1368,(R Z5296 u112 112),Z1368,Z1368⟩,⟨Z2425,(R Z5821 u112 112),Z2425,Z2425⟩,⟨Z3498,Z6737,Z3498,Z3498⟩⟩,⟨⟨Z548,(R Z4836 u76 76),Z7553,Z548⟩,⟨Z1633,(R Z5410 u90 90),Z1633,Z1633⟩,⟨Z2657,Z6044,Z2657,Z2657⟩,⟨Z3713,Z6852,Z3713,Z3713⟩⟩,⟨⟨(R u78 Z787 78),(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107),(R Z7741 u28 28),(R u78 Z787 78)⟩,⟨Z1826,(R (R Z5531 u93 93) u100 100),Z1826,Z1826⟩,⟨(R u121 Z2952 121),Z6292,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z3939 u107 107),Z6990,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4284 u90 90),Z7207,(R u1 Z38 1)⟩,⟨(R Z1126 u118 118),(R Z5222 u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2253,(R (R Z5683 u100 100) u117 117),Z2253,Z2253⟩,⟨Z3321,Z6572,Z3321,Z3321⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4671 u112 112),Z7430,(R (R u7 Z317 7) u23 23)⟩,⟨Z1393,(R (R Z5332 u90 90) u93 93),Z1393,Z1393⟩,⟨Z2507,(R Z5845 u112 112),Z2507,Z2507⟩,⟨Z3547,Z6755,Z3547,Z3547⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4883 u76 76) u112 112),Z7612,(R u78 Z626 78)⟩,⟨(R u1 Z1666 1),Z5435,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 Z2703 120),Z6104,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3763,Z6880,Z3763,Z3763⟩⟩,⟨⟨Z859,(R (R Z5125 u20 20) u84 84),(R Z7767 u28 28),Z859⟩,⟨Z1897,(R Z5564 u93 93),Z1897,Z1897⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6340,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R Z4046 u76 76),(R Z7043 u28 28),(R Z4046 u76 76),(R Z4046 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4392 u93 93),(R Z7249 u28 28),(R u65 Z71 65)⟩,⟨(R (R Z1203 u20 20) u23 23),Z5242,(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨Z2295,(R (R Z5754 u107 107) u112 112),Z2295,Z2295⟩,⟨Z3372,Z6621,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),Z7472,(R u1 Z398 1)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5353 u90 90) u100 100),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2581,Z5956,Z2581,Z2581⟩,⟨Z3594,Z6787,Z3594,Z3594⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z5067 u20 20) u84 84),Z7661,(R (R u78 Z702 78) u110 110)⟩,⟨Z1714,(R Z5480 u107 107),Z1714,Z1714⟩,⟨Z2836,Z6180,Z2836,Z2836⟩,⟨Z3823,Z6898,Z3823,Z3823⟩⟩,⟨⟨(R (R Z938 u20 20) u23 23),(R (R (R Z5153 u20 20) u84 84) u117 117),Z7819,(R (R Z938 u20 20) u23 23)⟩,⟨(R u57 Z2089 57),(R Z5588 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),Z6408,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R (R Z4142 u20 20) u84 84) u100 100),Z7095,(R (R (R Z4142 u20 20) u84 84) u100 100),(R (R (R Z4142 u20 20) u84 84) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4182 u20 20) u84 84),Z7139,(R u1 Z10 1)⟩,⟨(R Z1049 u23 23),(R (R (R Z5177 u20 20) u84 84) u112 112),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2164,Z5631,Z2164,Z2164⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6486,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4492 u100 100),Z7288,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R Z1312 u28 28),(R Z5277 u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2354 62),(R Z5795 u107 107),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3441,Z6708,Z3441,Z3441⟩⟩,⟨⟨Z509,(R (R (R Z4792 u76 76) u90 90) u112 112),(R Z7522 u28 28),Z509⟩,⟨(R Z1600 u93 93),(R (R Z5389 u90 90) u107 107),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2632,Z6013,Z2632,Z2632⟩,⟨Z3651,Z6831,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5090 u20 20) u84 84) u100 100),Z7714,(R u71 Z746 71)⟩,⟨Z1787,(R Z5515 u93 93),Z1787,Z1787⟩,⟨(R u57 Z2940 57),Z6248,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3875,(R Z6949 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4245,Z7182,(R u65 Z26 65)⟩,⟨(R Z1101 u30 30),(R (R Z5201 u90 90) u112 112),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2214,(R Z5667 u100 100),Z2214,Z2214⟩,⟨(R Z3234 u64 64),(R Z6544 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z270 u38 38),Z4628,Z7377,(R Z270 u38 38)⟩,⟨Z1373,Z5302,Z1373,Z1373⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),Z5827,(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,⟨Z3505,Z6742,Z3505,Z3505⟩⟩,⟨⟨Z555,(R (R Z4843 u76 76) u100 100),Z7564,Z555⟩,⟨Z1640,(R Z5417 u90 90),Z1640,Z1640⟩,⟨Z2661,Z6060,Z2661,Z2661⟩,⟨Z3722,Z6860,Z3722,Z3722⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5110 u20 20) u84 84) u93 93),(R Z7746 u28 28),(R u1 Z817 1)⟩,⟨Z1833,(R Z5546 u93 93),Z1833,Z1833⟩,⟨(R u121 Z2956 121),Z6308,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4002 u76 76) u100 100),(R Z6995 u28 28),(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4306 u90 90),Z7221,(R u1 Z42 1)⟩,⟨(R u71 Z1161 71),(R (R Z5228 u93 93) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2257,(R (R (R Z5689 u100 100) u112 112) u117 117),Z2257,Z2257⟩,⟨Z3325,Z6579,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z328 71),Z4706,(R Z7444 u28 28),(R u71 Z328 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5336 u90 90) u93 93) u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u57 Z2521 57),(R Z5858 u117 117),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3564,Z6760,Z3564,Z3564⟩⟩,⟨⟨(R u78 Z679 78),(R Z4889 u76 76),Z7620,(R u78 Z679 78)⟩,⟨(R u1 Z1677 1),Z5442,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2731,Z6124,Z2731,Z2731⟩,⟨Z3778,Z6885,Z3778,Z3778⟩⟩,⟨⟨Z884,(R (R (R Z5130 u20 20) u84 84) u100 100),Z7778,Z884⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R (R Z5568 u93 93) u112 112) u117 117),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z3018,Z6356,Z3018,Z3018⟩,⟨(R (R Z4124 u20 20) u84 84),Z7049,(R (R Z4124 u20 20) u84 84),(R (R Z4124 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4406 u93 93) u117 117),(R Z7254 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1210,(R Z5248 u100 100),Z1210,Z1210⟩,⟨Z2306,Z5766,Z2306,Z2306⟩,⟨Z3378,Z6629,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4763 u20 20) u76 76) u84 84),Z7483,(R u65 Z418 65)⟩,⟨Z1556,(R (R Z5357 u90 90) u100 100),Z1556,Z1556⟩,⟨Z2589,Z5964,Z2589,Z2589⟩,⟨Z3609,(R Z6796 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5072 u20 20) u84 84),Z7676,(R u7 Z707 7)⟩,⟨(R u102 Z1744 102),Z5487,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z2848 u23 23) u56 56),(R Z6194 u28 28),(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,⟨Z3833,Z6903,Z3833,Z3833⟩⟩,⟨⟨Z954,(R (R (R (R Z5158 u20 20) u84 84) u107 107) u112 112),Z7829,Z954⟩,⟨(R u57 Z2099 57),(R Z5596 u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3059 121),Z6424,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R (R (R Z4155 u20 20) u84 84) u107 107),Z7101,(R (R (R Z4155 u20 20) u84 84) u107 107),(R (R (R Z4155 u20 20) u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4187 u20 20) u84 84),Z7151,(R u1 Z14 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5182 u20 20) u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2183 u110 110),(R Z5636 u112 112),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u62 Z3189 62),Z6500,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z194,Z4559,Z7301,Z194⟩,⟨Z1353,(R Z5284 u107 107),Z1353,Z1353⟩,⟨Z2403,(R (R Z5801 u107 107) u112 112),Z2403,Z2403⟩,⟨Z3447,(R Z6721 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z519,(R (R Z4801 u76 76) u100 100),(R Z7528 u28 28),Z519⟩,⟨Z1604,(R (R Z5393 u90 90) u117 117),Z1604,Z1604⟩,⟨Z2642,Z6020,Z2642,Z2642⟩,⟨Z3661,(R Z6840 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z754,(R (R Z5096 u20 20) u84 84),Z7727,Z754⟩,⟨Z1791,(R Z5520 u93 93),Z1791,Z1791⟩,⟨(R u57 Z2944 57),Z6260,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3879,Z6965,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4255 u90 90),(R Z7192 u28 28),(R u65 Z30 65)⟩,⟨Z1108,(R Z5206 u90 90),Z1108,Z1108⟩,⟨Z2245,(R (R (R Z5673 u100 100) u107 107) u112 112),Z2245,Z2245⟩,⟨(R Z3258 u128 128),(R Z6548 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R Z4636 u117 117),Z7404,(R u102 (R u78 Z293 78) 102)⟩,⟨Z1379,(R Z5308 u117 117),Z1379,Z1379⟩,⟨Z2455,(R Z5833 u117 117),Z2455,Z2455⟩,⟨Z3521,Z6747,Z3521,Z3521⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4859 u76 76) u107 107),(R Z7590 u28 28),(R Z572 u28 28)⟩,⟨Z1649,(R Z5423 u93 93),Z1649,Z1649⟩,⟨Z2665,Z6076,Z2665,Z2665⟩,⟨Z3739,Z6866,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5115 u20 20) u84 84) u100 100),(R Z7751 u28 28),(R u65 Z843 65)⟩,⟨(R Z1840 u40 40),(R (R (R Z5552 u93 93) u107 107) u112 112),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u121 Z2960 121),Z6320,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4018 u76 76),Z7016,(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4312 u90 90),Z7232,(R u65 Z63 65)⟩,⟨(R u71 Z1169 71),(R Z5233 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2261,(R (R Z5694 u100 100) u117 117),Z2261,Z2261⟩,⟨Z3333,Z6596,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z336 7),Z4731,(R Z7449 u28 28),(R u7 Z336 7)⟩,⟨Z1459,(R (R Z5343 u90 90) u107 107),Z1459,Z1459⟩,⟨(R u121 Z2547 121),Z5886,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,(R Z6769 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z5058 u20 20) u84 84),(R Z7633 u28 28),(R u78 Z684 78)⟩,⟨(R u65 Z1694 65),(R (R Z5447 u100 100) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2740,Z6138,Z2740,Z2740⟩,⟨Z3789,Z6889,Z3789,Z3789⟩⟩,⟨⟨Z909,(R (R (R (R Z5134 u20 20) u84 84) u100 100) u117 117),Z7786,Z909⟩,⟨(R u7 Z1990 7),(R (R Z5573 u93 93) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),Z6376,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4132 u20 20) u84 84),Z7070,(R (R Z4132 u20 20) u84 84),(R (R Z4132 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4418 u93 93),Z7268,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5252 u100 100),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2316,(R Z5773 u112 112),Z2316,Z2316⟩,⟨Z3386,Z6645,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4768 u76 76) u90 90),Z7487,(R u65 Z431 65)⟩,⟨Z1566,(R (R Z5373 u90 90) u107 107),Z1566,Z1566⟩,⟨(R Z2608 u118 118),Z5980,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3614,Z6802,Z3614,Z3614⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100),Z7684,(R u7 Z716 7)⟩,⟨(R u102 Z1757 102),Z5494,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u120 Z2856 120),Z6204,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3854,Z6913,Z3854,Z3854⟩⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5163 u20 20) u84 84) u107 107),Z7849,(R Z964 u84 84)⟩,⟨(R u121 Z2119 121),Z5611,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6428,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,⟨(R (R Z4160 u20 20) u84 84),Z7110,(R (R Z4160 u20 20) u84 84),(R (R Z4160 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4206 u100 100),Z7156,(R u1 Z18 1)⟩,⟨Z1077,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1077,Z1077⟩,⟨Z2194,Z5642,Z2194,Z2194⟩,⟨(R u126 Z3206 126),Z6511,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4594 u107 107) u112 112),Z7347,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1360,(R Z5288 u117 117),Z1360,Z1360⟩,⟨Z2412,(R Z5816 u107 107),Z2412,Z2412⟩,⟨Z3472,Z6729,Z3472,Z3472⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z4819 u76 76) u93 93) u112 112),Z7543,(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1627 u28 28) u30 30),(R (R Z5398 u90 90) u112 112),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2649,Z6030,Z2649,Z2649⟩,⟨Z3670,(R Z6845 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z5101 u20 20) u84 84),(R Z7735 u28 28),(R Z779 u14 14)⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R (R Z5525 u93 93) u100 100) u112 112),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u57 Z2948 57),Z6272,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3883,Z6980,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4274 u90 90),Z7198,(R u65 Z34 65)⟩,⟨Z1116,Z5214,Z1116,Z1116⟩,⟨Z2249,(R (R Z5678 u100 100) u107 107),Z2249,Z2249⟩,⟨Z3317,(R Z6558 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z308 7),Z4647,Z7417,(R u7 Z308 7)⟩,⟨Z1389,(R (R Z5318 u90 90) u107 107),Z1389,Z1389⟩,⟨(R Z2477 u64 64),(R (R Z5839 u112 112) u117 117),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3530,Z6751,Z3530,Z3530⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4870 u76 76) u107 107),Z7599,(R Z620 u14 14)⟩,⟨(R Z1657 u128 128),(R Z5429 u93 93),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2674,Z6086,Z2674,Z2674⟩,⟨Z3758,Z6872,Z3758,Z3758⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5120 u20 20) u84 84) u112 112),(R Z7756 u28 28),(R u65 Z851 65)⟩,⟨Z1888,(R (R Z5559 u93 93) u112 112),Z1888,Z1888⟩,⟨(R u121 Z2964 121),Z6326,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4030 u76 76),Z7032,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4374 u93 93) u100 100),Z7242,(R u65 Z67 65)⟩,⟨(R u71 Z1175 71),(R Z5238 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R Z5703 u100 100) u117 117),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3352,Z6606,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),Z7466,(R u7 Z342 7)⟩,⟨(R Z1470 u30 30),(R Z5347 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2570,Z5918,Z2570,Z2570⟩,⟨Z3579,Z6777,Z3579,Z3579⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z5063 u20 20) u84 84),(R Z7646 u28 28),(R u78 Z692 78)⟩,⟨(R u65 Z1701 65),(R Z5466 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2777 62),Z6160,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3806,Z6893,Z3806,Z3806⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5149 u20 20) u84 84),Z7801,(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),(R Z5580 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),Z6386,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4137 u20 20) u84 84),Z7078,(R (R Z4137 u20 20) u84 84),(R (R Z4137 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z156,(R Z4435 u107 107),Z7274,Z156⟩,⟨(R u57 Z1245 57),(R Z5257 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2332,Z5778,Z2332,Z2332⟩,⟨Z3413,Z6658,Z3413,Z3413⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4777 u76 76) u112 112),(R Z7502 u28 28),(R Z461 u14 14)⟩,⟨(R Z1579 u23 23),(R Z5377 u90 90),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2613,(R Z5992 u28 28),Z2613,Z2613⟩,⟨Z3619,Z6810,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5081 u20 20) u84 84) u90 90) u112 112),(R Z7691 u28 28),(R u7 Z723 7)⟩,⟨Z1766,Z5502,Z1766,Z1766⟩,⟨(R (R Z2877 u103 103) u117 117),Z6220,(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩,⟨Z3861,Z6923,Z3861,Z3861⟩⟩,⟨⟨Z969,(R (R Z5167 u20 20) u84 84),Z969,Z969⟩,⟨Z2141,(R Z5617 u107 107),Z2141,Z2141⟩,⟨(R Z3118 u128 128),Z6452,(R Z3118 u128 128),(R Z3118 u128 128)⟩,⟨(R (R (R Z4164 u20 20) u84 84) u112 112),Z7127,(R (R (R Z4164 u20 20) u84 84) u112 112),(R (R (R Z4164 u20 20) u84 84) u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4171 u20 20) u84 84),(R Z7133 u28 28),(R u1 Z5 1)⟩,⟨(R Z1044 u23 23),(R (R (R Z5173 u20 20) u84 84) u112 112),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2160,Z5626,Z2160,Z2160⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6470,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4484 u100 100),Z7281,(R Z165 u20 20)⟩,⟨(R u121 Z1277 121),(R Z5273 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2345 u110 110),(R Z5790 u107 107),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3428,Z6694,Z3428,Z3428⟩⟩,⟨⟨Z493,(R (R (R Z4787 u76 76) u90 90) u100 100),Z7516,Z493⟩,⟨Z1589,(R (R Z5384 u90 90) u107 107),Z1589,Z1589⟩,⟨Z2623,Z6004,Z2623,Z2623⟩,⟨Z3645,Z6823,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5087 u20 20) u84 84) u90 90),Z7708,(R u71 Z740 71)⟩,⟨Z1773,(R (R Z5512 u93 93) u107 107),Z1773,Z1773⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6236,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨Z3868,Z6939,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4237 u117 117),Z7168,(R u65 Z23 65)⟩,⟨Z1088,(R (R Z5196 u90 90) u100 100),Z1088,Z1088⟩,⟨Z2207,Z5652,Z2207,Z2207⟩,⟨Z3231,(R Z6536 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z247,(R Z4616 u107 107),(R Z7358 u28 28),Z247⟩,⟨Z1369,Z5298,Z1369,Z1369⟩,⟨Z2427,(R Z5822 u112 112),Z2427,Z2427⟩,⟨Z3500,(R Z6738 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z550,(R (R (R Z4840 u76 76) u100 100) u107 107),Z7561,Z550⟩,⟨Z1634,(R Z5411 u90 90),Z1634,Z1634⟩,⟨Z2658,Z6048,Z2658,Z2658⟩,⟨Z3715,Z6853,Z3715,Z3715⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u112 112),(R (R (R Z5107 u20 20) u84 84) u93 93),(R Z7742 u28 28),(R (R (R Z809 u72 72) u76 76) u112 112)⟩,⟨Z1827,(R Z5543 u93 93),Z1827,Z1827⟩,⟨(R u121 Z2953 121),Z6296,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z6992 u28 28),(R (R (R Z3978 u20 20) u76 76) u84 84),(R (R (R Z3978 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4288 u90 90) u112 112),Z7211,(R u1 Z39 1)⟩,⟨(R Z1127 u118 118),(R (R Z5223 u93 93) u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2254,(R Z5685 u100 100),Z2254,Z2254⟩,⟨Z3322,Z6576,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z324 71),Z4686,Z7437,(R u71 Z324 71)⟩,⟨Z1427,(R (R (R Z5333 u90 90) u93 93) u112 112),Z1427,Z1427⟩,⟨(R u57 Z2509 57),(R (R Z5848 u112 112) u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3548,Z6756,Z3548,Z3548⟩⟩,⟨⟨(R u78 Z629 78),(R (R (R Z4885 u76 76) u112 112) u117 117),Z7614,(R u78 Z629 78)⟩,⟨(R u1 Z1672 1),Z5437,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2722,Z6112,Z2722,Z2722⟩,⟨Z3764,Z6881,Z3764,Z3764⟩⟩,⟨⟨Z864,(R (R Z5126 u20 20) u84 84),Z7770,Z864⟩,⟨(R u102 Z1902 102),(R Z5565 u93 93),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6344,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4121 u20 20) u84 84),Z7044,(R (R Z4121 u20 20) u84 84),(R (R Z4121 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z87,(R Z4399 u93 93),(R Z7250 u28 28),Z87⟩,⟨(R (R (R Z1205 u20 20) u23 23) u56 56),(R Z5243 u117 117),(R (R (R Z1205 u20 20) u23 23) u56 56),(R (R (R Z1205 u20 20) u23 23) u56 56)⟩,⟨Z2297,(R Z5759 u107 107),Z2297,Z2297⟩,⟨Z3373,Z6622,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4760 u20 20) u76 76) u84 84),Z7476,(R u1 Z404 1)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2582,Z5958,Z2582,Z2582⟩,⟨Z3595,Z6789,Z3595,Z3595⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5068 u20 20) u84 84),Z7667,(R (R u78 Z703 78) u110 110)⟩,⟨Z1726,(R Z5481 u112 112),Z1726,Z1726⟩,⟨Z2837,Z6184,Z2837,Z2837⟩,⟨Z3824,Z6899,Z3824,Z3824⟩⟩,⟨⟨(R (R Z940 u20 20) u23 23),(R (R Z5155 u20 20) u84 84),Z7821,(R (R Z940 u20 20) u23 23)⟩,⟨(R u57 Z2091 57),(R (R Z5589 u100 100) u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3048 121),(R Z6412 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R Z4150 u20 20) u84 84),Z7096,(R (R Z4150 u20 20) u84 84),(R (R Z4150 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4183 u20 20) u84 84),Z7141,(R u1 Z11 1)⟩,⟨Z1050,(R (R Z5178 u20 20) u84 84),Z1050,Z1050⟩,⟨Z2166,(R Z5632 u112 112),Z2166,Z2166⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6488,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z4494 u100 100),Z7289,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5278 u107 107) u112 112),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2360 62),(R (R Z5796 u107 107) u112 112),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3443,Z6712,Z3443,Z3443⟩⟩,⟨⟨Z514,(R (R Z4793 u76 76) u90 90),(R Z7523 u28 28),Z514⟩,⟨(R Z1601 u93 93),(R (R Z5390 u90 90) u112 112),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2634,Z6014,Z2634,Z2634⟩,⟨Z3654,Z6833,Z3654,Z3654⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5092 u20 20) u84 84),Z7716,(R u71 Z748 71)⟩,⟨Z1788,(R Z5516 u93 93),Z1788,Z1788⟩,⟨(R u57 Z2941 57),Z6252,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3876,Z6953,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4246,Z7184,(R u65 Z27 65)⟩,⟨Z1103,(R Z5202 u90 90),Z1103,Z1103⟩,⟨Z2242,(R Z5670 u100 100),Z2242,Z2242⟩,⟨(R Z3235 u64 64),(R Z6545 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z4630,Z7385,(R (R Z271 u14 14) u38 38)⟩,⟨Z1375,(R Z5303 u117 117),Z1375,Z1375⟩,⟨(R (R Z2451 u103 103) u112 112),(R Z5828 u117 117),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3506,Z6744,Z3506,Z3506⟩⟩,⟨⟨Z557,(R (R Z4844 u76 76) u100 100),Z7572,Z557⟩,⟨Z1643,(R Z5418 u93 93),Z1643,Z1643⟩,⟨Z2662,(R Z6064 u28 28),Z2662,Z2662⟩,⟨Z3733,Z6861,Z3733,Z3733⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R Z7747 u28 28),(R u1 Z823 1)⟩,⟨Z1834,(R Z5549 u93 93),Z1834,Z1834⟩,⟨(R u121 Z2957 121),(R Z6310 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4004 u76 76) u100 100),(R Z6997 u28 28),(R (R Z4004 u76 76) u100 100),(R (R Z4004 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4307 u90 90),Z7223,(R u1 Z44 1)⟩,⟨(R u71 Z1163 71),(R Z5229 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2258,(R (R Z5691 u100 100) u112 112),Z2258,Z2258⟩,⟨Z3326,Z6580,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z330 71),Z4707,(R Z7445 u28 28),(R u71 Z330 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5338 u90 90) u93 93),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2535 121),(R Z5859 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3566,Z6761,Z3566,Z3566⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4890 u76 76) u117 117),Z7628,(R u78 Z680 78)⟩,⟨(R u1 Z1678 1),(R Z5444 u100 100),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2732,Z6128,Z2732,Z2732⟩,⟨Z3780,Z6886,Z3780,Z3780⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R (R Z5131 u20 20) u84 84) u100 100) u112 112),Z7779,(R Z887 u20 20)⟩,⟨(R u102 Z1957 102),(R (R Z5570 u93 93) u112 112),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z3019 57),Z6360,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R (R Z4126 u20 20) u84 84) u90 90),Z7051,(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R (R Z4126 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4407 u93 93) u117 117),Z7259,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u120 Z1212 120),(R (R Z5249 u100 100) u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2308,Z5767,Z2308,Z2308⟩,⟨Z3382,Z6632,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z7484,(R u65 Z424 65)⟩,⟨Z1557,(R (R Z5358 u90 90) u100 100),Z1557,Z1557⟩,⟨Z2596,Z5968,Z2596,Z2596⟩,⟨Z3610,Z6797,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5073 u20 20) u84 84) u90 90),Z7677,(R u7 Z710 7)⟩,⟨Z1746,(R Z5488 u112 112),Z1746,Z1746⟩,⟨(R (R Z2849 u23 23) u56 56),(R Z6196 u28 28),(R (R Z2849 u23 23) u56 56),(R (R Z2849 u23 23) u56 56)⟩,⟨Z3835,Z6904,Z3835,Z3835⟩⟩,⟨⟨Z956,(R (R (R Z5159 u20 20) u84 84) u107 107),Z7832,Z956⟩,⟨(R u57 Z2100 57),(R Z5597 u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3071,Z6425,Z3071,Z3071⟩,⟨(R (R (R Z4156 u20 20) u84 84) u107 107),Z7106,(R (R (R Z4156 u20 20) u84 84) u107 107),(R (R (R Z4156 u20 20) u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4188 u20 20) u84 84),Z7152,(R u1 Z15 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5183 u20 20) u84 84) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2185 u110 110),(R Z5637 u112 112),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u62 Z3191 62),Z6508,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4583,Z7314,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1355,(R Z5285 u112 112),Z1355,Z1355⟩,⟨Z2404,(R (R Z5803 u107 107) u117 117),Z2404,Z2404⟩,⟨Z3469,Z6724,Z3469,Z3469⟩⟩,⟨⟨Z531,(R (R Z4806 u76 76) u112 112),Z7533,Z531⟩,⟨(R Z1605 u93 93),(R Z5395 u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2645,Z6022,Z2645,Z2645⟩,⟨Z3663,(R Z6841 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z758,(R (R Z5097 u20 20) u84 84),Z7728,Z758⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R Z5522 u93 93) u100 100),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u57 Z2945 57),Z6264,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3880,(R Z6972 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4259 u90 90) u93 93),Z7194,(R u65 Z31 65)⟩,⟨Z1110,(R Z5207 u90 90),Z1110,Z1110⟩,⟨Z2246,(R (R Z5674 u100 100) u107 107),Z2246,Z2246⟩,⟨(R Z3259 u128 128),(R Z6554 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u7 Z303 7),Z4643,Z7407,(R u7 Z303 7)⟩,⟨Z1384,(R Z5309 u117 117),Z1384,Z1384⟩,⟨Z2458,(R Z5834 u117 117),Z2458,Z2458⟩,⟨Z3522,Z6748,Z3522,Z3522⟩⟩,⟨⟨Z599,(R Z4866 u76 76),(R Z7591 u28 28),Z599⟩,⟨(R Z1654 u128 128),(R Z5425 u93 93),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2666,Z6077,Z2666,Z2666⟩,⟨Z3741,Z6867,Z3741,Z3741⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5117 u20 20) u84 84),(R Z7752 u28 28),(R u65 Z845 65)⟩,⟨(R Z1844 u40 40),(R (R (R Z5555 u93 93) u107 107) u117 117),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u121 Z2961 121),Z6322,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4019 u76 76),Z7018,(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4315 u93 93),Z7234,(R u65 Z64 65)⟩,⟨(R u71 Z1171 71),(R Z5234 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2262,(R Z5696 u100 100),Z2262,Z2262⟩,⟨Z3339,Z6600,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4751 u20 20) u76 76) u84 84),(R Z7450 u28 28),(R u7 Z337 7)⟩,⟨Z1461,(R Z5344 u90 90),Z1461,Z1461⟩,⟨(R u121 Z2548 121),Z5890,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3572,Z6772,Z3572,Z3572⟩⟩,⟨⟨(R u78 Z686 78),(R (R (R Z5059 u20 20) u84 84) u93 93),Z7637,(R u78 Z686 78)⟩,⟨(R u65 Z1695 65),(R Z5448 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2741,Z6144,Z2741,Z2741⟩,⟨Z3801,Z6890,Z3801,Z3801⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5136 u20 20) u84 84) u100 100),Z7791,(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R Z5576 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3029 57),Z6377,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R (R Z4134 u20 20) u84 84) u93 93),(R Z7072 u28 28),(R (R (R Z4134 u20 20) u84 84) u93 93),(R (R (R Z4134 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4420 u93 93),Z7270,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1235,(R Z5253 u100 100),Z1235,Z1235⟩,⟨Z2318,Z5774,Z2318,Z2318⟩,⟨Z3388,Z6646,Z3388,Z3388⟩⟩,⟨⟨Z436,(R (R Z4772 u76 76) u100 100),Z7495,Z436⟩,⟨(R Z1574 u23 23),(R Z5374 u90 90),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2610,Z5984,Z2610,Z2610⟩,⟨Z3615,Z6803,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5078 u20 20) u84 84) u90 90),(R Z7688 u28 28),(R u7 Z719 7)⟩,⟨Z1758,(R Z5495 u117 117),Z1758,Z1758⟩,⟨(R u120 Z2858 120),Z6208,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3858,Z6915,Z3858,Z3858⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5164 u20 20) u84 84) u107 107),Z7851,(R Z966 u84 84)⟩,⟨(R u121 Z2126 121),(R Z5613 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6440,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,⟨(R (R (R Z4161 u20 20) u84 84) u112 112),Z7112,(R (R (R Z4161 u20 20) u84 84) u112 112),(R (R (R Z4161 u20 20) u84 84) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4208 u100 100),Z7157,(R u65 Z19 65)⟩,⟨Z1079,(R (R (R Z5189 u20 20) u84 84) u117 117),Z1079,Z1079⟩,⟨Z2196,Z5645,Z2196,Z2196⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),Z6512,(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4600 u107 107),(R Z7353 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1361,Z5290,Z1361,Z1361⟩,⟨Z2413,(R Z5817 u112 112),Z2413,Z2413⟩,⟨Z3488,Z6731,Z3488,Z3488⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4820 u76 76) u93 93),Z7548,(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5401 u90 90) u112 112),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2651,Z6032,Z2651,Z2651⟩,⟨Z3708,(R Z6846 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R Z780 u14 14),(R (R (R Z5102 u20 20) u84 84) u93 93),(R Z7737 u28 28),(R Z780 u14 14)⟩,⟨Z1820,(R (R Z5526 u93 93) u100 100),Z1820,Z1820⟩,⟨(R u121 Z2949 121),Z6284,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3885,(R Z6982 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4279 u90 90) u107 107),Z7200,Z35⟩,⟨Z1119,Z5216,Z1119,Z1119⟩,⟨Z2250,(R (R Z5679 u100 100) u107 107),Z2250,Z2250⟩,⟨Z3318,(R Z6560 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z310 7),Z4648,Z7419,(R u7 Z310 7)⟩,⟨Z1390,(R (R (R Z5328 u90 90) u93 93) u100 100),Z1390,Z1390⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z5841 u112 112),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3531,Z6752,Z3531,Z3531⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4874 u76 76) u107 107),Z7606,(R Z621 u14 14)⟩,⟨(R Z1658 u128 128),(R Z5430 u93 93),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2680,Z6092,Z2680,Z2680⟩,⟨Z3759,Z6873,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5121 u20 20) u84 84),(R Z7763 u28 28),(R u65 Z853 65)⟩,⟨(R Z1893 u38 38),(R Z5560 u93 93),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6327,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4034 u76 76) u117 117),Z7033,(R (R Z4034 u76 76) u117 117),(R (R Z4034 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4387 u93 93) u107 107),Z7244,(R u65 Z68 65)⟩,⟨Z1177,Z5239,Z1177,Z1177⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R Z5704 u100 100) u117 117),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3353,Z6608,Z3353,Z3353⟩⟩,⟨⟨Z387,(R (R (R Z4755 u20 20) u76 76) u84 84),Z7468,Z387⟩,⟨(R Z1471 u30 30),(R (R Z5348 u90 90) u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2572,Z5930,Z2572,Z2572⟩,⟨Z3589,(R Z6783 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u78 Z695 78),(R (R (R Z5064 u20 20) u84 84) u107 107),(R Z7648 u28 28),(R u78 Z695 78)⟩,⟨(R u65 Z1703 65),Z5467,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2781 62),Z6168,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3818,Z6894,Z3818,Z3818⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5150 u20 20) u84 84) u112 112),Z7812,(R Z915 u90 90)⟩,⟨(R u7 Z1997 7),(R (R Z5582 u93 93) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),Z6392,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4138 u20 20) u84 84),Z7080,(R (R Z4138 u20 20) u84 84),(R (R Z4138 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z159,Z4464,Z7275,Z159⟩,⟨(R u57 Z1248 57),(R Z5268 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2334,(R Z5779 u117 117),Z2334,Z2334⟩,⟨Z3422,Z6664,Z3422,Z3422⟩⟩,⟨⟨(R Z462 u14 14),(R Z4778 u76 76),Z7506,(R Z462 u14 14)⟩,⟨Z1584,(R Z5380 u90 90),Z1584,Z1584⟩,⟨Z2617,Z5996,Z2617,Z2617⟩,⟨Z3620,Z6811,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5082 u20 20) u84 84) u90 90),(R Z7693 u28 28),(R u7 Z725 7)⟩,⟨Z1767,(R Z5505 u117 117),Z1767,Z1767⟩,⟨(R u120 (R u104 Z2910 104) 120),Z6224,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,⟨Z3862,Z6926,Z3862,Z3862⟩⟩,⟨⟨Z1023,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1023,Z1023⟩,⟨Z2143,(R Z5619 u107 107),Z2143,Z2143⟩,⟨(R Z3119 u128 128),(R Z6456 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩,⟨(R (R Z4166 u20 20) u84 84),(R Z7128 u28 28),(R (R Z4166 u20 20) u84 84),(R (R Z4166 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4174 u20 20) u84 84) u117 117),(R Z7135 u28 28),(R u1 Z6 1)⟩,⟨(R Z1046 u23 23),(R (R (R (R Z5174 u20 20) u84 84) u112 112) u117 117),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2161,(R Z5628 u117 117),Z2161,Z2161⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6472,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z4486 u100 100) u112 112),Z7282,(R Z166 u20 20)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5275,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2346 u110 110),(R (R Z5792 u107 107) u117 117),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3430,Z6700,Z3430,Z3430⟩⟩,⟨⟨Z500,(R (R Z4789 u76 76) u90 90),Z7518,Z500⟩,⟨Z1597,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1597,Z1597⟩,⟨Z2626,Z6006,Z2626,Z2626⟩,⟨Z3647,Z6825,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5088 u20 20) u84 84) u93 93),Z7710,(R u71 Z742 71)⟩,⟨Z1777,(R Z5513 u93 93),Z1777,Z1777⟩,⟨(R u57 Z2938 57),Z6240,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3873,Z6940,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4238 u117 117),Z7169,(R u65 Z24 65)⟩,⟨Z1089,(R (R Z5199 u90 90) u107 107),Z1089,Z1089⟩,⟨Z2210,(R (R Z5665 u100 100) u112 112),Z2210,Z2210⟩,⟨(R Z3232 u64 64),(R Z6538 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4619 u107 107),Z7364,(R Z268 u14 14)⟩,⟨Z1370,(R Z5299 u117 117),Z1370,Z1370⟩,⟨Z2443,Z5823,Z2443,Z2443⟩,⟨Z3501,Z6739,Z3501,Z3501⟩⟩,⟨⟨Z551,(R (R Z4841 u76 76) u100 100),Z7562,Z551⟩,⟨Z1637,(R (R Z5413 u90 90) u117 117),Z1637,Z1637⟩,⟨Z2659,Z6052,Z2659,Z2659⟩,⟨Z3716,Z6856,Z3716,Z3716⟩⟩,⟨⟨Z811,(R (R (R (R Z5108 u20 20) u84 84) u93 93) u112 112),(R Z7744 u28 28),Z811⟩,⟨Z1828,(R (R Z5544 u93 93) u112 112),Z1828,Z1828⟩,⟨(R u121 Z2954 121),Z6300,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R (R Z3979 u20 20) u76 76) u84 84),(R Z6993 u28 28),(R (R (R Z3979 u20 20) u76 76) u84 84),(R (R (R Z3979 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4291 u90 90),Z7213,(R u1 Z40 1)⟩,⟨(R Z1128 u118 118),(R (R Z5226 u93 93) u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2255,(R Z5686 u100 100),Z2255,Z2255⟩,⟨Z3323,Z6577,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z325 71),Z4687,Z7438,(R u71 Z325 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5334 u90 90) u93 93),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2512 57),(R Z5852 u112 112),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,Z6757,Z3550,Z3550⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4887 u76 76) u112 112),Z7616,(R u78 Z632 78)⟩,⟨(R u1 Z1674 1),Z5438,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2723,Z6116,Z2723,Z2723⟩,⟨Z3775,Z6882,Z3775,Z3775⟩⟩,⟨⟨Z873,(R (R (R Z5128 u20 20) u84 84) u100 100),Z7772,Z873⟩,⟨(R (R Z1923 u103 103) u117 117),(R (R Z5566 u93 93) u112 112),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6348,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4122 u20 20) u84 84),Z7046,(R (R Z4122 u20 20) u84 84),(R (R Z4122 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z88,(R Z4400 u93 93),(R Z7251 u28 28),Z88⟩,⟨(R (R Z1206 u23 23) u56 56),Z5245,(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨Z2299,(R Z5761 u112 112),Z2299,Z2299⟩,⟨Z3375,Z6624,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R (R Z4761 u20 20) u76 76) u84 84) u112 112),Z7477,(R u1 Z405 1)⟩,⟨Z1553,(R (R Z5355 u90 90) u100 100),Z1553,Z1553⟩,⟨Z2584,Z5960,Z2584,Z2584⟩,⟨Z3596,Z6790,Z3596,Z3596⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R (R Z5069 u20 20) u84 84) u117 117),Z7674,(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1735 u38 38),Z5482,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2839,Z6188,Z2839,Z2839⟩,⟨Z3825,Z6900,Z3825,Z3825⟩⟩,⟨⟨(R (R Z942 u20 20) u23 23),(R (R Z5156 u20 20) u84 84),Z7827,(R (R Z942 u20 20) u23 23)⟩,⟨(R u57 Z2095 57),(R (R Z5591 u100 100) u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3055 121),Z6416,(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R (R Z4152 u20 20) u84 84),(R Z7097 u28 28),(R (R Z4152 u20 20) u84 84),(R (R Z4152 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4184 u20 20) u84 84),Z7146,(R u1 Z12 1)⟩,⟨(R Z1070 u93 93),(R (R (R Z5179 u20 20) u84 84) u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2171,(R Z5633 u112 112),Z2171,Z2171⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6492,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4498 u100 100) u117 117),Z7290,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1341,(R Z5279 u107 107),Z1341,Z1341⟩,⟨Z2401,(R (R (R Z5798 u107 107) u112 112) u117 117),Z2401,Z2401⟩,⟨Z3445,Z6713,Z3445,Z3445⟩⟩,⟨⟨Z515,(R (R (R Z4795 u76 76) u90 90) u117 117),(R Z7524 u28 28),Z515⟩,⟨(R Z1602 u93 93),(R Z5391 u90 90),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2635,Z6015,Z2635,Z2635⟩,⟨Z3656,Z6835,Z3656,Z3656⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5094 u20 20) u84 84),Z7719,(R u71 Z749 71)⟩,⟨Z1789,(R (R Z5517 u93 93) u117 117),Z1789,Z1789⟩,⟨(R u57 Z2942 57),(R Z6254 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3877,Z6955,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4248,Z7188,(R u65 Z28 65)⟩,⟨Z1105,(R Z5203 u90 90),Z1105,Z1105⟩,⟨Z2243,(R Z5671 u100 100),Z2243,Z2243⟩,⟨Z3256,(R Z6546 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z4632,Z7387,(R (R Z272 u14 14) u38 38)⟩,⟨Z1377,Z5305,Z1377,Z1377⟩,⟨(R (R (R Z2452 u103 103) u107 107) u112 112),Z5830,(R (R (R Z2452 u103 103) u107 107) u112 112),(R (R (R Z2452 u103 103) u107 107) u112 112)⟩,⟨Z3517,Z6745,Z3517,Z3517⟩⟩,⟨⟨Z561,(R (R Z4847 u76 76) u100 100),Z7582,Z561⟩,⟨Z1644,(R (R Z5419 u93 93) u100 100),Z1644,Z1644⟩,⟨Z2663,Z6068,Z2663,Z2663⟩,⟨Z3735,Z6863,Z3735,Z3735⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5113 u20 20) u84 84) u93 93),(R Z7748 u28 28),(R u1 Z828 1)⟩,⟨Z1838,(R Z5550 u93 93),Z1838,Z1838⟩,⟨(R u121 Z2958 121),(R Z6312 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4014 u76 76) u107 107),Z7003,(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4308 u90 90),Z7225,(R u1 Z45 1)⟩,⟨(R u71 Z1165 71),(R Z5230 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2259,(R (R Z5692 u100 100) u112 112),Z2259,Z2259⟩,⟨Z3328,Z6592,Z3328,Z3328⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z4715 u117 117),(R Z7446 u28 28),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5339 u90 90) u93 93),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2541 121),(R Z5871 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3568,Z6762,Z3568,Z3568⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4900 u76 76) u117 117),Z7629,(R u78 Z681 78)⟩,⟨(R u65 Z1689 65),(R (R Z5445 u100 100) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2735,(R Z6132 u28 28),Z2735,Z2735⟩,⟨Z3783,Z6887,Z3783,Z3783⟩⟩,⟨⟨(R Z888 u20 20),(R (R (R Z5132 u20 20) u84 84) u100 100),Z7783,(R Z888 u20 20)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5571 u93 93) u112 112),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u57 Z3020 57),Z6368,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R (R Z4128 u20 20) u84 84) u90 90),Z7052,(R (R (R Z4128 u20 20) u84 84) u90 90),(R (R (R Z4128 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4415 u93 93),Z7261,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u120 Z1217 120),(R Z5250 u100 100),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2310,(R Z5768 u112 112),Z2310,Z2310⟩,⟨Z3384,Z6638,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4766 u20 20) u76 76) u84 84),Z7485,(R u65 Z427 65)⟩,⟨Z1560,(R (R Z5361 u90 90) u100 100),Z1560,Z1560⟩,⟨Z2602,Z5972,Z2602,Z2602⟩,⟨Z3611,Z6798,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),Z7682,(R u7 Z713 7)⟩,⟨(R u102 Z1755 102),(R Z5492 u112 112),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R Z2850 u23 23) u56 56),Z6200,(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,⟨Z3837,Z6905,Z3837,Z3837⟩⟩,⟨⟨Z958,(R (R (R Z5160 u20 20) u84 84) u107 107),Z7838,Z958⟩,⟨(R u121 Z2115 121),Z5609,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3092 u64 64),Z6426,(R Z3092 u64 64),(R Z3092 u64 64)⟩,⟨(R (R Z4158 u20 20) u84 84),Z7107,(R (R Z4158 u20 20) u84 84),(R (R Z4158 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4197 u93 93),Z7154,(R u1 Z16 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5185 u20 20) u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2187 u110 110),Z5638,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6509,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4590 u107 107),Z7326,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1358,Z5286,Z1358,Z1358⟩,⟨Z2407,(R Z5806 u107 107),Z2407,Z2407⟩,⟨Z3470,Z6725,Z3470,Z3470⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4814 u76 76) u93 93) u100 100),Z7535,(R Z540 u76 76)⟩,⟨Z1606,(R Z5396 u90 90),Z1606,Z1606⟩,⟨Z2646,Z6024,Z2646,Z2646⟩,⟨Z3666,(R Z6842 u28 28),Z3666,Z3666⟩⟩,⟨⟨Z775,(R (R (R Z5098 u20 20) u84 84) u117 117),Z7729,Z775⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R (R Z5523 u93 93) u100 100) u107 107),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u57 Z2946 57),Z6268,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3881,Z6976,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4267 u90 90) u100 100),Z7195,(R u65 Z32 65)⟩,⟨Z1113,Z5209,Z1113,Z1113⟩,⟨Z2247,(R (R Z5675 u100 100) u107 107),Z2247,Z2247⟩,⟨(R Z3260 u128 128),(R Z6555 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u7 Z304 7),Z4645,Z7409,(R u7 Z304 7)⟩,⟨Z1386,Z5312,Z1386,Z1386⟩,⟨Z2461,Z5837,Z2461,Z2461⟩,⟨Z3524,Z6749,Z3524,Z3524⟩⟩,⟨⟨Z615,(R Z4867 u76 76),(R Z7593 u28 28),Z615⟩,⟨(R Z1655 u128 128),(R Z5426 u93 93),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2668,Z6079,Z2668,Z2668⟩,⟨Z3754,Z6870,Z3754,Z3754⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5118 u20 20) u84 84) u107 107),(R Z7753 u28 28),(R u65 Z847 65)⟩,⟨Z1871,(R (R Z5557 u93 93) u107 107),Z1871,Z1871⟩,⟨(R u121 Z2962 121),Z6324,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4022 u76 76) u112 112),Z7025,(R (R Z4022 u76 76) u112 112),(R (R Z4022 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4319,Z7240,(R u65 Z65 65)⟩,⟨(R u71 Z1172 71),(R Z5235 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),(R Z5697 u100 100),(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3341,Z6602,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),Z7455,(R u7 Z339 7)⟩,⟨Z1464,(R (R Z5345 u90 90) u112 112),Z1464,Z1464⟩,⟨Z2560,Z5902,Z2560,Z2560⟩,⟨Z3574,Z6773,Z3574,Z3574⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z5060 u20 20) u84 84),Z7639,(R u78 Z689 78)⟩,⟨(R u65 Z1698 65),(R Z5452 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2744,Z6146,Z2744,Z2744⟩,⟨Z3803,(R Z6891 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5137 u20 20) u84 84) u100 100),Z7792,(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R (R Z5577 u93 93) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3030 57),Z6379,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R (R (R Z4135 u20 20) u84 84) u93 93),Z7075,(R (R (R Z4135 u20 20) u84 84) u93 93),(R (R (R Z4135 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4422 u100 100),Z7271,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1239 57),(R (R Z5254 u100 100) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2319,(R Z5775 u117 117),Z2319,Z2319⟩,⟨Z3390,Z6648,Z3390,Z3390⟩⟩,⟨⟨Z440,(R (R Z4775 u76 76) u107 107),Z7497,Z440⟩,⟨(R Z1577 u23 23),(R (R Z5375 u90 90) u112 112),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R Z2611 u118 118),Z5988,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3616,Z6804,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R Z7689 u28 28),(R u7 Z720 7)⟩,⟨(R Z1762 u100 100),Z5498,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 Z2860 120),Z6210,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3859,Z6916,Z3859,Z3859⟩⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5165 u20 20) u84 84) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2128 121),Z5615,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3106,Z6444,Z3106,Z3106⟩,⟨(R (R (R Z4162 u20 20) u84 84) u112 112),Z7120,(R (R (R Z4162 u20 20) u84 84) u112 112),(R (R (R Z4162 u20 20) u84 84) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4218 u107 107),Z7160,(R u65 Z20 65)⟩,⟨Z1080,(R (R Z5192 u20 20) u84 84),Z1080,Z1080⟩,⟨Z2198,Z5646,Z2198,Z2198⟩,⟨Z3211,Z6524,Z3211,Z3211⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4602 u107 107),(R Z7354 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1363 u28 28),(R Z5292 u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2415,(R Z5818 u112 112),Z2415,Z2415⟩,⟨Z3489,Z6732,Z3489,Z3489⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4829 u76 76) u107 107),Z7549,(R Z545 u107 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5402 u90 90) u112 112),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2652,Z6036,Z2652,Z2652⟩,⟨Z3710,(R Z6847 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R Z782 u14 14),(R (R (R (R Z5103 u20 20) u84 84) u93 93) u100 100),(R Z7738 u28 28),(R Z782 u14 14)⟩,⟨Z1821,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1821,Z1821⟩,⟨(R u121 Z2950 121),Z6286,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3886,Z6986,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4282 u90 90),Z7202,(R u1 Z36 1)⟩,⟨(R Z1124 u118 118),(R Z5218 u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2251,(R (R Z5680 u100 100) u112 112),Z2251,Z2251⟩,⟨Z3319,(R Z6564 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z311 7),(R Z4652 u112 112),Z7427,(R u7 Z311 7)⟩,⟨Z1391,(R (R Z5330 u90 90) u93 93),Z1391,Z1391⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z5842 u112 112),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3545,Z6753,Z3545,Z3545⟩⟩,⟨⟨(R Z623 u14 14),(R (R Z4875 u76 76) u107 107),Z7608,(R Z623 u14 14)⟩,⟨Z1659,(R Z5431 u100 100),Z1659,Z1659⟩,⟨(R u120 Z2693 120),Z6096,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3760,Z6878,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5122 u20 20) u84 84),(R Z7764 u28 28),(R u65 Z854 65)⟩,⟨(R Z1894 u38 38),(R Z5561 u93 93),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6328,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4042 u76 76),Z7040,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4390 u93 93),Z7246,(R u65 Z69 65)⟩,⟨Z1182,(R Z5240 u112 112),Z1182,Z1182⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R Z5707 u100 100),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3355,Z6614,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z4756 u20 20) u76 76) u84 84) u100 100),Z7470,(R u1 Z389 1)⟩,⟨(R Z1472 u30 30),(R Z5350 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2573,Z5942,Z2573,Z2573⟩,⟨Z3591,Z6785,Z3591,Z3591⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z5065 u20 20) u84 84),(R Z7649 u28 28),(R (R u78 Z700 78) u110 110)⟩,⟨(R u65 Z1704 65),Z5471,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2790 62),Z6172,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3820,Z6895,Z3820,Z3820⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5151 u20 20) u84 84),Z7813,(R (R Z916 u84 84) u90 90)⟩,⟨Z2083,(R (R Z5583 u93 93) u117 117),Z2083,Z2083⟩,⟨(R u57 Z3034 57),Z6400,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R Z4139 u20 20) u84 84),Z7081,(R (R Z4139 u20 20) u84 84),(R (R Z4139 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4467,Z7276,(R Z162 u20 20)⟩,⟨(R u57 Z1253 57),Z5269,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2336,Z5781,Z2336,Z2336⟩,⟨Z3424,Z6668,Z3424,Z3424⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4780 u76 76) u117 117),Z7508,(R u78 Z473 78)⟩,⟨Z1585,(R Z5381 u90 90),Z1585,Z1585⟩,⟨Z2619,Z5998,Z2619,Z2619⟩,⟨Z3632,Z6812,Z3632,Z3632⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5083 u20 20) u84 84) u90 90),Z7699,(R u71 Z733 71)⟩,⟨Z1768,Z5508,Z1768,Z1768⟩,⟨(R u120 Z2911 120),Z6226,(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨Z3863,Z6929,Z3863,Z3863⟩⟩,⟨⟨Z1028,(R (R Z5170 u20 20) u84 84),Z1028,Z1028⟩,⟨Z2154,(R Z5623 u107 107),Z2154,Z2154⟩,⟨(R Z3120 u128 128),Z6460,(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨(R (R Z4167 u20 20) u84 84),(R Z7129 u28 28),(R (R Z4167 u20 20) u84 84),(R (R Z4167 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z7136 u28 28),(R u1 Z7 1)⟩,⟨(R Z1047 u23 23),(R (R (R Z5176 u20 20) u84 84) u112 112),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2162,Z5630,Z2162,Z2162⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6484,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4488 u100 100) u112 112),Z7287,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5276,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2351 62),(R Z5794 u107 107),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3434,Z6704,Z3434,Z3434⟩⟩,⟨⟨Z503,(R (R (R Z4790 u76 76) u90 90) u107 107),Z7520,Z503⟩,⟨Z1598,(R (R Z5388 u90 90) u107 107),Z1598,Z1598⟩,⟨Z2631,Z6008,Z2631,Z2631⟩,⟨Z3649,(R Z6829 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5089 u20 20) u84 84),Z7712,(R u71 Z745 71)⟩,⟨Z1782,(R (R Z5514 u93 93) u112 112),Z1782,Z1782⟩,⟨(R u57 Z2939 57),Z6244,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3874,Z6942,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4240 u117 117),Z7170,(R u65 Z25 65)⟩,⟨(R Z1098 u30 30),(R Z5200 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2212,(R Z5666 u100 100),Z2212,Z2212⟩,⟨(R Z3233 u64 64),(R Z6542 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4627,Z7371,(R (R Z269 u14 14) u38 38)⟩,⟨Z1372,Z5301,Z1372,Z1372⟩,⟨(R (R (R Z2448 u103 103) u107 107) u112 112),(R Z5824 u117 117),(R (R (R Z2448 u103 103) u107 107) u112 112),(R (R (R Z2448 u103 103) u107 107) u112 112)⟩,⟨Z3503,Z6741,Z3503,Z3503⟩⟩,⟨⟨Z553,(R (R (R Z4842 u76 76) u100 100) u112 112),Z7563,Z553⟩,⟨Z1638,(R (R Z5414 u90 90) u117 117),Z1638,Z1638⟩,⟨Z2660,Z6056,Z2660,Z2660⟩,⟨Z3719,Z6859,Z3719,Z3719⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5109 u20 20) u84 84) u93 93),(R Z7745 u28 28),(R u1 Z814 1)⟩,⟨Z1832,(R Z5545 u93 93),Z1832,Z1832⟩,⟨(R u121 Z2955 121),Z6304,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z3995 u76 76) u93 93),(R Z6994 u28 28),(R (R Z3995 u76 76) u93 93),(R (R Z3995 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4292 u90 90),Z7219,(R u1 Z41 1)⟩,⟨(R u71 Z1158 71),(R Z5227 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2256,(R (R Z5687 u100 100) u112 112),Z2256,Z2256⟩,⟨Z3324,Z6578,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z327 71),Z4691,Z7440,(R u71 Z327 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5335 u90 90) u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2518 57),Z5856,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3563,Z6758,Z3563,Z3563⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4888 u76 76) u112 112),Z7619,(R Z651 u93 93)⟩,⟨(R u1 Z1675 1),(R Z5439 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2729,Z6120,Z2729,Z2729⟩,⟨Z3776,Z6884,Z3776,Z3776⟩⟩,⟨⟨Z882,(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),Z7776,Z882⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5567 u93 93) u112 112),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6354,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4123 u20 20) u84 84),Z7047,(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4402 u93 93),(R Z7253 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1207 u20 20) u23 23) u56 56),Z5246,(R (R (R Z1207 u20 20) u23 23) u56 56),(R (R (R Z1207 u20 20) u23 23) u56 56)⟩,⟨Z2304,Z5762,Z2304,Z2304⟩,⟨Z3376,Z6628,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4762 u20 20) u76 76) u84 84),Z7478,(R u65 Z415 65)⟩,⟨Z1554,(R (R (R Z5356 u90 90) u100 100) u112 112),Z1554,Z1554⟩,⟨Z2585,Z5962,Z2585,Z2585⟩,⟨Z3608,Z6791,Z3608,Z3608⟩⟩,⟨⟨Z705,(R (R Z5071 u20 20) u84 84),Z7675,Z705⟩,⟨(R u102 Z1743 102),Z5483,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2842,Z6192,Z2842,Z2842⟩,⟨Z3830,Z6902,Z3830,Z3830⟩⟩,⟨⟨(R Z943 u23 23),(R (R (R Z5157 u20 20) u84 84) u107 107),Z7828,(R Z943 u23 23)⟩,⟨(R u57 Z2097 57),(R Z5592 u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3057 121),Z6420,(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨(R (R (R Z4154 u20 20) u84 84) u107 107),Z7099,(R (R (R Z4154 u20 20) u84 84) u107 107),(R (R (R Z4154 u20 20) u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4185 u20 20) u84 84),Z7150,(R u1 Z13 1)⟩,⟨(R Z1072 u117 117),(R (R Z5181 u20 20) u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2177,(R (R Z5634 u112 112) u117 117),Z2177,Z2177⟩,⟨(R u62 Z3182 62),(R Z6496 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R Z4510 u100 100),Z7291,(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1352,(R Z5283 u107 107),Z1352,Z1352⟩,⟨Z2402,(R (R Z5800 u107 107) u112 112),Z2402,Z2402⟩,⟨Z3446,Z6714,Z3446,Z3446⟩⟩,⟨⟨Z518,(R (R Z4797 u76 76) u90 90),(R Z7527 u28 28),Z518⟩,⟨(R Z1603 u93 93),(R Z5392 u90 90),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2637,Z6016,Z2637,Z2637⟩,⟨Z3658,(R Z6839 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5095 u20 20) u84 84) u112 112),Z7722,(R u71 Z751 71)⟩,⟨Z1790,(R Z5519 u93 93),Z1790,Z1790⟩,⟨(R u57 Z2943 57),(R Z6256 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3878,Z6957,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4251,Z7191,(R u65 Z29 65)⟩,⟨Z1107,(R (R Z5204 u90 90) u117 117),Z1107,Z1107⟩,⟨Z2244,(R (R Z5672 u100 100) u107 107),Z2244,Z2244⟩,⟨Z3257,(R Z6547 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R Z4635 u117 117),Z7403,(R u102 (R u78 Z291 78) 102)⟩,⟨Z1378,Z5306,Z1378,Z1378⟩,⟨(R (R Z2453 u103 103) u107 107),Z5831,(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,⟨Z3519,Z6746,Z3519,Z3519⟩⟩,⟨⟨Z564,(R (R Z4848 u76 76) u100 100),(R Z7589 u28 28),Z564⟩,⟨Z1646,(R (R Z5422 u93 93) u107 107),Z1646,Z1646⟩,⟨Z2664,Z6072,Z2664,Z2664⟩,⟨Z3737,Z6865,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5114 u20 20) u84 84) u93 93),(R Z7750 u28 28),(R u65 Z840 65)⟩,⟨(R Z1839 u40 40),(R (R Z5551 u93 93) u107 107),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u121 Z2959 121),Z6316,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4015 u76 76) u107 107),Z7010,(R (R Z4015 u76 76) u107 107),(R (R Z4015 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4311 u90 90),Z7230,(R u65 Z62 65)⟩,⟨(R u71 Z1167 71),(R (R Z5231 u93 93) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2260,(R Z5693 u100 100),Z2260,Z2260⟩,⟨Z3331,Z6594,Z3331,Z3331⟩⟩,⟨⟨(R u7 Z335 7),(R Z4719 u117 117),(R Z7447 u28 28),(R u7 Z335 7)⟩,⟨Z1458,(R Z5342 u90 90),Z1458,Z1458⟩,⟨(R u121 Z2542 121),Z5874,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3569,Z6763,Z3569,Z3569⟩⟩,⟨⟨(R u78 Z683 78),(R (R (R Z5057 u20 20) u84 84) u90 90),Z7631,(R u78 Z683 78)⟩,⟨(R u65 Z1692 65),(R Z5446 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2738,Z6136,Z2738,Z2738⟩,⟨Z3784,Z6888,Z3784,Z3784⟩⟩,⟨⟨Z897,(R (R (R Z5133 u20 20) u84 84) u100 100),Z7784,Z897⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z5572 u93 93),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u57 Z3021 57),Z6372,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4130 u20 20) u84 84),Z7062,(R (R Z4130 u20 20) u84 84),(R (R Z4130 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4416 u93 93),Z7265,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u120 Z1223 120),(R (R Z5251 u100 100) u112 112),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2313,(R Z5772 u112 112),Z2313,Z2313⟩,⟨Z3385,Z6644,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4767 u20 20) u76 76) u84 84),Z7486,(R u65 Z428 65)⟩,⟨Z1563,(R (R Z5362 u90 90) u100 100),Z1563,Z1563⟩,⟨(R Z2607 u118 118),Z5976,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3613,Z6799,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5075 u20 20) u84 84) u90 90),Z7683,(R u7 Z714 7)⟩,⟨(R u102 Z1756 102),(R Z5493 u112 112),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2851 u23 23),Z6202,(R Z2851 u23 23),(R Z2851 u23 23)⟩,⟨Z3840,Z6911,Z3840,Z3840⟩⟩,⟨⟨Z961,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),Z7841,Z961⟩,⟨(R u121 Z2117 121),(R Z5610 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6427,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,⟨(R (R Z4159 u20 20) u84 84),(R Z7108 u28 28),(R (R Z4159 u20 20) u84 84),(R (R Z4159 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4200 u93 93),Z7155,(R u1 Z17 1)⟩,⟨Z1076,(R (R Z5186 u20 20) u84 84),Z1076,Z1076⟩,⟨(R Z2188 u110 110),(R Z5639 u117 117),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u126 Z3199 126),Z6510,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4591 u107 107),Z7337,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1359,Z5287,Z1359,Z1359⟩,⟨Z2409,(R Z5810 u107 107),Z2409,Z2409⟩,⟨Z3471,Z6727,Z3471,Z3471⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4817 u76 76) u93 93) u107 107),Z7537,(R (R Z541 u76 76) u107 107)⟩,⟨Z1614,(R (R Z5397 u90 90) u112 112),Z1614,Z1614⟩,⟨Z2647,Z6028,Z2647,Z2647⟩,⟨Z3668,(R Z6844 u28 28),Z3668,Z3668⟩⟩,⟨⟨Z777,(R (R Z5100 u20 20) u84 84),(R Z7734 u28 28),Z777⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R Z5524 u93 93) u100 100),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u57 Z2947 57),Z6270,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3882,Z6978,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4268 u90 90) u100 100),Z7196,(R u65 Z33 65)⟩,⟨Z1114,(R Z5210 u100 100),Z1114,Z1114⟩,⟨Z2248,(R (R (R Z5676 u100 100) u107 107) u117 117),Z2248,Z2248⟩,⟨(R Z3261 u128 128),(R Z6556 u28 28),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u7 Z306 7),Z4646,Z7416,(R u7 Z306 7)⟩,⟨Z1388,(R (R Z5315 u90 90) u100 100),Z1388,Z1388⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z5838 u112 112),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3525,Z6750,Z3525,Z3525⟩⟩,⟨⟨Z618,(R (R (R Z4869 u76 76) u107 107) u112 112),(R Z7594 u28 28),Z618⟩,⟨(R Z1656 u128 128),(R (R Z5427 u93 93) u117 117),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2669,Z6080,Z2669,Z2669⟩,⟨Z3756,Z6871,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5119 u20 20) u84 84),(R Z7755 u28 28),(R u65 Z849 65)⟩,⟨Z1885,(R (R Z5558 u93 93) u107 107),Z1885,Z1885⟩,⟨(R u121 Z2963 121),Z6325,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4024 u76 76) u112 112),Z7031,(R (R Z4024 u76 76) u112 112),(R (R Z4024 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4371 u93 93),Z7241,(R u65 Z66 65)⟩,⟨(R u71 Z1174 71),Z5237,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R Z5701 u100 100),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3351,Z6604,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4753 u20 20) u76 76) u84 84),Z7461,(R u7 Z340 7)⟩,⟨(R Z1469 u30 30),(R Z5346 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2564,Z5906,Z2564,Z2564⟩,⟨Z3575,Z6775,Z3575,Z3575⟩⟩,⟨⟨(R u78 Z690 78),(R (R (R Z5061 u20 20) u84 84) u100 100),Z7641,(R u78 Z690 78)⟩,⟨(R u65 Z1700 65),(R Z5453 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2745,Z6148,Z2745,Z2745⟩,⟨Z3805,Z6892,Z3805,Z3805⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5148 u20 20) u84 84) u107 107),Z7799,(R Z913 u84 84)⟩,⟨(R u7 Z1995 7),(R Z5579 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3031 57),Z6380,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R (R (R Z4136 u20 20) u84 84) u93 93),Z7076,(R (R (R Z4136 u20 20) u84 84) u93 93),(R (R (R Z4136 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨Z141,(R Z4434 u107 107),Z7272,Z141⟩,⟨(R u57 Z1242 57),(R Z5256 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2320,Z5777,Z2320,Z2320⟩,⟨Z3412,Z6652,Z3412,Z3412⟩⟩,⟨⟨Z456,(R Z4776 u76 76),Z7499,Z456⟩,⟨(R Z1578 u23 23),(R Z5376 u90 90),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R Z2612 u118 118),(R Z5990 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3618,(R Z6808 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5080 u20 20) u84 84) u90 90),(R Z7690 u28 28),(R u7 Z722 7)⟩,⟨Z1765,(R Z5499 u117 117),Z1765,Z1765⟩,⟨Z2869,Z6212,Z2869,Z2869⟩,⟨Z3860,Z6920,Z3860,Z3860⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z5166 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z2131 u107 107),Z5616,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3117,Z6448,Z3117,Z3117⟩,⟨(R (R (R Z4163 u20 20) u84 84) u112 112),Z7122,(R (R (R Z4163 u20 20) u84 84) u112 112),(R (R (R Z4163 u20 20) u84 84) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4221,Z7161,(R u65 Z21 65)⟩,⟨Z1082,(R (R Z5194 u90 90) u93 93),Z1082,Z1082⟩,⟨Z2200,(R Z5648 u117 117),Z2200,Z2200⟩,⟨Z3229,Z6528,Z3229,Z3229⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4603 u107 107),(R Z7355 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1364 u28 28),(R Z5293 u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2417,(R (R Z5819 u112 112) u117 117),Z2417,Z2417⟩,⟨Z3491,Z6735,Z3491,Z3491⟩⟩,⟨⟨Z547,(R Z4832 u76 76),Z7550,Z547⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5406 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2656,Z6040,Z2656,Z2656⟩,⟨Z3712,Z6850,Z3712,Z3712⟩⟩,⟨⟨Z783,(R (R (R Z5105 u20 20) u84 84) u93 93),(R Z7739 u28 28),Z783⟩,⟨Z1822,(R (R Z5530 u93 93) u100 100),Z1822,Z1822⟩,⟨(R u121 Z2951 121),Z6288,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z3895 u76 76),Z6988,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4283 u90 90),Z7204,(R u1 Z37 1)⟩,⟨(R Z1125 u118 118),Z5221,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2252,(R Z5681 u100 100),Z2252,Z2252⟩,⟨Z3320,(R Z6568 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z315 7),(R Z4665 u112 112),Z7428,(R u7 Z315 7)⟩,⟨Z1392,(R (R (R Z5331 u90 90) u93 93) u107 107),Z1392,Z1392⟩,⟨(R (R Z2480 u40 40) u64 64),(R (R Z5843 u112 112) u117 117),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3546,(R Z6754 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z625,(R Z4882 u76 76),Z7610,Z625⟩,⟨(R u1 Z1663 1),(R Z5434 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 Z2697 120),Z6100,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3762,Z6879,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5123 u20 20) u84 84) u117 117),(R Z7765 u28 28),(R u65 Z856 65)⟩,⟨(R Z1895 u38 38),(R (R Z5562 u93 93) u117 117),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6336,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z4043 u76 76),Z7041,(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4391 u93 93),(R Z7248 u28 28),(R u65 Z70 65)⟩,⟨Z1196,Z5241,Z1196,Z1196⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z5753 u107 107),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3357,Z6620,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4758 u20 20) u76 76) u84 84),Z7471,(R u1 Z392 1)⟩,⟨(R u126 Z1541 126),(R Z5351 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2576,Z5950,Z2576,Z2576⟩,⟨Z3593,Z6786,Z3593,Z3593⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R (R Z5066 u20 20) u84 84) u112 112),Z7654,(R (R u78 Z701 78) u110 110)⟩,⟨Z1712,(R (R Z5474 u107 107) u112 112),Z1712,Z1712⟩,⟨Z2825,Z6176,Z2825,Z2825⟩,⟨Z3821,Z6897,Z3821,Z3821⟩⟩,⟨⟨Z917,(R (R Z5152 u20 20) u84 84),Z7814,Z917⟩,⟨(R u57 Z2086 57),(R Z5586 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3045 121),Z6404,(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R (R Z4140 u20 20) u84 84),Z7089,(R (R Z4140 u20 20) u84 84),(R (R Z4140 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z163,(R Z4474 u100 100),Z7279,Z163⟩,⟨(R u57 Z1254 57),(R Z5270 u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2342 u110 110),(R Z5784 u117 117),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3425,Z6672,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z484 78),(R Z4782 u76 76),Z7510,(R u78 Z484 78)⟩,⟨Z1586,(R (R Z5382 u90 90) u107 107),Z1586,Z1586⟩,⟨Z2620,Z6000,Z2620,Z2620⟩,⟨Z3642,Z6814,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),Z7705,(R u71 Z736 71)⟩,⟨Z1770,(R (R Z5509 u93 93) u100 100),Z1770,Z1770⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6228,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3864,Z6931,Z3864,Z3864⟩⟩,⟨⟨Z1032,(R (R Z5171 u20 20) u84 84),Z1032,Z1032⟩,⟨Z2157,(R Z5624 u107 107),Z2157,Z2157⟩,⟨(R Z3123 u128 128),Z6464,(R Z3123 u128 128),(R Z3123 u128 128)⟩,⟨(R (R Z4168 u20 20) u84 84),(R Z7130 u28 28),(R (R Z4168 u20 20) u84 84),(R (R Z4168 u20 20) u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39418 ok39418)
