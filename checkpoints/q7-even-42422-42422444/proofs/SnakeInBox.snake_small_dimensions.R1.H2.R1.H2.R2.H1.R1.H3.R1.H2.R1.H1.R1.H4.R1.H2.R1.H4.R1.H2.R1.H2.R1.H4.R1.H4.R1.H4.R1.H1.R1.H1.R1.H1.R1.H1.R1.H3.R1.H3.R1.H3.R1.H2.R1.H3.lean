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
private def s23407 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 819749695013699628) (lf 155653) (lf 155653)) (node (lf 34638576050203) (lf 1144039658134208584) (lf 34638576050203) (lf 34638576050203)) (node (lf 16712016101) (lf 7969903241739952013320) (lf 16712016101) (lf 16712016101)) (lf 9060483096)) (node (node (lf 1204243) (lf 100061329932340) (lf 1204243) (lf 1204243)) (node (lf 15369674949) (lf 1130484879457419272) (lf 15369674949) (lf 15369674949)) (node (lf 2007269) (lf 7231862349700968775702) (lf 2007269) (lf 2007269)) (lf 136348502523976)) (node (node (lf 12819112095) (lf 864791188845625398) (lf 12819112095) (lf 12819112095)) (node (lf 1098995421161226388) (lf 1130507971080994852) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3211529) (lf 8560289139485441769508) (lf 3211529) (lf 3211529)) (lf 125351037157400)) (node (node (lf 97318390292645) (lf 1035953265466703930) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332690051105) (lf 6493920521460625080328) (lf 53332690051105) (lf 53332690051105)) (node (lf 3473749) (lf 7969876249829001691198) (lf 3473749) (lf 3473749)) (lf 12885606464))) (node (node (node (lf 1597587) (lf 864785692227010604) (lf 1597587) (lf 1597587)) (node (lf 140200686117047) (lf 1035944469373648980) (lf 140200686117047) (lf 140200686117047)) (node (lf 7315742765) (lf 7969759128750899150860) (lf 7315742765) (lf 7315742765)) (lf 14228185172)) (node (node (lf 116558232961156) (lf 1026926274868150324) (lf 116558232961156) (lf 116558232961156)) (node (lf 57729259987013) (lf 1130514566271811592) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114783975) (lf 8560181045397803286550) (lf 17114783975) (lf 17114783975)) (lf 589848)) (node (node (lf 2617548835) (lf 1144014369366655030) (lf 2617548835) (lf 2617548835)) (node (lf 53332287348761) (lf 138001058709546) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326231) (lf 8560172046994641551398) (lf 3326231) (lf 3326231)) (lf 105564659515436)) (node (node (lf 352295) (lf 8634031095177303195712) (lf 352295) (lf 352295)) (node (lf 15772475619) (lf 7453160220494521352200) (lf 15772475619) (lf 15772475619)) (lf 3514795) (lf 17046683720))) (node (node (node (lf 11074117765) (lf 1144008871808401452) (lf 11074117765) (lf 11074117765)) (node (lf 106115691323553) (lf 128649974775894) (lf 106115691323553) (lf 106115691323553)) (node (lf 1007735) (lf 7969714097152671875092) (lf 1007735) (lf 1007735)) (lf 94567060275244)) (node (node (lf 18143619768329) (lf 1026937269984591924) (lf 18143619768329) (lf 18143619768329)) (node (lf 15772246211) (lf 1130488178931875862) (lf 15772246211) (lf 15772246211)) (node (lf 1007707) (lf 7453250305681208459296) (lf 1007707) (lf 1007707)) (lf 1116987273641295896)) (node (node (lf 125905692565637) (lf 1035933474257109050) (lf 125905692565637) (lf 125905692565637)) (node (lf 1777876) (lf 1130534360165761072) (lf 1777876) (lf 1777876)) (node (lf 3522869) (lf 8560262121186212380714) (lf 3522869) (lf 3522869)) (lf 704564)) (node (node (lf 1387172460461703204) (lf 8486529200181396406336) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 128108474179749) (lf 828753600028393480) (lf 128108474179749) (lf 128108474179749)) (lf 3391859) (lf 14630518874))) (node (node (node (lf 9195012228) (lf 8634058105779951190060) (lf 9195012228) (lf 9195012228)) (node (lf 14161584323) (lf 9371999951612480929882) (lf 14161584323) (lf 14161584323)) (node (lf 2056439) (lf 7969849205141493235732) (lf 2056439) (lf 2056439)) (lf 136348502523956)) (node (node (lf 10805797005) (lf 125351037239348) (lf 10805797005) (lf 10805797005)) (node (lf 981901281160872082) (lf 1130507970409906202) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 14093884496544902529086) (lf 7453250307880231714852) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 1026926274868150296)) (node (node (lf 58827831877675) (lf 1144030862041055290) (lf 58827831877675) (lf 58827831877675)) (node (lf 1126020317460381850) (lf 1103490773510832196) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3547567) (lf 891820490707484740) (lf 3547567) (lf 3547567)) (lf 128655075131446)) (node (node (lf 105015642841255) (lf 125351037157448) (lf 105015642841255) (lf 105015642841255)) (node (lf 135805726941383) (lf 909828288926007304) (lf 135805726941383) (lf 135805726941383)) (lf 3441021) (lf 136354877866086)))) (node (node (node (node (lf 1106053) (lf 864785690750566444) (lf 1106053) (lf 1106053)) (node (lf 11585104749883086422042) (lf 1144042956669141064) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 61030076604459) (lf 8560289124092278980616) (lf 61030076604459) (lf 61030076604459)) (lf 11543830572)) (node (node (lf 10134659219) (lf 5771837492) (lf 10134659219) (lf 10134659219)) (node (lf 1026937276495052932) (lf 1130491476527284232) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121147495) (lf 7453232285785140805654) (lf 8121147495) (lf 8121147495)) (lf 125353654517846)) (node (node (lf 14966579355) (lf 954863182198407222) (lf 14966579355) (lf 14966579355)) (node (lf 48934106488855) (lf 134702523793446) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178765) (lf 828759099599880230) (lf 3178765) (lf 3178765)) (lf 1144034160575987736)) (node (node (lf 95119232770189) (lf 1117021358502264890) (lf 95119232770189) (lf 95119232770189)) (node (lf 12986944728738600517664) (lf 7453151213295266594824) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3424599) (lf 7969885260326791331908) (lf 3424599) (lf 3424599)) (lf 126456722931776))) (node (node (node (lf 1409359877) (lf 8486367059599694495788) (lf 1409359877) (lf 1409359877)) (node (lf 139650863194294) (lf 8634103163766457532500) (lf 139650863194294) (lf 139650863194294)) (node (lf 8523735147) (lf 891813890684928012) (lf 8523735147) (lf 8523735147)) (lf 14630838362)) (node (node (lf 1252047977019793426) (lf 1144019866924613684) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 57729259986953) (lf 1103509461182251016) (lf 57729259986953) (lf 57729259986953)) (node (lf 13872496543863466164312) (lf 828753601236353050) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 786456)) (node (node (lf 12013838499) (lf 1116992771199860790) (lf 12013838499) (lf 12013838499)) (node (lf 53332287332425) (lf 1103492970789290026) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244315) (lf 8560262118987189125158) (lf 3244315) (lf 3244315)) (lf 119858310889516)) (node (node (lf 909351) (lf 1026926274868330560) (lf 909351) (lf 909351)) (node (lf 15772442787) (lf 828747002958528520) (lf 15772442787) (lf 15772442787)) (lf 3424613) (lf 125358553464916))) (node (node (node (lf 13221798021) (lf 8412670155297269645356) (lf 13221798021) (lf 13221798021)) (node (lf 106115288670369) (lf 1144039658134208598) (lf 106115288670369) (lf 106115288670369)) (node (lf 1007715) (lf 828753600833699860) (lf 1007715) (lf 1007715)) (lf 1035922481624170540)) (node (node (lf 48930482233365) (lf 119852807929908) (lf 48930482233365) (lf 48930482233365)) (node (lf 1663117) (lf 1130500273559961622) (lf 1663117) (lf 1663117)) (node (lf 2056411) (lf 999900283084193824) (lf 2056411) (lf 2056411)) (lf 5771788312)) (node (node (lf 125355399856260) (lf 116553870278714) (lf 125355399856260) (lf 125355399856260)) (node (lf 16644776148) (lf 138001998348358) (lf 16644776148) (lf 16644776148)) (node (lf 3359035) (lf 999900284157935664) (lf 3359035) (lf 3359035)) (lf 15435874356)) (node (node (lf 1499191) (lf 9371981922920320254016) (lf 1499191) (lf 1499191)) (node (lf 1099005867796758692) (lf 7969741112153366380552) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3375481) (lf 136354072559706))) (node (node (node (lf 1269899) (lf 1116987273641721900) (lf 1269899) (lf 1269899)) (node (lf 15235342531) (lf 1117018059967332448) (lf 15235342531) (lf 15235342531)) (node (lf 2056419) (lf 8191246162823429537812) (lf 2056419) (lf 2056419)) (lf 125353654517818)) (node (node (lf 12684845197) (lf 1117018059967332404) (lf 12684845197) (lf 12684845197)) (node (lf 48933972254741) (lf 1130494776672829472) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203773386943) (lf 8560081973902582349860) (lf 140203773386943) (lf 140203773386943)) (lf 119852807815192)) (node (node (lf 1053936882281627786) (lf 136347495612474) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1826911) (lf 1103509465343000646) (lf 1826911) (lf 1826911)) (node (lf 3211591) (lf 1044942878038360132) (lf 3211591) (lf 3211591)) (lf 589882)) (node (node (lf 9076653869361651925158) (lf 139646433149000) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076870068535266394278) (lf 1071957875511640072) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359103) (lf 139654620758136)))) (node (node (node (node (lf 1597573) (lf 94564442914860) (lf 1597573) (lf 1597573)) (node (lf 1564735) (lf 1026937269984608340) (lf 1564735) (lf 1564735)) (node (lf 109412288176132714901618730) (lf 6124994649384040972300) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 12214919222)) (node (node (lf 14161207443) (lf 126450682773556) (lf 14161207443) (lf 14161207443)) (node (lf 1468229558448218178) (lf 1130500272620437512) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 8523800663) (lf 891813891356016662) (lf 8523800663) (lf 8523800663)) (lf 1026940571136852058)) (node (node (lf 8191210140627843104918) (lf 1026920777310076982) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103367511432038939215052822) (lf 1130512369261789222) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3195157) (lf 882806693175001126) (lf 3195157) (lf 3195157)) (lf 139646433230872)) (node (node (lf 792728653582860428) (lf 105558888218688) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1859683) (lf 8781316786604770230280) (lf 1859683) (lf 1859683)) (node (lf 3391835) (lf 8781623064364780814404) (lf 3391835) (lf 3391835)) (lf 14227767368))) (node (node (node (lf 2483134469) (lf 954857684640268332) (lf 2483134469) (lf 2483134469)) (node (lf 1581121) (lf 9150621005030519259220) (lf 1581121) (lf 1581121)) (node (lf 17114718439) (lf 8560262104693537964044) (lf 17114718439) (lf 17114718439)) (lf 15301927012)) (node (node (lf 819742003734659206) (lf 6443040820) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 57730333745161) (lf 1130494775330652172) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835801273) (lf 7231862355198526914592) (lf 136904835801273) (lf 136904835801273)) (lf 16643981336)) (node (node (lf 15235080355) (lf 9371972910223507357750) (lf 15235080355) (lf 15235080355)) (node (lf 48933972287513) (lf 1130531061228175402) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260711) (lf 7969786166841337839658) (lf 3260711) (lf 3260711)) (lf 128654404042796)) (node (node (lf 12953460909) (lf 8412697187890150195264) (lf 12953460909) (lf 12953460909)) (node (lf 59930430971973) (lf 7969714090555602108424) (lf 59930430971973) (lf 59930430971973)) (lf 3457383) (lf 139652204838996))) (node (node (node (lf 1368199) (lf 981879282807259180) (lf 1368199) (lf 1368199)) (node (lf 869299194036617376) (lf 1053962166686449754) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 811059) (lf 8560036929110215540756) (lf 811059) (lf 811059)) (lf 1116987274916986924)) (node (node (lf 1269787) (lf 136347495612468) (lf 1269787) (lf 1269787)) (node (lf 5839167571) (lf 1130522263792844822) (lf 5839167571) (lf 5839167571)) (node (lf 893021) (lf 8191246169420499304480) (lf 893021) (lf 893021)) (lf 100060390408216)) (node (node (lf 3691307043) (lf 125351037042746) (lf 3691307043) (lf 3691307043)) (node (lf 52232909840411) (lf 138003608961118) (lf 52232909840411) (lf 52232909840411)) (node (lf 3506491) (lf 8191327243009885143088) (lf 3506491) (lf 3506491)) (lf 12214288438)) (node (node (lf 11437512784544503578646) (lf 981901273039798344) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 57731273252903) (lf 7453250292487068925960) (lf 57731273252903) (lf 57731273252903)) (lf 3473785) (lf 15704342624))) (node (node (node (lf 147337511018500) (lf 9371972904725949218860) (lf 147337511018500) (lf 147337511018500)) (node (lf 46734143692867) (lf 1117021358502264928) (lf 46734143692867) (lf 46734143692867)) (node (lf 1859763) (lf 8560262109091584475156) (lf 1859763) (lf 1859763)) (lf 116557292929096)) (node (node (lf 12684796045) (lf 1117021358502264884) (lf 12684796045) (lf 12684796045)) (node (lf 102762974726246480931749908) (lf 1130514567882424352) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1148555359906676926) (lf 999900283352629284) (lf 1148555359906676926) (lf 1148555359906676926)) (lf 136347495497752)) (node (node (lf 26941055131661) (lf 1053962166686400570) (lf 26941055131661) (lf 26941055131661)) (node (lf 69825364451415) (lf 1103509466550960216) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457353) (lf 1044943977549987910) (lf 3457353) (lf 3457353)) (lf 786490)) (node (node (lf 9076653868811560468630) (lf 1144034160575987784) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076870067985174806694) (lf 7969876220142187741192) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506559) (lf 94563771777068)))) (node (node (node (node (lf 1204363) (lf 1116987273641410604) (lf 1204363) (lf 1204363)) (node (lf 4362592311) (lf 8486484175180238897236) (lf 4362592311) (lf 4362592311)) (node (lf 1126030764498567338) (lf 7969732107153134878732) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 12886007872)) (node (node (lf 46732801155093) (lf 954868679756480564) (lf 46732801155093) (lf 46732801155093)) (node (lf 126457193447558) (lf 1103489669972656136) (lf 126457193447558) (lf 126457193447558)) (node (lf 7986667575) (lf 7305793441184017317910) (lf 7986667575) (lf 7986667575)) (lf 426008)) (node (node (lf 158336117121048) (lf 8412670160794827784246) (lf 158336117121048) (lf 158336117121048)) (node (lf 66526426882133) (lf 1130531060959739942) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211543) (lf 999900283486847014) (lf 3211543) (lf 3211543)) (lf 1144050653250650136)) (node (node (lf 401451) (lf 1144019866924679232) (lf 401451) (lf 401451)) (node (lf 15504023779) (lf 828744803935240200) (lf 15504023779) (lf 15504023779)) (node (lf 3375457) (lf 8781695123058330501190) (lf 3375457) (lf 3375457)) (lf 15301640264))) (node (node (node (lf 10000343173) (lf 1026915279751938092) (lf 10000343173) (lf 10000343173)) (node (lf 175926222913568) (lf 1053962166686400598) (lf 175926222913568) (lf 175926222913568)) (node (lf 16040927409) (lf 7969669061156398088212) (lf 16040927409) (lf 16040927409)) (lf 15704612970)) (node (node (lf 819742003734659206) (lf 139646433034292) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1663051) (lf 1130491477332590612) (lf 1663051) (lf 1663051)) (node (lf 1121530463204868280) (lf 828753601639006240) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 94563771711512)) (node (node (lf 1351717) (lf 105558888153146) (lf 1351717) (lf 1351717)) (node (lf 66526963769369) (lf 1130512369932877872) (lf 66526963769369) (lf 66526963769369)) (node (lf 3391797) (lf 999900283755282474) (lf 3391797) (lf 3391797)) (lf 475188)) (node (node (lf 3959857203) (lf 1035933474257371200) (lf 3959857203) (lf 3959857203)) (node (lf 107598678076773038304280612) (lf 7231862342004387381256) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457387) (lf 15435874390))) (node (node (node (lf 1188989885655097348) (lf 1144008871808516140) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 5033730115) (lf 8634103167064992415834) (lf 5033730115) (lf 5033730115)) (node (lf 2056437) (lf 7305703368091958116372) (lf 2056437) (lf 2056437)) (lf 9328721972)) (node (node (lf 14698143899) (lf 1035947767908483124) (lf 14698143899) (lf 14698143899)) (node (lf 14295916739) (lf 1130494776270176282) (lf 14295916739) (lf 14295916739)) (node (lf 16779215036) (lf 8781623044573571514400) (lf 16779215036) (lf 16779215036)) (lf 5771837464)) (node (node (lf 100066766635142) (lf 116554675683386) (lf 100066766635142) (lf 100066766635142)) (node (lf 122610245066907) (lf 1130514569895690302) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408193) (lf 891817192172601406) (lf 3408193) (lf 3408193)) (lf 119858981978166)) (node (node (lf 105015777091751) (lf 1117009263874179144) (lf 105015777091751) (lf 105015777091751)) (node (lf 108203214782563847118798886) (lf 8560081958509419560968) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3219847) (lf 128658162139236))) (node (node (node (lf 1417357) (lf 9150638997438796218412) (lf 1417357) (lf 1417357)) (node (lf 97926681115941660810297348) (lf 9371999957110039068772) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 958565) (lf 828750302432985110) (lf 958565) (lf 958565)) (lf 9328918600)) (node (node (lf 103364428988556) (lf 100061329965110) (lf 103364428988556) (lf 103364428988556)) (node (lf 117112149942421) (lf 1103475378200330276) (lf 117112149942421) (lf 117112149942421)) (node (lf 3449251) (lf 7969903257133114802212) (lf 3449251) (lf 3449251)) (lf 1117009263874179096)) (node (node (lf 26941055082509) (lf 126450683084858) (lf 26941055082509) (lf 26941055082509)) (node (lf 139652943790238) (lf 7969624018563054534664) (lf 139652943790238) (lf 139652943790238)) (node (lf 3244363) (lf 999917876880851032) (lf 3244363) (lf 3244363)) (lf 16643981370)) (node (node (lf 136352328261814) (lf 139646433230920) (lf 136352328261814) (lf 136352328261814)) (node (lf 66527500755017) (lf 7453376393276635529224) (lf 66527500755017) (lf 66527500755017)) (lf 9060286488) (lf 1035922479140732972))))) (node (node (node (node (node (lf 286725) (lf 8043600165833586163756) (lf 286725) (lf 286725)) (node (lf 11585104751532957909034) (lf 1117019159478976584) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136355080093924) (lf 8191327221019652587528) (lf 136355080093924) (lf 136355080093924)) (lf 9328918552)) (node (node (lf 1543675923) (lf 1026920777309929524) (lf 1543675923) (lf 1543675923)) (node (lf 14295801989) (lf 1103464381204840456) (lf 14295801989) (lf 14295801989)) (node (lf 2007253) (lf 8560027923010472411158) (lf 2007253) (lf 2007253)) (lf 139647037456456)) (node (node (lf 14966595743) (lf 864791189785149494) (lf 14966595743) (lf 14966595743)) (node (lf 1098997070629994644) (lf 1103500666968145956) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3227913) (lf 8781695104366632828964) (lf 3227913) (lf 3227913)) (lf 136347495612440)) (node (node (lf 103915728511147) (lf 1053967664244621370) (lf 103915728511147) (lf 103915728511147)) (node (lf 53332690018337) (lf 828743704423596040) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490133) (lf 8191246185913173721150) (lf 3490133) (lf 3490133)) (lf 119859653066816))) (node (node (node (lf 1597603) (lf 8043645201829859950636) (lf 1597603) (lf 1597603)) (node (lf 140200686117023) (lf 1117009263874277460) (lf 140200686117023) (lf 140200686117023)) (node (lf 7315693613) (lf 8560054939110678544396) (lf 7315693613) (lf 7315693613)) (lf 14228217940)) (node (node (lf 1237015) (lf 1035933474257109044) (lf 1237015) (lf 1237015)) (node (lf 40136939708425) (lf 1103500665089097736) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114783927) (lf 8191327228716233981974) (lf 17114783927) (lf 17114783927)) (lf 14227767320)) (node (node (lf 2886000675) (lf 8412697182392592056374) (lf 2886000675) (lf 2886000675)) (node (lf 66526426882121) (lf 1130507971483648042) (lf 66526426882121) (lf 66526426882121)) (node (lf 3424537) (lf 7969885243834116915238) (lf 3424537) (lf 3424537)) (lf 11543314476)) (node (node (lf 516139) (lf 9150539929242110165056) (lf 516139) (lf 516139)) (node (lf 15504007363) (lf 7969669054559328321544) (lf 15504007363) (lf 15504007363)) (lf 3539297) (lf 14227783764))) (node (node (node (lf 13221601413) (lf 954857684774584364) (lf 13221601413) (lf 13221601413)) (node (lf 106115557171377) (lf 136347495694422) (lf 106115557171377) (lf 106115557171377)) (node (lf 974947) (lf 8560009907512451268628) (lf 974947) (lf 974947)) (lf 94567328710700)) (node (node (lf 48930482233367) (lf 1035944469373550644) (lf 48930482233367) (lf 48930482233367)) (node (lf 15772377291) (lf 1130491477466808342) (lf 15772377291) (lf 15772377291)) (node (lf 1007675) (lf 882806692772347936) (lf 1007675) (lf 1007675)) (lf 3892740120)) (node (node (lf 94569074278532) (lf 1053947873035026490) (lf 94569074278532) (lf 94569074278532)) (node (lf 16644776148) (lf 138001461477438) (lf 16644776148) (lf 16644776148)) (node (lf 3359031) (lf 8781623050071129653290) (lf 3359031) (lf 3359031)) (lf 14630469684)) (node (node (lf 1387172460461703188) (lf 8634103152771341254720) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1099005867797004484) (lf 7231871349203642138632) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3424627) (lf 125358956118106))) (node (node (node (lf 9195012228) (lf 9150566939844758159404) (lf 9195012228) (lf 9195012228)) (node (lf 15235326147) (lf 9372063002007264231514) (lf 15235326147) (lf 15235326147)) (node (lf 2023651) (lf 8560172037099036901396) (lf 2023651) (lf 2023651)) (lf 136348770959412)) (node (node (lf 12684894363) (lf 126450683084852) (lf 12684894363) (lf 12684894363)) (node (lf 1744981) (lf 1130514567479771162) (lf 1744981) (lf 1744981)) (node (lf 14093884496544902398014) (lf 7969759141945038684196) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 1116998268757737496)) (node (node (lf 129204227498147) (lf 6443155514) (lf 129204227498147) (lf 129204227498147)) (node (lf 6510321755) (lf 1103500669115629636) (lf 6510321755) (lf 6510321755)) (node (lf 3195205) (lf 909834889216999492) (lf 3195205) (lf 3195205)) (lf 136351656640566)) (node (node (lf 105015642841239) (lf 126450683002952) (lf 105015642841239) (lf 105015642841239)) (node (lf 135805726941351) (lf 972878683709308936) (lf 135805726941351) (lf 135805726941351)) (lf 3473789) (lf 139653412798566)))) (node (node (node (node (lf 1138821) (lf 94562832302124) (lf 1138821) (lf 1138821)) (node (lf 12953559213) (lf 1144050653250650184) (lf 12953559213) (lf 12953559213)) (node (lf 109412288176133265261609034) (lf 8781695088973470040072) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 11543863340)) (node (node (lf 10403094675) (lf 119852807700532) (lf 10403094675) (lf 10403094675)) (node (lf 1630279) (lf 1130493675550572552) (lf 1630279) (lf 1630279)) (node (lf 8121147479) (lf 7453250300183650320406) (lf 8121147479) (lf 8121147479)) (lf 126452897726550)) (node (node (lf 12819095703) (lf 100061330079798) (lf 12819095703) (lf 12819095703)) (node (lf 52232641372183) (lf 138001058676774) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 7453277330577507614758) (lf 3195149) (lf 3195149)) (lf 125351037239320)) (node (node (lf 97318390243469) (lf 1144042956669141050) (lf 97318390243469) (lf 97318390243469)) (node (lf 1585320401457348640) (lf 7969660047360073564168) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3490135) (lf 8560181070686570725444) (lf 3490135) (lf 3490135)) (lf 128655746220096))) (node (node (node (lf 2483101701) (lf 8633941012189639344172) (lf 2483101701) (lf 2483101701)) (node (lf 139650863194270) (lf 9150611997831264501844) (lf 139650863194270) (lf 139650863194270)) (node (lf 8523735143) (lf 972878683977744396) (lf 8523735143) (lf 8523735143)) (lf 14630871130)) (node (node (lf 1252047979033067543) (lf 116553870278708) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 57730333745221) (lf 1130531058946473992) (lf 57730333745221) (lf 57730333745221)) (node (lf 1693419988264583272) (lf 7453250302382673575962) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 15301640216)) (node (node (lf 15235063971) (lf 1144014369366736950) (lf 15235063971) (lf 15235063971)) (node (lf 66526963769429) (lf 1130514568553513002) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211553) (lf 8781623047872106397734) (lf 3211553) (lf 3211553)) (lf 11543511084)) (node (node (lf 909375) (lf 1116998268757917760) (lf 909375) (lf 909375)) (node (lf 1876069) (lf 828750301493461000) (lf 1876069) (lf 1876069)) (lf 3457381) (lf 126458065109076))) (node (node (node (lf 7231862348606289805445) (lf 8634031084182186917932) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 869299194305118384) (lf 1144050653250650198) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1007699) (lf 7231871355800711905300) (lf 1007699) (lf 1007699)) (lf 1053936879865249836)) (node (node (lf 48929945329673) (lf 6443155508) (lf 48929945329673) (lf 48929945329673)) (node (lf 1613965) (lf 138001058545686) (lf 1613965) (lf 1613965)) (node (lf 1007725) (lf 7305793446681575456800) (lf 1007725) (lf 1007725)) (lf 6442876952)) (node (node (lf 1026915284114751620) (lf 5771952186) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1794139) (lf 134704671424600) (lf 1794139) (lf 1794139)) (node (lf 3391803) (lf 8560172052492199690288) (lf 3391803) (lf 3391803)) (lf 15704342580)) (node (node (lf 30239992635415) (lf 9150639008433912496192) (lf 30239992635415) (lf 30239992635415)) (node (lf 1892455) (lf 8560036922513145774088) (lf 1892455) (lf 1892455)) (lf 3408249) (lf 139652607492186))) (node (node (node (lf 1400971) (lf 8486529189186280128556) (lf 1400971) (lf 1400971)) (node (lf 14161633475) (lf 1144039658134208608) (lf 14161633475) (lf 14161633475)) (node (lf 2056403) (lf 8560181044298291658772) (lf 2056403) (lf 2056403)) (lf 136348770959418)) (node (node (lf 10805747853) (lf 1144039658134208564) (lf 10805747853) (lf 10805747853)) (node (lf 102762974726248130400632900) (lf 1130496975696117792) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1148555360443678942) (lf 882806693040783396) (lf 1148555360443678942) (lf 1148555360443678942)) (lf 6443040792)) (node (node (lf 128654337392778) (lf 139646433148986) (lf 128654337392778) (lf 128654337392778)) (node (lf 53332690034775) (lf 1103500669518282826) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260743) (lf 909835988728627270) (lf 3260743) (lf 3260743)) (lf 14227767354)) (node (node (lf 9076653869361651925142) (lf 119853210615880) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8781695141208057757862) (lf 7969849198544423469064) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3383707) (lf 94561892728876)))) (node (node (node (node (lf 1204359) (lf 1026915279751823404) (lf 1204359) (lf 1204359)) (node (lf 35738356244535) (lf 1117009263874195540) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407411765419) (lf 8559964867118130970636) (lf 131407411765419) (lf 131407411765419)) (lf 12214951990)) (node (node (lf 14161240211) (lf 128649974464564) (lf 14161240211) (lf 14161240211)) (node (lf 1468229559387750471) (lf 134702523547656) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 8523800631) (lf 972878684648833046) (lf 8523800631) (lf 8523800631)) (lf 125353654517856)) (node (node (lf 1318945) (lf 1116992771199664182) (lf 1318945) (lf 1318945)) (node (lf 1777753) (lf 1103492970520854566) (lf 1777753) (lf 1777753)) (node (lf 3227925) (lf 891813892429758502) (lf 3227925) (lf 3227925)) (lf 1035953265466703896)) (node (node (lf 846773498580123788) (lf 105559559307328) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6913040483) (lf 6124994647185017716744) (lf 6913040483) (lf 6913040483)) (node (lf 3440987) (lf 8191327255104513048646) (lf 3440987) (lf 3440987)) (lf 704584))) (node (node (node (lf 2483200005) (lf 94563771940908) (lf 2483200005) (lf 2483200005)) (node (lf 35738356162593) (lf 9150639019429028773972) (lf 35738356162593) (lf 35738356162593)) (node (lf 140203773485287) (lf 8781623033578455236620) (lf 140203773485287) (lf 140203773485287)) (lf 15301959780)) (node (node (lf 86871553228934) (lf 125351037042740) (lf 86871553228934) (lf 86871553228934)) (node (lf 12101532535098123534404) (lf 1130507969470382092) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1121531563521933528) (lf 7305649331493499338784) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 17046683672)) (node (node (lf 12013887651) (lf 9372062982216054931510) (lf 12013887651) (lf 12013887651)) (node (lf 66526426865689) (lf 1130534359763107882) (lf 66526426865689) (lf 66526426865689)) (node (lf 3309863) (lf 8560081977201117233194) (lf 3309863) (lf 3309863)) (lf 136350985551916)) (node (node (lf 12886352044) (lf 9150566950839874437184) (lf 12886352044) (lf 12886352044)) (node (lf 59930430971941) (lf 8191075019440519381000) (lf 59930430971941) (lf 59930430971941)) (lf 3359083) (lf 14630469718))) (node (node (node (lf 1630343) (lf 94564443144236) (lf 1630343) (lf 1630343)) (node (lf 869298094524989600) (lf 1117012562409160794) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 679987) (lf 8781397857995132813332) (lf 679987) (lf 679987)) (lf 1144008872681259052)) (node (node (lf 155035032051730) (lf 139646433148980) (lf 155035032051730) (lf 155035032051730)) (node (lf 6107603027) (lf 1130534358420930582) (lf 6107603027) (lf 6107603027)) (node (lf 1711434936395595868) (lf 8560181050895361425440) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 100062001020952)) (node (node (lf 6912663591) (lf 136347495497786) (lf 6912663591) (lf 6912663591)) (node (lf 104576584825608357357961290) (lf 134705745166440) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3522875) (lf 8560262124484747264048) (lf 3522875) (lf 3522875)) (lf 105565330604086)) (node (node (lf 105015777091763) (lf 116554675683400) (lf 105015777091763) (lf 105015777091763)) (node (lf 56631493189671) (lf 828759097586614280) (lf 56631493189671) (lf 56631493189671)) (lf 3506553) (lf 16643981408))) (node (node (node (lf 17985282052) (lf 8634112148975479734316) (lf 17985282052) (lf 17985282052)) (node (lf 55531042054213) (lf 1144050653250650208) (lf 55531042054213) (lf 55531042054213)) (node (lf 1728691) (lf 8781695095570539806740) (lf 1728691) (lf 1728691)) (lf 116557561364552)) (node (node (lf 87971266199692) (lf 1144042956669141044) (lf 87971266199692) (lf 87971266199692)) (node (lf 102762974726248130400518164) (lf 1130522264463933472) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3162371) (lf 7969849213937586257956) (lf 3162371) (lf 3162371)) (lf 139646433034264)) (node (node (lf 59926672416811) (lf 1117012562409111610) (lf 59926672416811) (lf 59926672416811)) (node (lf 140202699612319) (lf 1130534363252768862) (lf 140202699612319) (lf 140202699612319)) (node (lf 3490121) (lf 1071965575314260038) (lf 3490121) (lf 3490121)) (lf 15301640250)) (node (node (lf 136902151184567) (lf 125351037239368) (lf 136902151184567) (lf 136902151184567)) (node (lf 1908841) (lf 8191237149027105013768) (lf 1908841) (lf 1908841)) (lf 3539327) (lf 981879282806980652)))) (node (node (node (node (lf 1335435) (lf 1144008871808286764) (lf 1335435) (lf 1335435)) (node (lf 69823350956087) (lf 9150566961834990714964) (lf 69823350956087) (lf 69823350956087)) (node (lf 1126029114627145898) (lf 8560027917512914272268) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 12886040640)) (node (node (lf 10182981044251920580612) (lf 105558888153140) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 15436669062) (lf 1130511267736879112) (lf 15436669062) (lf 15436669062)) (node (lf 17114800375) (lf 8560172038198548529174) (lf 17114800375) (lf 17114800375)) (lf 12214255640)) (node (node (lf 1297089473536073752) (lf 9150539923744552026166) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 48934106603545) (lf 1130534359494672422) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227927) (lf 1044936279760633894) (lf 3227927) (lf 3227927)) (lf 11543150636)) (node (node (lf 401447) (lf 8043735284817523802176) (lf 401447) (lf 401447)) (node (lf 15772459235) (lf 7010438362724686807048) (lf 15772459235) (lf 15772459235)) (node (lf 3408225) (lf 8560289168072744091736) (lf 3408225) (lf 3408225)) (lf 15435874376))) (node (node (node (lf 11074084997) (lf 1035922479140896812) (lf 11074084997) (lf 11074084997)) (node (lf 106115691421873) (lf 1117012562409111638) (lf 106115691421873) (lf 106115691421873)) (node (lf 1958065) (lf 8559964871516177481748) (lf 1958065) (lf 1958065)) (lf 16644104312)) (node (node (lf 18143619768341) (lf 116554004594740) (lf 18143619768341) (lf 18143619768341)) (node (lf 181425458995266) (lf 1130494775867523092) (lf 181425458995266) (lf 181425458995266)) (node (lf 2056315) (lf 7305658338692754096160) (lf 2056315) (lf 2056315)) (lf 981879282806915096)) (node (node (lf 29140078338053) (lf 981890277923356730) (lf 29140078338053) (lf 29140078338053)) (node (lf 66526426767385) (lf 1130514568956166192) (lf 66526426767385) (lf 66526426767385)) (node (lf 3424565) (lf 7453340383171314171946) (lf 3424565) (lf 3424565)) (lf 12885426228)) (node (node (lf 3959873587) (lf 1053947873035288640) (lf 3959873587) (lf 3959873587)) (node (lf 107598678076771388835266596) (lf 7305649318299359805448) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3285391) (lf 15704342614))) (node (node (node (lf 145140366778372) (lf 981879283209945132) (lf 145140366778372) (lf 145140366778372)) (node (lf 5033746499) (lf 9371972930014716657754) (lf 5033746499) (lf 5033746499)) (node (lf 2007267) (lf 8560081965106489327636) (lf 2007267) (lf 2007267)) (lf 119856096297012)) (node (node (lf 14698111123) (lf 1053962166686400564) (lf 14698111123) (lf 14698111123)) (node (lf 14295916691) (lf 1130496975293464602) (lf 14295916691) (lf 14295916691)) (node (lf 2089087) (lf 8560289137286418513952) (lf 2089087) (lf 2089087)) (lf 6442926104)) (node (node (lf 126455045701766) (lf 1026937269984591930) (lf 126455045701766) (lf 126455045701766)) (node (lf 1126021967331868874) (lf 1130525565012131902) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3440961) (lf 972881985465417790) (lf 3440961) (lf 3440961)) (lf 12214599734)) (node (node (lf 105015777091735) (lf 1144030862041055304) (lf 105015777091735) (lf 105015777091735)) (node (lf 131407277777095) (lf 855785093397463048) (lf 131407277777095) (lf 131407277777095)) (lf 3375485) (lf 136354743648356))) (node (node (node (lf 1302667) (lf 9371999926323713490988) (lf 1302667) (lf 1302667)) (node (lf 14295802051) (lf 9372063010803357253738) (lf 14295802051) (lf 14295802051)) (node (lf 958549) (lf 7305631311597431685142) (lf 958549) (lf 958549)) (lf 125353654517832)) (node (node (lf 103364831641740) (lf 981884780365168694) (lf 103364831641740) (lf 103364831641740)) (node (lf 119311307415701) (lf 1130496975964553252) (lf 119311307415701) (lf 119311307415701)) (node (lf 3547567) (lf 8191327236412815376420) (lf 3547567) (lf 3547567)) (lf 1144030862041055256)) (node (node (lf 59926672416805) (lf 128649974775866) (lf 59926672416805) (lf 59926672416805)) (node (lf 17047478430) (lf 5534689829625983565832) (lf 17047478430) (lf 17047478430)) (node (lf 3375445) (lf 1044953873154637912) (lf 3375445) (lf 3375445)) (lf 17046683706)) (node (node (lf 16644513974) (lf 1035953265466703944) (lf 16644513974) (lf 16644513974)) (node (lf 66527500738633) (lf 7969885227341442498568) (lf 66527500738633) (lf 66527500738633)) (lf 9328721944) (lf 1053936877918650412))))) (node (node (node (node (node (lf 548883) (lf 8412535047308448284716) (lf 548883) (lf 548883)) (node (lf 11585104751532957909018) (lf 1144040757645852744) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925227) (lf 8560262102494514708488) (lf 1925227) (lf 1925227)) (lf 126452897726488)) (node (node (lf 1812111379) (lf 4832313396) (lf 1812111379) (lf 1812111379)) (node (lf 15369543813) (lf 1130485978969063432) (lf 15369543813) (lf 15369543813)) (node (lf 2023543) (lf 828753600967917590) (lf 2023543) (lf 2023543)) (lf 119855827861590)) (node (node (lf 10671579287) (lf 8043645207327418089526) (lf 10671579287) (lf 10671579287)) (node (lf 52232775721031) (lf 1130496976098770982) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260681) (lf 828755801064947750) (lf 3260681) (lf 3260681)) (lf 139646433148952)) (node (node (lf 97318390292621) (lf 1144039658134208570) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332555800609) (lf 7010429355525432049672) (lf 53332555800609) (lf 53332555800609)) (node (lf 3539285) (lf 8191327250706466537534) (lf 3539285) (lf 3539285)) (lf 12885688384))) (node (node (node (lf 7158066364012550996100) (lf 864785692898099244) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 140200551833759) (lf 1144030862041153620) (lf 140200551833759) (lf 140200551833759)) (node (lf 1957999) (lf 7969786150348663422988) (lf 1957999) (lf 1957999)) (lf 1106006)) (node (node (lf 47832447000599) (lf 1053947873035026484) (lf 47832447000599) (lf 47832447000599)) (node (lf 57730333745223) (lf 1130522262853320712) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781943) (lf 8560262110191096102934) (lf 16577781943) (lf 16577781943)) (lf 704536)) (node (node (lf 11208532131) (lf 9371927874227233570870) (lf 11208532131) (lf 11208532131)) (node (lf 48934106505241) (lf 1130511270018580522) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162395) (lf 8560181054193896308774) (lf 3162395) (lf 3162395)) (lf 116559775957036)) (node (node (lf 909355) (lf 9371900858127027437632) (lf 909355) (lf 909355)) (node (lf 15504007331) (lf 8191029983444245594120) (lf 15504007331) (lf 15504007331)) (lf 3375461) (lf 119860995244116))) (node (node (node (lf 11074183301) (lf 8043735273822407524396) (lf 11074183301) (lf 11074183301)) (node (lf 106115557171361) (lf 139646433230934) (lf 106115557171361) (lf 106115557171361)) (node (lf 974931) (lf 6272640663966070390804) (lf 974931) (lf 974931)) (lf 981879286095626284)) (node (node (lf 48929945346057) (lf 1117009263874179124) (lf 48929945346057) (lf 48929945346057)) (node (lf 1053962173196812426) (lf 1130494776001740822) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2089211) (lf 891813892027105312) (lf 2089211) (lf 2089211)) (lf 4832264216)) (node (node (lf 125355869642914) (lf 1116998268757737530) (lf 125355869642914) (lf 125355869642914)) (node (lf 16644776148) (lf 134703329247300) (lf 16644776148) (lf 16644776148)) (node (lf 3424567) (lf 855785096081817648) (lf 3424567) (lf 3424567)) (lf 786484)) (node (node (lf 11363716796102272647188) (lf 9371972915721065496640) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1099005867797004452) (lf 7305658325498614562824) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3506547) (lf 126458467762266))) (node (node (node (lf 1122438) (lf 1026915279752134700) (lf 1122438) (lf 1122438)) (node (lf 13624729795) (lf 1035953265466703968) (lf 13624729795) (lf 13624729795)) (node (lf 2023635) (lf 8781532965983954173972) (lf 2023635) (lf 2023635)) (lf 139647305891892)) (node (node (lf 10403094669) (lf 136347495694388) (lf 10403094669) (lf 10403094669)) (node (lf 51132995625029) (lf 1130525562596212762) (lf 51132995625029) (lf 51132995625029)) (node (lf 14093884496544365527102) (lf 8560054952304818077732) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 116553870278680)) (node (node (lf 94569476931722) (lf 125351037157434) (lf 94569476931722) (lf 94569476931722)) (node (lf 6241869909) (lf 1103509465208782916) (lf 6241869909) (lf 6241869909)) (node (lf 3342661) (lf 972885284000301124) (lf 3342661) (lf 3342661)) (lf 139650191573046)) (node (node (lf 105015642742935) (lf 128649974693960) (lf 105015642742935) (lf 105015642742935)) (node (lf 131407143297191) (lf 999900281473581064) (lf 131407143297191) (lf 131407143297191)) (lf 3506557) (lf 136355146301546)))) (node (node (node (node (lf 1204357) (lf 94563771826220) (lf 1204357) (lf 1204357)) (node (lf 1581245) (lf 981901273039814740) (lf 1581245) (lf 1581245)) (node (lf 109412288176133265261609002) (lf 6124985642184786214924) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 1105972)) (node (node (lf 10403111059) (lf 6442926132) (lf 10403111059) (lf 10403111059)) (node (lf 56630687899719) (lf 1130494775062216712) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121147447) (lf 7231916392896497319958) (lf 8121147447) (lf 8121147447)) (lf 136348502523990)) (node (node (lf 14966579351) (lf 981884780365283382) (lf 14966579351) (lf 14966579351)) (node (lf 103367511432038939215151174) (lf 1130507971215212582) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244301) (lf 7969786164642314584102) (lf 3244301) (lf 3244301)) (lf 128649974775832)) (node (node (lf 103915460010125) (lf 1144050653250650170) (lf 103915460010125) (lf 103915460010125)) (node (lf 1585320401457315872) (lf 8191020976244990836744) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178841) (lf 8191327254005001420868) (lf 3178841) (lf 3178841)) (lf 136352327729216))) (node (node (node (lf 4630585349) (lf 9150449846254446313516) (lf 4630585349) (lf 4630585349)) (node (lf 1144019871287656606) (lf 9371972926716181774420) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16040943847) (lf 7969885229540465754124) (lf 16040943847) (lf 16040943847)) (lf 1106016)) (node (node (lf 1252047979033059346) (lf 5771952180) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 48933166948361) (lf 1130534357481406472) (lf 48933166948361) (lf 48933166948361)) (node (lf 1693419988264583256) (lf 882806692369694746) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 15435874328)) (node (node (lf 11476983971) (lf 8486529194683838267446) (lf 11476983971) (lf 11476983971)) (node (lf 53332287332377) (lf 1130525563669954602) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244321) (lf 8781650069469870669862) (lf 3244321) (lf 3244321)) (lf 125355869110316)) (node (node (lf 1450033) (lf 1144019866924793920) (lf 1450033) (lf 1450033)) (node (lf 57731139264549) (lf 7231844327605877866504) (lf 57731139264549) (lf 57731139264549)) (lf 3539301) (lf 128657088397396))) (node (node (node (lf 1122439) (lf 9150539918246993887276) (lf 1122439) (lf 1122439)) (node (lf 869299194305118368) (lf 1026940568519573594) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1007667) (lf 7305658332095684329492) (lf 1007667) (lf 1007667)) (lf 1053936880133685292)) (node (node (lf 48930482233353) (lf 125351037157428) (lf 48930482233353) (lf 48930482233353)) (node (lf 13557596300) (lf 1130507970141470742) (lf 13557596300) (lf 13557596300)) (node (lf 1007709) (lf 8560172043696106668064) (lf 1007709) (lf 1007709)) (lf 125351036878872)) (node (node (lf 125355869642884) (lf 119852807815226) (lf 125355869642884) (lf 125355869642884)) (node (lf 52233044189259) (lf 118759604838488) (lf 52233044189259) (lf 52233044189259)) (node (lf 3440955) (lf 7969885249331675054128) (lf 3440955) (lf 3440955)) (lf 16643981364)) (node (node (lf 34638307581975) (lf 9372062987713613070400) (lf 34638307581975) (lf 34638307581975)) (node (lf 61029942616135) (lf 6494019600652427411464) (lf 61029942616135) (lf 61029942616135)) (lf 3424633) (lf 15301640288))) (node (node (node (lf 1663115) (lf 8634103141776224976940) (lf 1663115) (lf 1663115)) (node (lf 15235375299) (lf 1053968763756265568) (lf 15235375299) (lf 15235375299)) (node (lf 2056371) (lf 8781541973183208931348) (lf 2056371) (lf 2056371)) (lf 105562176553024)) (node (node (lf 12684894357) (lf 1117019159478976564) (lf 12684894357) (lf 12684894357)) (node (lf 102762974726248130400632852) (lf 1130500274231050272) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1148555360443678910) (lf 891813892295540772) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 125351037042712)) (node (node (lf 1417261) (lf 119853210615866) (lf 1417261) (lf 1417261)) (node (lf 69825498701915) (lf 1130534361910591562) (lf 69825498701915) (lf 69825498701915)) (node (lf 3342663) (lf 972886383511928902) (lf 3342663) (lf 3342663)) (lf 704570)) (node (node (lf 9076626847213796245654) (lf 1026940568519524424) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076843046387410583718) (lf 8191210127429340741640) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408255) (lf 864785690750517292)))) (node (node (node (node (lf 1335431) (lf 1035922479140782124) (lf 1335431) (lf 1335431)) (node (lf 4362592315) (lf 981901273442500692) (lf 4362592315) (lf 4362592315)) (node (lf 1126030764498763978) (lf 8781325796003048243212) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 1105978)) (node (node (lf 7748434236364146507923) (lf 136347495383092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1468229559387742274) (lf 138001058430984) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 7986798679) (lf 999900282413105174) (lf 7986798679) (lf 7986798679)) (lf 1117018060974129252)) (node (node (lf 53330676293657) (lf 1144014369366540342) (lf 53330676293657) (lf 53330676293657)) (node (lf 53332287348821) (lf 1130514568285077542) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326229) (lf 909828290939273254) (lf 3326229) (lf 3326229)) (lf 1053967664244621336)) (node (node (lf 846771849111306380) (lf 1026926274868215872) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7181475939) (lf 6272568599774962565128) (lf 7181475939) (lf 7181475939)) (node (lf 3490139) (lf 8560262136579375169606) (lf 3490139) (lf 3490139)) (lf 14630469704))) (node (node (node (lf 4630683653) (lf 981879282807144492) (lf 4630683653) (lf 4630683653)) (node (lf 175926223028272) (lf 9372062998708729348180) (lf 175926223028272) (lf 175926223028272)) (node (lf 139654017663206) (lf 828744804740546580) (lf 139654017663206) (lf 139654017663206)) (lf 15436144742)) (node (node (lf 100065692762246) (lf 126450682888244) (lf 100065692762246) (lf 100065692762246)) (node (lf 12101460469257547055112) (lf 1130514566540247052) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1121531563521933496) (lf 7969732118148251156512) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 94561490010136)) (node (node (lf 15235113123) (lf 105557948629050) (lf 15235113123) (lf 15235113123)) (node (lf 66526963769417) (lf 138001058758704) (lf 66526963769417) (lf 66526963769417)) (node (lf 3457325) (lf 909828291207708714) (lf 3457325) (lf 3457325)) (lf 139649520484396)) (node (node (lf 1466419) (lf 9371927879724791709760) (lf 1466419) (lf 1466419)) (node (lf 57731139018789) (lf 8560009900915381501960) (lf 57731139018789) (lf 57731139018789)) (lf 3391851) (lf 786518))) (node (node (node (lf 1122313) (lf 1026915279752052780) (lf 1122313) (lf 1122313)) (node (lf 1597507) (lf 1144034160576036954) (lf 1597507) (lf 1597507)) (node (lf 111830139851395718072385586) (lf 7453250299084138692628) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 9328607284)) (node (node (lf 155037179535378) (lf 119853210615860) (lf 155037179535378) (lf 155037179535378)) (node (lf 6107619411) (lf 1130491477735243802) (lf 6107619411) (lf 6107619411)) (node (lf 2056381) (lf 8191327234213792120864) (lf 2056381) (lf 2056381)) (lf 1026920777309929496)) (node (node (lf 1324114369164140578) (lf 139646433034298) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 104576584825608357357961242) (lf 138004682702958) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3350935) (lf 8781623053369664536624) (lf 3350935) (lf 3350935)) (lf 12214403126)) (node (node (lf 101717107957927) (lf 1026937269984591944) (lf 101717107957927) (lf 101717107957927)) (node (lf 61029808136231) (lf 7231916385199915925512) (lf 61029808136231) (lf 61029808136231)) (lf 3539321) (lf 17046683744))) (node (node (node (lf 11610988677) (lf 9150620983040286703660) (lf 11610988677) (lf 11610988677)) (node (lf 11953868501719538221060) (lf 9371981942711529554020) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9224480056518695862450) (lf 6125039690877872898070) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 119856096297032)) (node (node (lf 103364831690900) (lf 1144050653250650164) (lf 103364831690900) (lf 103364831690900)) (node (lf 119311307530437) (lf 1130525562998865952) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195139) (lf 8191246171619522560036) (lf 3195139) (lf 3195139)) (lf 116554004594712)) (node (node (lf 24741897609229) (lf 1144034160575987770) (lf 24741897609229) (lf 24741897609229)) (node (lf 17047478490) (lf 5534653800828964536328) (lf 17047478490) (lf 17047478490)) (node (lf 3162443) (lf 972888582535184458) (lf 3162443) (lf 3162443)) (lf 15435874362)) (node (node (lf 12886417590) (lf 128649974775880) (lf 12886417590) (lf 12886417590)) (node (lf 66527500755045) (lf 8560172030501967134728) (lf 66527500755045) (lf 66527500755045)) (lf 1105944) (lf 94564442865708)))) (node (node (node (node (lf 1597579) (lf 864785691287486508) (lf 1597579) (lf 1597579)) (node (lf 69823216705591) (lf 9371927890719907987540) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224444022773874507946) (lf 828753600296828940) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 1105992)) (node (node (lf 14295408787) (lf 981890277923356724) (lf 14295408787) (lf 14295408787)) (node (lf 126457193447558) (lf 1103490769484300296) (lf 126457193447558) (lf 126457193447558)) (node (lf 16712130791) (lf 7969885235038023893014) (lf 16712130791) (lf 16712130791)) (lf 475160)) (node (node (lf 12953329823) (lf 100062001283126) (lf 12953329823) (lf 12953329823)) (node (lf 53332287348809) (lf 1130500274902138922) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277079) (lf 1071957877524906022) (lf 3277079) (lf 3277079)) (lf 100067101294636)) (node (node (lf 516145) (lf 954868680561950784) (lf 516145) (lf 516145)) (node (lf 15369789635) (lf 7231799291609604079624) (lf 15369789635) (lf 15369789635)) (node (lf 3440993) (lf 8781695132953935151192) (lf 3440993) (lf 3440993)) (lf 15704342600))) (node (node (node (lf 13221568645) (lf 1053936877918814252) (lf 13221568645) (lf 13221568645)) (node (lf 106115691389105) (lf 1144034160575987798) (lf 106115691389105) (lf 106115691389105)) (node (lf 1908913) (lf 828750302298767380) (lf 1908913) (lf 1908913)) (lf 16644137080)) (node (node (lf 13745439023113) (lf 981901273039798324) (lf 13745439023113) (lf 13745439023113)) (node (lf 181426532737090) (lf 1130507970007253012) (lf 181426532737090) (lf 181426532737090)) (node (lf 1040507) (lf 7453232291282698944544) (lf 1040507) (lf 1040507)) (lf 94564442800152)) (node (node (lf 55528894341157) (lf 105559559241786) (lf 55528894341157) (lf 55528894341157)) (node (lf 103971162662587912732344344) (lf 1130525564072607792) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3473717) (lf 8191264189316566958122) (lf 3473717) (lf 3473717)) (lf 589876)) (node (node (lf 12282388643) (lf 1116998268757999680) (lf 12282388643) (lf 12282388643)) (node (lf 107598678076773038304034852) (lf 8191093033839028895752) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3482023) (lf 16643981398))) (node (node (node (lf 1188989885655097348) (lf 8412697176895033917484) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 13356277955) (lf 9150621008329054142554) (lf 13356277955) (lf 13356277955)) (node (lf 2007251) (lf 8781442893991406600212) (lf 2007251) (lf 2007251)) (lf 9328918580)) (node (node (lf 981871590588432522) (lf 1117012562409111604) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14698569923) (lf 1130500273828397082) (lf 14698569923) (lf 14698569923)) (node (lf 69826438225983) (lf 828753601907441700) (lf 69826438225983) (lf 69826438225983)) (lf 125351036928024)) (node (node (lf 126456052375686) (lf 1035944469373550650) (lf 126456052375686) (lf 126456052375686)) (node (lf 1126021967331868826) (lf 1103509464806129726) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3506497) (lf 999903583229689918) (lf 3506497) (lf 3506497)) (lf 125356540198966)) (node (node (lf 101717107859607) (lf 119852807929928) (lf 101717107859607) (lf 101717107859607)) (node (lf 131407277777063) (lf 882806691161735176) (lf 131407277777063) (lf 131407277777063)) (lf 3391869) (lf 139653278580836))) (node (node (node (lf 1302663) (lf 9372062976718496792620) (lf 1302663) (lf 1302663)) (node (lf 15369543875) (lf 1130480481410842632) (lf 15369543875) (lf 15369543875)) (node (lf 958517) (lf 7969714098252183502870) (lf 958517) (lf 958517)) (lf 126452897726536)) (node (node (lf 10805829787) (lf 1026920777309962294) (lf 10805829787) (lf 10805829787)) (node (lf 1098997070630109380) (lf 1130500274499485732) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3383707) (lf 8560262117887677497380) (lf 3383707) (lf 3383707)) (lf 119852807929880)) (node (node (lf 11068532859376786292772) (lf 136347495694394) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 139652943790238) (lf 5682263782215928414216) (lf 139652943790238) (lf 139652943790238)) (node (lf 3391829) (lf 1071975470918910040) (lf 3391829) (lf 3391829)) (lf 12885491776)) (node (node (lf 136352328261814) (lf 1053967664244621384) (lf 136352328261814) (lf 136352328261814)) (node (lf 15638257893) (lf 8191246156226359771144) (lf 15638257893) (lf 15638257893)) (lf 9060401176) (lf 1116987273641361452))))) (node (node (node (node (node (lf 1161964990027153412) (lf 8633895976193365557292) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 11585104751532957843482) (lf 1117021358502264904) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 61030211084363) (lf 8781623031379431981064) (lf 61030211084363) (lf 61030211084363)) (lf 136348502523928)) (node (node (lf 1812127763) (lf 116553870164020) (lf 1812127763) (lf 1812127763)) (node (lf 125908377182341) (lf 1130488177992351752) (lf 125908377182341) (lf 125908377182341)) (node (lf 8523817079) (lf 7231871356900223533078) (lf 8523817079) (lf 8523817079)) (lf 9060483158)) (node (node (lf 12819095707) (lf 8412580088802280210486) (lf 12819095707) (lf 12819095707)) (node (lf 52232775720983) (lf 1130500274633703462) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293449) (lf 7453250308979743342630) (lf 3293449) (lf 3293449)) (lf 119853210615832)) (node (node (lf 103915460059301) (lf 1117019159478976570) (lf 103915460059301) (lf 103915460059301)) (node (lf 1585320401457348696) (lf 7305577260705321746440) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3359063) (lf 8560262132181328658494) (lf 3359063) (lf 3359063)) (lf 125357211287616))) (node (node (node (lf 872488965) (lf 8412580083304722071596) (lf 872488965) (lf 872488965)) (node (lf 105565935550622) (lf 8486529211176512684116) (lf 105565935550622) (lf 105565935550622)) (node (lf 69826438324327) (lf 8560081960708442816524) (lf 69826438324327) (lf 69826438324327)) (lf 1138774)) (node (node (lf 1252030384833749010) (lf 1116998268757737524) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 48933166964745) (lf 1130525561388253192) (lf 48933166964745) (lf 48933166964745)) (node (lf 2039929) (lf 8560289131788860375062) (lf 2039929) (lf 2039929)) (lf 14630469656)) (node (node (lf 11476967587) (lf 1026920777310273590) (lf 11476967587) (lf 11476967587)) (node (lf 66526426882073) (lf 1130512369530224682) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195163) (lf 8781559997477323096102) (lf 3195163) (lf 3195163)) (lf 11543429164)) (node (node (lf 516135) (lf 981890277923536960) (lf 516135) (lf 516135)) (node (lf 15772442819) (lf 8559964864919107715080) (lf 15772442819) (lf 15772442819)) (lf 3391845) (lf 14227865684))) (node (node (node (lf 13221666949) (lf 954857685445673004) (lf 13221666949) (lf 13221666949)) (node (lf 106115557105825) (lf 1053967664244621398) (lf 106115557105825) (lf 106115557105825)) (node (lf 974899) (lf 6494001592850987663380) (lf 974899) (lf 974899)) (lf 1026915282369413164)) (node (node (lf 18143619751945) (lf 1144030862041055284) (lf 18143619751945) (lf 18143619751945)) (node (lf 1663173) (lf 1130496975025029142) (lf 1663173) (lf 1663173)) (node (lf 2056427) (lf 972878685319921696) (lf 2056427) (lf 2056427)) (lf 116553870114840)) (node (node (lf 1026915284114751620) (lf 1144019866924613690) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 2031833) (lf 134703463465030) (lf 2031833) (lf 2031833)) (node (lf 3522871) (lf 972878686393663536) (lf 3522871) (lf 3522871)) (lf 15301640244)) (node (node (lf 1387172460461588500) (lf 9150620994035402981440) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1099004218327990436) (lf 7453232278088559411208) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3252619) (lf 128657491050586))) (node (node (node (lf 1155211) (lf 1035922479141093420) (lf 1155211) (lf 1155211)) (node (lf 14161600707) (lf 1053967664244621408) (lf 14161600707) (lf 14161600707)) (node (lf 2023603) (lf 7969885233938512265236) (lf 2023603) (lf 2023603)) (lf 9060286522)) (node (node (lf 12684845205) (lf 139646433230900) (lf 12684845205) (lf 12684845205)) (node (lf 51132995624981) (lf 1130534358689366042) (lf 51132995624981) (lf 51132995624981)) (node (lf 140204310388959) (lf 7969786163542802956324) (lf 140204310388959) (lf 140204310388959)) (lf 5771952152)) (node (node (lf 128654404575370) (lf 128649974693946) (lf 128654404575370) (lf 128654404575370)) (node (lf 6510321749) (lf 1103500669249847366) (lf 6510321749) (lf 6510321749)) (node (lf 3162439) (lf 999906881764573252) (lf 3162439) (lf 3162439)) (lf 12885426234)) (node (node (lf 7010591510958326464662) (lf 136347495612488) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076870068535266394310) (lf 1044936277747367944) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539325) (lf 139653681234026)))) (node (node (node (node (lf 1335429) (lf 981879282807029804) (lf 1335429) (lf 1335429)) (node (lf 1548461) (lf 116554675699796) (lf 1548461) (lf 1548461)) (node (lf 109412288167125515646877738) (lf 8559955859918876213260) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 1138740)) (node (node (lf 12013723795) (lf 125351036928052) (lf 12013723795) (lf 12013723795)) (node (lf 1468220762355195970) (lf 1130496974085505032) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 8523800679) (lf 882806692101259286) (lf 8523800679) (lf 8523800679)) (lf 136348770959446)) (node (node (lf 14966841503) (lf 100062001168438) (lf 14966841503) (lf 14966841503)) (node (lf 103367511432038939215151126) (lf 1130511269750145062) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260685) (lf 855785095410728998) (lf 3260685) (lf 3260685)) (lf 136347495694360)) (node (node (lf 846773498580123812) (lf 954868679756546112) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1585320401323098144) (lf 8559955857719852957704) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3359067) (lf 8560262135479863541828) (lf 3359067) (lf 3359067)) (lf 139650862661696))) (node (node (node (lf 1409392645) (lf 9371810775139363586092) (lf 1409392645) (lf 1409392645)) (node (lf 139650796011678) (lf 8634112170965712289876) (lf 139650796011678) (lf 139650796011678)) (node (lf 17114718443) (lf 8191327223218675843084) (lf 17114718443) (lf 17114718443)) (lf 1138784)) (node (node (lf 100615985488019) (lf 119852807815220) (lf 100615985488019) (lf 100615985488019)) (node (lf 57729259970569) (lf 1130485979237498892) (lf 57729259970569) (lf 57729259970569)) (node (lf 1693419988130267224) (lf 891813891624452122) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 15704342552)) (node (node (lf 12013854883) (lf 8634103147273783115830) (lf 12013854883) (lf 12013854883)) (node (lf 66526426865737) (lf 1103509463463952426) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277089) (lf 7453277332776530870314) (lf 3277089) (lf 3277089)) (lf 126455380754476)) (node (node (lf 4362477613) (lf 981890278326222912) (lf 4362477613) (lf 4362477613)) (node (lf 55531981545509) (lf 7305631303900850290696) (lf 55531981545509) (lf 55531981545509)) (lf 3359079) (lf 136353669906516))) (node (node (node (lf 1237127) (lf 9371900847131911159852) (lf 1237127) (lf 1237127)) (node (lf 869299194305052832) (lf 1035947767908532314) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 811091) (lf 7453232284685629177876) (lf 811091) (lf 811091)) (lf 1116987274648551468)) (node (node (lf 10330573015638421438472) (lf 128649974693940) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1728595) (lf 1103489670912180246) (lf 1728595) (lf 1728595)) (node (lf 958557) (lf 7969885240535582031904) (lf 958557) (lf 958557)) (lf 136347495333912)) (node (node (lf 1368103) (lf 6443040826) (lf 1368103) (lf 1368103)) (node (lf 52233044189211) (lf 138003206307928) (lf 52233044189211) (lf 52233044189211)) (node (lf 3473723) (lf 8560181059691454447664) (lf 3473723) (lf 3473723)) (lf 17046683700)) (node (node (lf 11437512784544503578662) (lf 116554004594760) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 61029942616103) (lf 7305676339897124077576) (lf 61029942616103) (lf 61029942616103)) (lf 3449251) (lf 15435874400))) (node (node (node (lf 1155085) (lf 9150611975841031946284) (lf 1155085) (lf 1155085)) (node (lf 1613893) (lf 1117019159478976608) (lf 1613893) (lf 1613893)) (node (lf 1859795) (lf 8560199058696801173524) (lf 1859795) (lf 1859795)) (lf 1116998270033264704)) (node (node (lf 12684894349) (lf 1144040757645852724) (lf 12684894349) (lf 12684894349)) (node (lf 102762974708232082422267924) (lf 1130507970812559392) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1148555360443547838) (lf 972878685588357156) (lf 1148555360443547838) (lf 1148555360443547838)) (lf 126450682888216)) (node (node (lf 26941055131685) (lf 1026940568519524410) (lf 26941055131685) (lf 26941055131685)) (node (lf 69825498701911) (lf 1103503968992739416) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424585) (lf 999907981276201030) (lf 3424585) (lf 3424585)) (lf 14630469690)) (node (node (lf 9076653869361651826838) (lf 1117012562409111624) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076870068535266164902) (lf 7305793433487435923464) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3441023) (lf 94562832252972)))) (node (node (node (node (lf 1597575) (lf 1053936877918699564) (lf 1597575) (lf 1597575)) (node (lf 69823350956091) (lf 8412697198885266473044) (lf 69823350956091) (lf 69823350956091)) (node (lf 1126030764498763946) (lf 7305631306099873546252) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 1138746)) (node (node (lf 1220629) (lf 139646432919604) (lf 1220629) (lf 1220629)) (node (lf 13356253318) (lf 1130507969201946632) (lf 13356253318) (lf 13356253318)) (node (lf 7986798647) (lf 7969849206241004863510) (lf 7986798647) (lf 7986798647)) (lf 11543085080)) (node (node (lf 158333969637400) (lf 954863183003811894) (lf 158333969637400) (lf 158333969637400)) (node (lf 48934106603593) (lf 1130525563401519142) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162391) (lf 972878685722574886) (lf 3162391) (lf 3162391)) (lf 1144039658134208536)) (node (node (lf 846773498580074636) (lf 1116998268757803072) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7181492323) (lf 6493929528659879837704) (lf 7181492323) (lf 7181492323)) (node (lf 3318163) (lf 8781623065464292442182) (lf 3318163) (lf 3318163)) (lf 786504))) (node (node (node (lf 9463472261) (lf 94564443029548) (lf 9463472261) (lf 9463472261)) (node (lf 175926223028256) (lf 1026940568519524438) (lf 175926223028256) (lf 175926223028256)) (node (lf 1958121) (lf 7010438369321756573716) (lf 1958121) (lf 1958121)) (lf 15704580202)) (node (node (lf 100066162565254) (lf 136347495497780) (lf 100066162565254) (lf 100066162565254)) (node (lf 12101532535098123517960) (lf 1103500665357533196) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1121531563521802424) (lf 8560027928508030550048) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 94562832187416)) (node (node (lf 8338730055520019054755) (lf 954868679756480570) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 53332287234073) (lf 1130507971886301232) (lf 53332287234073) (lf 53332287234073)) (node (lf 3375413) (lf 972878685991010346) (lf 3375413) (lf 3375413)) (lf 12214255668)) (node (node (lf 3691421747) (lf 1026926274868412480) (lf 3691421747) (lf 3691421747)) (node (lf 107598678076773038304280644) (lf 828752500516749320) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3441003) (lf 15301640278))) (node (node (node (lf 145137145552900) (lf 1116987273641639980) (lf 145137145552900) (lf 145137145552900)) (node (lf 4765294659) (lf 8486529214475047567450) (lf 4765294659) (lf 4765294659)) (node (lf 2023669) (lf 8560054943508725055508) (lf 2023669) (lf 2023669)) (lf 105562444922932)) (node (node (lf 10671579283) (lf 1026940568519524404) (lf 10671579283) (lf 10671579283)) (node (lf 14698586323) (lf 1130493676758532122) (lf 14698586323) (lf 14698586323)) (node (lf 2007229) (lf 8560262115688654241824) (lf 2007229) (lf 2007229)) (lf 4832313368)) (node (node (lf 127005875298467) (lf 981901273039798330) (lf 127005875298467) (lf 127005875298467)) (node (lf 104576584816600607743361050) (lf 1130512370872401982) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3375425) (lf 8781650074967428808752) (lf 3375425) (lf 3375425)) (lf 116560447045686)) (node (node (lf 101717107957911) (lf 1035944469373550664) (lf 101717107957911) (lf 101717107957911)) (node (lf 108203214782563847118798918) (lf 7969786148149640167432) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3187075) (lf 126459138850916))) (node (node (node (lf 1155205) (lf 9371981911925203976236) (lf 1155205) (lf 1155205)) (node (lf 11953940559313576148996) (lf 9150639028225121796196) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 991349) (lf 6493974572352735019030) (lf 991349) (lf 991349)) (lf 9060483144)) (node (node (lf 103364831690892) (lf 100060390441014) (lf 103364831690892) (lf 103364831690892)) (node (lf 119311307530389) (lf 1130534359092019232) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227907) (lf 8560181053094384680996) (lf 3227907) (lf 3227907)) (lf 116554675683352)) (node (node (lf 59926403964965) (lf 125351037239354) (lf 59926403964965) (lf 59926403964965)) (node (lf 14967062686) (lf 7305541231908302716936) (lf 14967062686) (lf 14967062686)) (node (lf 3195211) (lf 999910180299456586) (lf 3195211) (lf 3195211)) (lf 15704342586)) (node (node (lf 136352328261814) (lf 136347495694408) (lf 136352328261814) (lf 136352328261814)) (node (lf 57731273498697) (lf 8781532959386884407304) (lf 57731273498697) (lf 57731273498697)) (lf 1138712) (lf 1026915279751774252)))) (node (node (node (node (lf 1335443) (lf 7822284272944942678060) (lf 1335443) (lf 1335443)) (node (lf 106115691372703) (lf 1026937269984690260) (lf 106115691372703) (lf 106115691372703)) (node (lf 7315742821) (lf 7453250294686092181516) (lf 7315742821) (lf 7315742821)) (lf 1138760)) (node (node (lf 14295408773) (lf 105559559241780) (lf 14295408773) (lf 14295408773)) (node (lf 48933166964805) (lf 1130512367248523272) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712130743) (lf 8191246163922941165590) (lf 16712130743) (lf 16712130743)) (lf 12885426200)) (node (node (lf 12886220958) (lf 1026920777310191670) (lf 12886220958) (lf 12886220958)) (node (lf 66526963769431) (lf 134702523826218) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293463) (lf 7453340380972290916390) (lf 3293463) (lf 3293463)) (lf 11543199788)) (node (node (lf 909361) (lf 8412670166292385923136) (lf 909361) (lf 909361)) (node (lf 15369789603) (lf 7305586267904576503816) (lf 15369789603) (lf 15369789603)) (lf 3490145) (lf 16643981384))) (node (node (node (lf 10000375941) (lf 1116987273641525292) (lf 10000375941) (lf 10000375941)) (node (lf 106115691389089) (lf 125351037239382) (lf 106115691389089) (lf 106115691389089)) (node (lf 15973810352) (lf 7305631310497920057364) (lf 15973810352) (lf 15973810352)) (lf 17046790270)) (node (node (lf 48929945346069) (lf 116554675683380) (lf 48929945346069) (lf 48929945346069)) (node (lf 14698504387) (lf 1103489670777962516) (lf 14698504387) (lf 14698504387)) (node (lf 1007723) (lf 7305676353091263610912) (lf 1007723) (lf 1007723)) (lf 1026915279751708696)) (node (node (lf 125905692565667) (lf 1026926274868150330) (lf 125905692565667) (lf 125905692565667)) (node (lf 16644776148) (lf 1130531061630828592) (lf 16644776148) (lf 16644776148)) (node (lf 3506485) (lf 8191327239711350259754) (lf 3506485) (lf 3506485)) (lf 14227767348)) (node (node (lf 12282388627) (lf 1144019866924875840) (lf 12282388627) (lf 12282388627)) (node (lf 125909316706469) (lf 8560027915313891016712) (lf 125909316706469) (lf 125909316706469)) (lf 3359091) (lf 17046683734))) (node (node (node (lf 145140366901257) (lf 8486484153190006341676) (lf 145140366901257) (lf 145140366901257)) (node (lf 13624713411) (lf 9150639022727563657306) (lf 13624713411) (lf 13624713411)) (node (lf 2007219) (lf 972878684514615316) (lf 2007219) (lf 2007219)) (lf 125353654517812)) (node (node (lf 10805797013) (lf 1144034160575987764) (lf 10805797013) (lf 10805797013)) (node (lf 14698569875) (lf 138001058578458) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902529118) (lf 8560036937906308562980) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 105558888153112)) (node (node (lf 1400875) (lf 1117009263874179130) (lf 1400875) (lf 1400875)) (node (lf 1126021967331803290) (lf 1130534361105285182) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3522881) (lf 1044939579503476798) (lf 3522881) (lf 3522881)) (lf 126456051843126)) (node (node (lf 135802102669463) (lf 6443155528) (lf 135802102669463) (lf 135802102669463)) (node (lf 131407143526567) (lf 891813890416492552) (lf 131407143526567) (lf 131407143526567)) (lf 3416479) (lf 128658296356966))) (node (node (node (lf 10604331142) (lf 100060390408244) (lf 10604331142) (lf 10604331142)) (node (lf 125908377182403) (lf 1103463281693196296) (lf 125908377182403) (lf 125908377182403)) (node (lf 2040053) (lf 8560009908611962896406) (lf 2040053) (lf 2040053)) (lf 128651921014856)) (node (node (lf 10805829783) (lf 1116992771199549494) (lf 10805829783) (lf 10805829783)) (node (lf 1098997070630109332) (lf 138001058660388) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3178761) (lf 8781623046772594769956) (lf 3178761) (lf 3178761)) (lf 6443155480)) (node (node (lf 11068532857727317475340) (lf 139646433230906) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53332690051161) (lf 6124985639985762959368) (lf 53332690051161) (lf 53332690051161)) (node (lf 3424597) (lf 1071978769453793374) (lf 3424597) (lf 3424597)) (lf 116561118134336)) (node (node (lf 16644571321) (lf 1117018059967332424) (lf 16644571321) (lf 16644571321)) (node (lf 16712016103) (lf 8560181037701221892104) (lf 16712016103) (lf 16712016103)) (lf 119855827861528) (lf 1144008871808237612))))))
set_option maxRecDepth 524288 in
private def p23407 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12ec3c58217061e1eea572ce531cb52ae655c8aca95ab0dd45724ab9898e13143f38777037212ec29b85eb0a92081410b878b1d361d842a085610baa11f40f987e50d5e121c57a4043898e1ddc26287e709aa3a641088217043a1e2c3b0824d03e61f943a586af08ee121c0dc8ab915aa010c0e185410ac2175457ac4ad06721f42021c4c70d5e18dc26a845908d6025c04c80c70f5a0c0407a80fb008638ec0308a8495ab07cc3f284770d5e1d2c7558e1f1d5d2ae626384c50fce1d2c26487c715aa38ec5618eb11572022c714810915ea0db43e84eb1898e1abc22c846b012e026405e87ad15120c0401e84c70c6e1abc03080bd15112b2e5658e3b15bd0c3e24882d506e20c3c271858b0b4217c274cc4c70eee13243e384c50fce12ec3dd849106e2138c2f685df0a963a622bec5df0af93aa62ef854b1d513abe23e80bb03853ab623e81b903853aae0f987e50d5e121c06184ac9d53131c3bb84bb1d313a9e11e8ade9d4b08d470bce170a913a8e248836f09c53a860dc81c0829b01a40a64e9f820e08ba74ec3f51b6d2b961b68ae49c77041471d4abd804e00a455980e515793a6e0dd821d04093a6610281b90e9517a62f585e91c41393e23b81b9040a15242f585c909552b8e56d840915c5372e6e58a869c6f131471b822b1c9e13540d682531d3213242628dc89d33132439484c50e6a3a643934e379c9e1324262810f1c6e2d4274cc37116a13a560cc819b160902b65968b271ce202b202fca8f16622c9c06082a900bd393e0cd8e4f098a1a5c74a8e99020e392c1178e3b001a07646e38ac515d203045464e999c9e135407a4e978116392a74ac0970e3e084425d871b08fa06e40e185370bd615240cc82029d0f11f474340b1809e042c0584e8783723a1a032c04d00c93a4e087807e9d23030402b4e8f8a5a3a362e38502816f013c05b4e8b8992131c5508de7153d3a260cf8b549d0702040438e829d0f070409882049d0b17ac2a44e839c962b62740c47d0382387c2554e7f8072371a73ec02900ad39ee262846d08c2040472781ed045d39e62ec850a9b7711542698dbb0b7d13f627e84e29c8f0ee422a8e470b49018e03184d5006e00e407c4e7784b60c2c14a4e75899213141be4e739676379c59c4e3b80d238ea738c081010e392c56d4e4d96aa067c726400180ae00040534e5d8076371a726ce4d1cba2cd2737c03900c1397626a84c503b2393c72e822e9cdb171c28d47f9884e1fe2735c5d70a2d39a601b8e5180a20182056c30b015939365aa80671c8a06940cf8b1c9c8b131c7344b5589aa131c7268e4500ce394472f8b55031e39a6096816a96ab397c5aa8e67898a08f4731c1d90451397e58d8e5f1cc62d02732c23d1c7201fa731ce4d1c8a06140d08b329cc300dc6e34e5f83362c6a728ce451c9a06240c58e51166539167268e5b1ca613547228e5d820e03da722ce4d1cb61314722822a8a4f17642934e5b89aa131c72cc193032e395e035812702d539562eb85669ca704042628241045539367268b549c7311b4230804f00a207b471c4e5183322d02726ce4d168208f40d94e4f898a040411f822a9c9b390c0cc8b329c97041c7144e498a2e175c27f45118bb21442723c5eb0b7d391611e8b549c87131c720c06b02cd38fe01b80609c7b17b42dac5df0b6902c60ed80b09c77132471d414d898e059a0a2c145001e053271dc08d01b938e6262807d045d38de39a872906e21c9a71ac12502b138ce17d80a09c63121c2708e2f9b5612a2716c03d1b8d38ae24784e109fb17a427e85db8bb6134a714c4c91c4f01a406e4e07821e0df26d6c4871b59151e21884ec89f713ec2a341319c0e1522097c12f026211d2712c20d1c47120c26c4e21890e382a6fdcdfb0a91387e2e585398bbe14e227cc5cd09f2156c11a4e1d892a0a341864e0d821e0dea1c5c4d3071638342ee4e1b893e11fc0f984b69bf311fc6fc4e198256009270bc4fd0aad385624984e29c27045411b4e1189fa155c11b4e0f8aae150e2f585429c1b177c2cd46bf822a1afa705c4bd09c514ee29d823709f2156a704c5e91c0f17ac29b4e058386376e2698ddb0a75380e23b84ac9c0311fc26c4dff814a07422e1c5c308a915fe2e7857e9bfb131424d84ec8b1f163c6fdc5eb0b9137e61ff84b28a8b13e42a281d08b0f17ac2c34df78b9e14ea6fac499064202941874df388d2116c6de4df1870e37be2e685cf0b390f0e24083c29bdb124c10d81ce9bd711ec18b82d105d537a6093818702c9379e03682650589379608683769bc7131410584d89bc315ac6efc5bb0a39377626985a91bb7173c2f0412b825204ac23a4dd980a60a5a6ebc49b06e9375625883489ba7040c1bb4dd186da0e2a6e7c34b098a37246e544b988fe12e26e6c47f093612da6e5caa106a22a9a14cc05304ba0a626e4c10306f1371e02680629b8b134c11a85dd0bbe15626e1c46b08ba370610784d89b7f11ac22e8dbd841a13626ddc5eb0bb536e609681649b6f11dc25583b91b6b172c2d3c5df0b4d36ce22e84d89b6311cc2328105020e07aa6d7c36306a936b625584e11b5717246d4c5eb0bd1369e23b848b064e12b26d2c477091a12b26d1c2d905b600926d0c4c30376084c1014d9f86c613041b582d506a524766cf890b066a24726cfc31f0646243a254c4770951) (q (ReplayFast.packedGroup 6 0x39c4060811b00bd000e0008ebb03322c82000c00101fe042c05584d5052e069c0cd81a11646000c59b4297800203fc08580ab09aa2c340d1819d160a000c58340a3814606a40d58b0c81472c6c0d38b5e80073b0407b400180022b1400181a915a5000e0008ac5033610ec56440018006069c00180010145053e2ef85c108a9028e0cd81a9157a2cda000c0030002028c73d819b0352053c5764167842e1d42001c001014602ac03d84c908da118426284c715b22ba473d810303e22c3458b800302ce0d4458a8de7058a2c44011830b02d62c1410088f9043625aa0b3c4c9098a23ec109821b12e9000e0008ae902062c5c0518e7b161a11b423081f101562b6403d84c9098e000c582816b02ce008c1628b1506a20a5c0d88acc852f13242628905136a087449d400380022ba40818b17014639ec58680ab15b2132426282010006251c49d83711271000e000811d15d1000600183dd00020a5c28181c90b222c2a281c00307ba00047418eb4852f0f74087800300022c5c74180c1160e3a2421b8b190236015c28f8027161e0b2c558411b89fe140c2eb85c70a2e14b4054829702350006000851b0336068457e451b81823a3c2874297899213141b5836f0f95000600081c9021e0304055807d0b222b7c5a880870a362bfc01581210a1e13fc2eb84f30a2e001c054825506160a5c5a4451b9d72068459040018156066c75b800115ba2b5c75c81a115b5143e01580568a0f06c412743dd8226028c05581550221000e1188003022602ac26281c90452028c08884c906e9055626484c506e9053601380708003030405584c5098e048400081a90b2e2b9c2998155079610d2001c14d09aa044c05580f701820f7475785170bae13fc28e85bb0a62030426284c700ae066c0d081a9000600ac57e81551d820f2c21a8b3287bb02ac0cd81a115ba3b0456d414d89aa044c05580f701822b640438eaf0a36171c29480d301aa05341648b14829b0d4458b810f042a2c32055c46d08c238ec083810901fa02ac1ee850715de07c45868b1715d2159c5598b05029a05b455d823311f62c1c76a8ec10b762ac42878070957703042b381171b5e14bc75e85bb1576143c072807115612bbe75d810715de2c8c75d81ab033a2ccc21d8b1c95df041c5778af78346066459b4aef820e068c0d28abd88762d7a283c0ab0212041c2838b1716b63aec0d18b2c8a170f9421a450787ba02ac07e81070a0e2c3457480c10ace2acc582814d02da2af42ec850b00e22ac47608acd833a2c1a55ec52b0433086408b4ab38156041c0d18b0c8acf009c0148ab101ca2aea28fc02d055e0162283c3dd01fa041c28385670bae13fc28f802b15663a445774ab38a3e00ac28385670bae13fc75d83dd01fa068c7488aea924b06ac599451f8392041c28f892503462c02492cebb0a3e2bea283c5071d760724083807d00f61324263815900460b145ac81a31655141e75d80d10086041c283840903562c8a28fc07d1c69141e75d83dd020e13142638507086a3aec1e58e7707ca2d5c0d18b268a0f2d7c0d18b3287bb38ec0838acd01562b1475d81a3158d073626284c707ba10d2055c1071c762acc0d380aa8003141c28f8000829f10ec57b40ab839a38ec083846d08c2053c0f880fd021213242628abd15de2d6c060805709fe140c28285d70b8e16ec28b852d1daa02ac492836f023123ee26484c5124a085c47d4ed58a5e147406080ab1da70dac08c41cd839a041c71d8ab3834e2b320e6c0fd020e073455e8aef0182015c28085d90a16066c0d08b3716460534760816d00e22aca768c4c51d3d3b3e736852895fb131c57e8e5716393b360ed85909d9702247644eb9824e3ae205ac04f01693b26027810d01653b0e02780891d853b1e0a28149024e064a762c08901613b0e07f80b28adb15542b64ec180ce131c0c28166831301040c48ebf824e050a75ec08501062b6471d8ac49cc713147314ebb80d6391275cc4c700d606040b44e8f9d1e045a55cc1b10325030e0618ab89d6f021c75ac0c11b5d3ace25381fa9d633a342864eaf810e029a755c36305aa0dac1aa4ea986d629aa74cc4c5020e08aa737c0790329152623b85489c23085c11a4def8bda152e2ef854a9b5f045c0538af59cda14b2579c05304ba0a5a0c5c18b03652b5622c855a95a3010407c4acb89562b0e26985cb0bbe1772560c03701f5030e0618ac3019a2a12061c0c501862a2255ccad115e603045524aaf80fa39ba31bc04f011202d22e6cdef07111646262823d0451152624384aa89c717b425dc5df0b2112b6212843e861f38442a44043898e010c3bb830f0f1613143f38217022608dc7548558861f010c256830f15c208fc56f430f895a0c3c02181130992131c3e384c50fce18dc31c84bb01fa0374006808b0d5e1f44030836d06c6138c1c480c5017e2a02271c36d0b36167c2ef85a10b2217c46d7844509c512b618780a30086044c263877709921f1c26287e708da1184108821d0ec207ac0f986af0fca11dc24387d106da0d8c19c83891bde12b222cc5cf0b990c3e263874b098e13243e384c50fce0c3c71d8ad50fa10c3e2638777037211f455c8acb0386025c0e081390086135422c846b1582038455786af01321eb417f830f04922b240cb81790e610c3e18984c70eee13243e384c50fce) (ReplayFast.packedGroup 6 0x38fa01ec50b006300dc262823d045601ec087803d006200dc262823d045601f402f8e3f006e08f403081b280bf017c01b84c5047a08ac08780011b96132426387c680bf00f401b84c5047a08ac087807b00be00c675c8ec11c86147c0b6800f1b8e00045438dcb151629f4043803100e2035428480638bae149202fc037098a08f4115805f036601f471f806189aa39740ca405f80020a5a01ec0371d9a2b1401e81a1158d00f600080371d9a2a14262823d045601ec0564037807a00dc031805f0102038471682cc80bf017c08d850a80bf018c01b80690002132402f80fd01ba004c0068061152e0206000819d1521017e031805f006e38ec236846103e21354031824f03e9018e01b806301fa1472031c0630102000454b81551ca1020603180510102018c75d800103462a3a031c03700d2132403180fd01ba007c1f2851f898e05aa1f2c03700c6132403480fd01ba003400980d107ca010a285c00115290f96030800115420a5e547840908762ab2031c0630002046c54b415580721354560406380c6046e026808189aa018471f803901f5018e00081a7151900de28f803715c23aec0d18ada806f00dc01ec51f0002046c54b4037806e147c0288062806f00dc100803d09921dbc0008dce806f147c75d805100022a3c01b8060807b147c0288001010213540aa824f0a3e3aec0288001007a2a845788e3f0a15046e01b8e50807b147c0aa84d5049e170408d4037806e00f4166411b9d7600045478a911512046c10083e504660a5c54f843715560b2c49a82a1153505560aa851e8b83135473480f68a3f147c2e08b3703362c324dac0ff023d25d6027807e924b019c03f43e58002131c5568a8f1512102410083e4823713540c98001151e046c548450b96562cec26a850a8a3f170428f411b80022a2408d8a7c8a37021406940ad898e05ac00a800f00c102060318a96800701fc00c80b2800302040008051120a02b40408001098a08bc0ec800315bd0a4e74c8ed1047a07b2040c0ad000213242368461098a131c115822f0462072414980691c76037473d81ed003e020411e816b12ea146a149c0ad00021314115800315b2066c7538adc815b02b4149892500be2c32492c293015a066c59b405f9d76017a08bc233022d2416034807e8a5b1c8438f82170e6902b600084c9015a0a4c001819d15b9017e57b805f16390a4e21d80010b823aec149851d899202b228dcac71d6a2baa149c00300860004573851d15c502b603480dd002601fa051ce5509fd000e48282930006393405140038006066400084c5052608bc0e484370a3a146c598852d052e079473a8b27055202b2296c0030002146c74a4293920a2bdc00082930a362c8a149c19d0007241414980010992131c2968003168224944da851b163a10243e349259c9a2c1c5a084c908d2118414583d507e21f12001c52d120a000428d8b1d1472000c4924a39800213142638435045e10dc234846105160fb40ec8b348a5b241451c8ebb0a5928e6482851f166d14b62968b1c936b13242638e728a5b241457b40ad85162cb45958ac704b602b418585210ada0a3a051c0a30a5a397a4bace95124b06845834905920a0144068800109aa2494729807f00ce03da492c90502ab3aec21d8154920b170400084c504560a4c264862b1cc923ee5288427149d170621d80a28b2f15a42bbc5d90aed14c626484c7058b01b4162452d833e06a458343e58466250a149c3e50525147e0ce81a7160d0f9626484c500020df2149c3e505262d6c28f83e516e614b40cf8b3c8a5b0004262852d04550f9629884c7099201b400083e48a6701b4299456796aa2d7a149c51f0ace3aec14945678a3e0844051453382d6008c16245318a3e0d445b68531034a2caa298c51f06a22db40358e4503522c5228fc51f000210ec59e851b03322cb2296c23d16a1147e1a880010876146c28e8b2b03322cea28ec4c9098e10a228dc4c70a2f01ac0b580150399142e55a8193023705c408d442980da0f96162801700fd0f760b78e36839b01ac03f40ab80d6131c0b5802309920b12001c29708762ce2000c0011d76073405583dd16aa06940018e6716410f761ee81a3034a2d5c14b8b5e87bb3aec5918b27052e0a4a0aac2930a1502ae05580011d7607340aa8ae7034a2b6a0aac155021e145a0aac51b02aa0f740e680ab00023aec214415582aa146c1ee81cd0156000475d811116aa06941f28087158d146e08085168853132426284c7022210a45aa43e580023aec055807b0992131c0888b55034a2bac5638b2d06160d441f28b2b0a3a0b142dd825504be15ac14782a316490f761ee81cd00023aec085850a8a2f000475d83dd039a142e5af81a5164510a60d28ac7165a0c2c51c84291479140e17d834887cb030405443dd80023aec0e68293834624920e6c43b0007000405584c5098e000c56e83dd166e0404085810f1c9a2bb45648b3d086a073414b80c1010e0f2c59f8b3905520c2c0548de105250f760008ebb0006068c58e4297898a131c28540038002000c75d829703322baa14bc0011d76040402f40038002000c75d8199165a043c02f411b84660804404400380023aec0018e4d00bd000e0008ebb0006017e57b819d1645000e00081cd098a131c21a83e5000606640008e630462042c75d8055158e))) (q (ReplayFast.packedGroup 6 0x36d42554b5f872a0eea5adc477158636925acc35105752d5e02280a096ab167c2f04ab3806a2aca069c0d31d9e02a25a8c04900492d261d184a508e902e6082808d0171156e6fb855a968308746d28dab1c152cfe03c80fa967b36a426f4b3b87260ee22b2c5650b492ce61c98e468be3167c2f84b3785fa11bc1e14b3585ae0bf2599c26501012cc617e846b09b12cb626484d8965710042594b2988fe3702593c1b70a820702592c5830bc12c8e1b6836307112c8616b82fe963b0b5c1804b1b898e136258cc43708292c5e1408300962b06dc10d81d096270b0c1b04b1187222c3e14083c6961b15346fb8eac960f0e6c20a4b0585860d6a580c26f05f92bfe1cf802495fb174c7014afb8afe0bb257bc421081d2bd62438e0295e3172c7014aef813e0c02576c39f073a0092573c2d706b52b8656a823695bb16cc2e24adb842208da55dc4d30882380a2f3c39b0789179656184a88b2b10bc276455183720822287cac31c050a4e22c8e0285230e542074269801a050a051c25b05520a44051805a848f040c03f414b89020522058c3a1082902b601682a30522028c02c406388ea04ac012839d029500ae55d802b00c6341c0328bd10162330406380c11a6a31546458ec5015902c669a80b116562ca42f240b180ca2f4462a80bd0162322a031c1a100c5077e08580b283b70ea414941199cc203ca031c02b00c62f1c08c8cbd018e030468a8c4f19123b140d18d1e8397075c0ef818b84d2099c23a411980c62f1c55d802b02322b846274119817a345464480b1849226d2031ce7f0056313c0318cbd0176345464481a30162347a031cabb1cc2068c56d8d1e8073091c26c402b95ba2aec573803915de34d4655811915da31547628c8b010e08f40c58ce10056143c2f384ff0a0a072473580630a5e02a406a8227021e040469e8ed31981046611e8cab0052076c64585e7039600a402b85050a5e13fc0318e6b010a08442f380a901a603540e48203044e154408085951982367c08c4aef95ce02b456e4aed959a307a056c1a71a7500e65738abb17a234d47308039036602b409c8ad680733984124803895d70e6c1e14adb8482397456d41db821608f40ed822695d310bc20c4ae783422b72571c3630b7d2b7655d8add1a0d2b860768b151626136256fc10f044d2b760d2843b1a4d2b6e56b81b295b3095c14740399b8e00e40794ad7841e06524bac10b12e92b4e1cd841a959b009c2ee8056959306e410140b181622b1e0068dc6958b2a8409882029583044c0794abd8202047a55dcabb1a1606846974abb8332066c683418d831a136255ac383060e046457a80a895670ba404d4ab181523b3c06a4aad821e0dda555c4f70a6d2a9e10680f4954b13a41bd45eb8b161152131c4d30abe08da130c26304c211d22f3c0571c923aba2f2c0ed09b1178e2f0859f070d177e04480b28bbb140473c807283df03bc26c41e783ce119c0f744fd897a13f22ecc48d1c9d175e25e8dac8b9f130c74345c789863a6a2e1c0011b9516f602281428b7712f471845b9897a3852208c4bf0821103e25f840e881b12fc206440b897e102a1a9c4c106a50eee23c83ba838b11f40e241c388fa070a0e3c47d038d0bbe23d82ee85e711ec17942f188f60bc2176c47b05d9070623e81c0895711dc25544df897a137a101c4c304050d5e260835686ab13041aa420989860822103c4c3040d08162618204895f11dc25742eb88f60baa270c4bd09c1139625e84e4877b11e41de43b788f20eda1dcc4790771017e262805e8b53173c2e145898b9e16222b7c5cf0add148e2e785228b43173c2d445758bbe1772003c5c7000d144e2e3851289e7175c27945618bae15d22afc5610abd154e2b085528a8315842a0459f8b42167a2cac5a10b29162e2d0858a8b0716842c145738b4215ca2d9c5bd0b7116c62de85b08ae316f42b845ab8b7a16aa27bc5eb09ed16be2f585b28acb17ac2d745558aaa1592297c5bb0a5d13d62ec84f48ac717642b144d38bce134a2f0c5e509a517762ee84d28b8b178c26945bf8bc2134a22ac5c508a913de2df8454800f13dc00344f589ea001a279c4f3000d2a8623e8ea0953f13047554a9b897a3a8a2a3c4c50a8d2a5e0358de8878b12041e2415980a2056220bc4c7082d056e028815a82bb01440ae416b80d605aa0b2c06b02c92a560358db882d301ac0b444ed898a13b2275c4c509d513be26284ee896711fc25942ff89060bfa1aec4c906b9106e263841a86bf13241af436189920d821adc4c906b502e602780b88167013c05943c989020f221e3c481078d0c0e241830285fb120c17e430189060c0220cc4c708311076263841c882b131c20a44b588fe12d225bc47f096d0a6e029829a80630ae4018451f80d6147a548c0011d152a3e24e8df8951b09946ec4a8b80022ab2544c001154d2a1e0008aa4950b00045504a8180022a7a53ec001153529460008a90947b00045474a3980022a322e0c001151514d60008a888a4b0004542451d80022a02278c00114f90f960008a86853b000454b429780022aaa149c3a7004905560638e8f1cf9046e2de853481bb082c0c740ad9cba3382040c053053901c6258834680c3040c1bd405f885e13c2018c03708da11840188e3b052500f61b78850806300f401b80311ca6135407b80371c72) (q (ReplayFast.packedGroup 6 0x329c02983ef154a0ac41578605159a2d9c59e8cce959b329c0da80530a062d84303cb3d1995181615781b500a6013c3038503193203043024607855e0ac4029804f193a362406082cb159a30b2302c60707f21812552c1b50d1a014c0da83471b290fbe0da82a305520a9c1f783471b1d0fbe15382a90566329c0da850316e20fbc59e8cd687df0a9c0da82b30a060aa40288d291b36013c15183ef00fa030430283d5034e36745528d8687df32942818c9a8567014415983ef0552314462381a918e5311e0288c51188b10ec0cd8c5a8c5314e40e3462180fa15c21f7c2b3036a01f40298c6918d60fbc31a85719d9e0dea1f7c3f90c750fae1f7846307d50ace0da8c450d1a0fcc31d84af0ba2174c2b8859f05660e1c137836706c6188458e8628988b329c1518abf0c95303603e811e957f005c004848309020a2455f464b886e192c0288c4b03523192325c43d058e0b2c26c8c5d00a2311c606820f00a2314c627801502ca106462281710812192a62ec1a903363172773c1b50d1935c60608cc29ad335a415782a31ae135a66b082a91ad13b960298051054606a46894ee38a1a3a3402b4ee188a6111c1864c3f80a6013c63d80bd187d3b7e75a84ae9dbb121c26f4edb85861052346c335063a1a32767c4a11d9d399610b8e2099a3096c15d4cc980fa004c7134ca780fa013426284c90d2b0de4544464f8c9e198409e86949947172c64fc5390381325673284ae97d306d41a34bd38352066c5f4843917a531e624d84b4987b0d8c27e4aab88fe36f230cc49f03e612d230ac09905e5183616882ea815b095c0564609955607022fcce450381168e029804d180e0f545fd41b58bea31e461e81f500fa047c30a86090bf201345fe81b51dae2ec20dac051009e18b430c860d1dae0e3463e859b0b4602f429c855f038608dc0da821103e1182603e860898f3185423f807d06ee2e961068b2c8c2b30f42fc804f17fa328c30a85f917fa013c6518625174a01f408f8cd5018217d25fec6250bea0c843164ba580a6013c0268c03174a0c245fe4c3d8bf230f402780531af235bc64a83090c4930f603e84b70c13126c1bd45f980fa18241bd85f8981302ec5cc4bb3976603040638c34976730f405e8c78971b004c00480a08bf317d41a08cc90bf201345448e008bf312c4029804d1db2327c5fe8c0917662e3417d8bf3054208342fc4c9f993e014c6534cc9809a2a242fa847f009e136476c8cd1192a03046644ed980fa336e106811e99a301345f24ca78182336c76c8cd0971b013c0268ba5171a2eca64fc053009e329c64f8ed9855218725c6c0bb17193b5e31681150c312cf603e8dbd023d166659e85989dab127c25a4ed1843616e411a8ecd8abe17ca75bc20f00f2065a59fc20f167d184629c81c28bf319dc2fc81150cd9182676883130962182430e81f31d9a10fc21886351d6e014c027804d0c4a18441468b9e9d6f3b4425883130c123b3421f84310c6a18740f98eb705520abc1fb86310c22014c0278c9905020d0275bc4b100a6013c30a8ca1051a189230ac1f30c2118262fa862d0c3204541c6859b0b4614e42af862d0c3217d408a849b00a2013c00a860d03ea08e411b8615035a0844550843f03e204e4217847102d60f1474a8eb70c113b4e2c28eac9da3126c25a84c508fe0ffc26c820d0bea01f408f861d0c4a3b4414686349da3014c027804d19222f7c0608cc48c2317d431280a50c213b3e029805108620fba70ec39907d917ae24a85eb1c393b3621d843d1bfa126c11e84b49c1f383c11b4105820a02ca760c257053e0a3a20ec3a10839035604280d49d7b128c276435986b2389a75dc26d08e92ac604380bb15613ae608a8ae1095d3ade318813d0c19000e02780029d6b172c2d383b69d5f10c425084ea9d5712242544ea7872a0eda222c445088e373a751c4a3044213ba750c48709513a6e16182cc9d330d8c1b683529d2b083c03c81929d23086c11b4e3b88fa38ea747cbc11a220a8c6894e8b9a0a34542048d1c9d0f16fc6fb81c09d0708442a3c4a10a8d39ee036806906bd39d65aa83889c5738ac7128e7488ab11542c182ea9ceb0834739c0670032002c03480a101f139c609e8aa09cd310942704e67884a08442764e658b9614e47564e638132397e0e18e518a8217547014e4f80ce002c035801b02920652724c06700d6064a723c3b91c8b16ac29e4ab984162ae271fc1b7038538ee6ed8aa09c73120426c4e358b9614e45504e31872a0ee2715c07b00da131411780369c2b05842064dff865a37e616982ec9b5f01b40348dae893312646ff4de985a20c6c1764dcf85da372e0e185858a8216126dcc06700d203da6d7c2d706c136b6005801b028534f61058067001601ac00d8de30296065269dc5b30a9d34d62e285ab076d34be005801b02912b7656e840c99c3074467084aa9573019c0358ab89a4f130c2ba4d1f80da01ac5744d0b8986307a683c48d1a0d15162a285ee995715046554d0783a2380c670c4fb0ba90d561b68354998316a42f74afb95f616fa65ecb2505d532ae2ea84aa991704b40ad4c89855e0ed43cc4c55897a10842138e2a983f10840b085db1d0a080a099c133026a11d2279c12502b5048609084f2852b096c1ea829497a3123c2704bc785f60d025b9c12702c917a62f485c896db) (ReplayFast.packedGroup 6 0x30045bc825b000d14362cf855c89eb119423981f084e3013400480bb176201345518a871679054628584d8800f00bc04180730a1a39b40038151014d048e6bf8d77081234e2090c30b0151033e0048053009e013454080cf005204840918b47192202f473e85011cf2136403980ef1851048e0918aa50242014c0268528824704840678053009a2a041388123167909c6067812100a609c460682450c4909c62418dd51815048e0298aa516d20abc5b04121801213d40678053009e31ec0418097187e014465d8e7d09fe14042888e790052026c2ff8ccb04e201cc0918c17197e06240908cb28bff014c1658073182d17f610b8be88b17122c186858b15f915c60398eb11cf913d60678009018e17d2067c04d00a6013c5cf8009019e15c45d78083017602a428c8e79009a014c0278b9f010601445e28097002a2cfc2e88b7705960b245f78bf9006a09640918165179d048e09184f48ba300bc039457180a6013454e852995022cf2289c09b0a07144c29440cf819e00221f7c46f06010a5614085d0819f014c0268bfd17f60d1c0da83690682013c5cf8a9d1502025c59e8baf017618041b585ff05ae0d6c16383008013014c028804d002a033c1f782950ae217f4004850315022f1426c820f02ca06845e7450380a60144027804d00e2140c5e18b9d17ea0c2c1e8819b17aa10ec1f5868a8a0701c4028804d05422f2c281843b03362f62281c04d0352140a2fec571052a014c028804d17be2f045e98630802f066c2fe401386d201f4027804d002e004c26485250a6238a418585c30d09002602680130012120c0508a7e8bfb06845e645718c0e0abc2b8800107de014c2fe863500e22da459e8cd28c6b15c40008053168e2cf466245fd8c0e0abc2b8829507de033c02985fd1ad210dc7728d728bfb014c2fe8c2d18d517f6000836900a6013c0388a93194203043008b8d05ee13642fe836b0bfe039c1ae460780a60a542b8804f19322d8400085f50182181a2e8c399078515ce2e884ae8ae315c415482a300020a541f7804f0c6a15cc32580c100e2326a325ca9300e22cf466646358002013c5a28c8f167a35c22b8c0cf07de0a5415182a90ae20c2c2fe457380022afc3258c628ae300040278c8f193612c40278acf0ae10a561f78013001238cc14a45698afa0bba14ac04d0a3a18d4552826f019e013c14a830b16f60aa43258c3a852b013428e80cf0c6a2a941378b7d0552192c5be805118a20b1c1658c6f181e096c2b482950ae515a60288c51002a15a42bb8e79057a05340d0840502da05a462b4b7d809a01440278b7b16fe0b1c5c4825b17022e3c1e88e770ad215dc15d834b06a233245be4b81809a10dc21e8b91033e2e02616c05100a631340cd81a918b210e46364bd782c2368231ac3ef019e0da431a82c706822a9417a835b0596014c0268a8109b2332476c80f2950b2a145ef82ad1ac12a16153829f17b918162458e0287df0fbc067860515092e1e2558e1f038518165c3843717fa18125c3cbfd009e2e1c15485a319492e1e5fe805300a235340cd8d22950b0fbc5fe8051009a2f5c0cd8bc88d0f01340288bc9086e06a4603462580a6013454084d8854b0a941558bee87df014c02683ef0c4a2e1c5c582a5087a2e3a312c3ef0c4a0aa4153843d18e118960298c67056210f463543ef819e0fbc54245a3861618921f7c5a300a60144027843d08760fac1f782a9054e34a46528d9d06160f5434543ef80a6014434382b107de348a343c05300a236640d48d248b47014c027804d01da10f421d85a317f62e7c5d7830707061a1a2d1c05100a60fac027804d185a2e8c5e485a306161a2a616c04d060a0a94343838317692a6654c8d890562362a54cc2ad055e3652542c053150a2a9454c843d17fe302e5b382ad16c12ffe15182a9054e363a542ca8509b12fde72283bc97e73b8c0a64be98bd215225f3cbff053e2fd2566c4a503ed2a66029804d15462a7414f8a989553126c2594aa5802e0024241848105110f761ee8a3c9527004c004848301412a16028804d002e14c4346c0311509193e1b28df88c773944756463585f62e32318cbe705422f72316c2cb01e5033e067862c8ae73114639452389ee1722159c3090bf9033e02682b3036a3b9c06783471715033e65381b50566014c02680cf153a15c45ef450398160a845fb40cf819e329c0da8b8d090615c2067c2b3019e329c0268009002a2a4c5db84d9041e050a15bc395083e0ee2067c2b3036a0adc346838d0b3a148c06785f4856f0acc65381b5009a0adc2818aa90bea13641068ed68a0704e415282a10a0615cc31d83fb0c6218861cc83c48a0701440268bc90a062f0a2b9c3d10c690ade1598ca7036a0adc1a4848309b208340ff8051009a2f4c5e042b785660fcc65381b5171a120c26c862104de0a04107864f066a12bc15b85730ba5188603e804d05fa0b5c1bb8c03053e2fca2b8c4d9041a07fa159cbe9056615c41538437087a181630280510336067c695460580a234340d48d548ae306d434682b300a60144691843707df06a46cb42b3856606d41f78605154a188434685708c430a9c3108d9a954b1814028805307d606d42818aa50546348421d819b1a952a96028805307d6349421d819b1a9d18160da82b105520d1c2b8c07d00a615c46c943ef8566)))) (q (q (ReplayFast.packedGroup 6 0x12f42608a609c5f123462e4d2189823482714c00910e52dde5bb8441089a397a6dbc549193f36dc2e58451193d290622385f88e1b2904193870c9c3f391459d4dff863e0cd44f24df988460022593c423164d37a61a38c4c9bbb04f442f4c1786da305a6eac13d0e552c9e09e8b269ba312941d284749b7704f43994d9d86e20db45214d7788de11946bb4b7788ee2dda6ccc92706c6248a6cbc4770a1d36561fd877c9b1f04f43944d7782ae0fc22f2c4770bc917362e68e02838b37dc2d081c51aee0eea6c5cdb509511a161fc868518dd2dde62e85bf088e2dda6c4c39907fa0f0a6c3ca8d07d5329e653807c99af107c66b4d7784de025c1804385843635dc1c2837f046e3b342dc4d778436369460785c9070236a42dc4d71812e2c822b8c4a50ae135a616b8d4f809201141804b2788fa2c9a6a6c42718de38f45e84845908a0d8c42344f989f212aa6a5c4211a952db620f8b6d1d4d08e60d682389a9731bc71e8d229a73108c2ba4d2b827a1c82694cddd1d4d0bb604c82ec9a4b122462e4d23884e123c26f4d2185a6321a578c1b7029e2bc251fc371147d23561b2836711a929561b2836714a9343604c844499af10844134cc988fa3a1a179cdcb05e532fe1b784de85cf12fc23d840b0b6e16cc6fb85a90b8a0b9c0e14cbd827a32ee1c984891d3932ce0db849709ed1fde20f84210fed2bfe1e483c5050a2bfa653ce45038d329625e848718b9328e18f88ba871f04541c74ca18b3e32761b78386993712940f64c998802324624f8c8f868212ca646c319065e277a643c47b197931ee09e8c4f989e369211cc113047131b647a842711d922a663688a88ff31fe43ff4c77893613aa632c48918c931d609e8c73836e0702135c26b1d7531c609c8c6684db008c008826c98df0e5c213840a964f2c9c269451188ba0d72136c26d04be1442552c3f51d5511162228aa498db109c4514c6b9c3e12a2634c2110469319e1cc83fd078931961fa84aa85e314fc2a0858309a6112c1784c63894613ba5e1c3ff1785317623e850e98b71d243a7874b084e2f4262cc41f0ae9315e16982d1146d314e25f8395083e31466ee83b8989f06dc6514c4d858e0bf416c82d70589312e1fc87d68c5318a47014c47813a0092622ce1f095d30fe2f88386985b30a44f9870b86761c2a614c33506721bb260bc36f146d2bbe1418aee8527121c1494c1584163802580c313160123a623b847911d1304e16382fc9823084c5bf4683800e1a0a340c0070d01303e10d8b7e8cff001c33f466188ee11f43304a8389162a0a606c4951b75143628682388aa303442a84c0b812e070a600c09903852ffe08980f68523107c1484bfd8926086c2704bf9804200440504bf5812e034407c4bf3897e0e5c244814f179504c60988ac897df085c2a48bd99bf62b225eacead1c3e15225e9c135024e0f12312c4250c492de65bc85ee979f38242704aa59c06172c29c857d15492f3665184ae96ab12f45aa4bcb8b9612aa342c4870d0a16da5e4c5cb095d2c9659282f0978b12c45d54b6982722da25e1c49d07cd28361b6836f14192b0e1968ac28c5318a42e54ba185a63a625cfc89d1132227c45388a90b1f0b4c74c84870b1d2e766d48a9a972f156c11c4b9586e235725c9c0110291163e2c784aa9723115c26c4b8d8bd2380a5c4c401078910461cb842708212e062d485b7081d233e4798a9b119d2dfe5708da496fb0a145bdc141078d2de622c854896ef37dc0e14b7588ee11ec4624b69835a065a5afc139038d2d562ba85cb0a912d1e10b85ce968b0ca419589fe96830bcc2c2c585038d19c60038670967b04b40b54afd893613ba567c32906560c544f34ac386520c543734abf92f2109c4bf4aa585da114c0e14a9d897a121c2874a99958612ba449c4c3097e224a549c1f716952a0e18f850e8d9f0cac19686ce94ff0ce475c469589262d022ecc4c30bb100261fa80088d172ffc54c45d786ca37fa069c08701a5041623b85d6811b0d8c6e8407d883e2d7a029c08d0209013610d85b8802701f402680531502132426280130d29024e08480928d0f0c54175417f827a05fa342c4590955192e09281588c6b02646f4463184423af2312c2111d79181e00f800d0291180623883ec8bff043c274837886b3009c5f9409381260d620a3c127028d17d616b835c8ae311d413084d7874a00920d4c4871c5e137a067c3db0101013e097815a805f0c6c19083271445002624483931d6a12aa003c009009e01340038525019e00bc15185f509b100be0268007009e2a0c2ff8009800e033c028804f009a002415182a117262e9c21e819b172d0026027804d000e033c0048051002a06a45c98b9d05960b1c5ba8ba1005e096c03985090ac20af420281a102d62e520d4c2a909ae013c026852500a22cf430081a918ea31fc21e819b18ed06a602782cb055200a406381a90ae2304a0d4c2cb086e031c0148051009e015c2808e7900e630440d48c148c03013c0288c87193610f40cd8c8c8bff149426c45f5809e2a94567455d86ca0b4c1754007800e033c2ae83468b470d74162455d8b4606d2294c4df1b56380a1c7cb55071d14460a183c68567120c138c47f067d001e0038009017a17d2003c009000e033c05f82b2800f09c4026800900a22f240678687180a0a845f882c70596) (q (ReplayFast.packedGroup 6 0xa845fd4d5b9ab63d0e6bc84dd1af923e611481f711f1336666c8d5504660412454c0d906b922962e588a50a722a844544c6d98da23c246dc8db06da109c46c415598be2f8c6638f3502a93a76484890f0656244a630cf3f0e45269e4d387848e0f1c1c6304e7d9346257c51988c51bd705844e44dab88ca38f264bc4a5037e11d2643c8f5168228d2502c21711ed276e4ed8a09140a27e445c8367097e10846928a0a944b36ac3b14a1d8eca1dec109878e82cf36ac0b387528cfb0c6c33e86ce8cff3a7473e467d890e15242e585390cfa085c5f78aa102de13e233ecc970f4e0cd44a44677990e19c621087e48cdb268c10b895e8ccf2874512409183da024423a46618ce21a0c33080070cda199c33e86770cfe0d9c6a3c21718a934de1b38dea99df351c677816f1a6d3d0644a816111e13cfe79f873290530d2442188289e7f0fe43974abb957621f243bc165083521661cd841b1d7e0f122fec5fd0a5106fe0de81be909f213c43b82d110b13cf60ff88431a6e06946be48299afa356c414821717e517f641485fd17e720542138816905320a44154877903621f443d87ff10ee06e423b8bf29087210c0174f3b90d20db443141bf837e00926d5c21b043a1d9a6a4c4871b55139626f84e5091e261c10b89c68a53121c2944a159a32066c6a44a0d941a285279cc36906b535d606d8360928726ec21389b89153250c2138940914b22a44524abf957e25ea615c989084e261a051cc2b1aea345c6b68be307a2009c0514f379b46009404e82fe992f0cbc195894e94df0fe439e46e386d21b8a194c3290df7325c37d4a5d89ca2f4452e836d14dd23fe0dc8bcc91f323fc6ad46df842e086c47c431b8dbe0c6a194ca0b146a0ca45394c97865e0cac4fc47078e0e325a79acd5b1a8e08cc6634f33842e080a50aca0f06e22852383c0bd17d51bf637e870706e21bfa2c9cac30b251c263848f3186d61c12797c36f06da1eca796c047014123fe10d821711fd3cae06c83609e4f26cc1b689bc9dbb02440f84ed9837e07a2115c10104552de65ab80f893932a8410b8130928f047c079493d8902263a49dce350a9124de10b8bd08b1f163c55085410baa12ac2a484891391163e49e893b126e163c4a349ab85be0d724c7c20f16351b8e5bc8edc86370c6c4d146df931e0c644c783330dbd00be0178ed91e4d0c6e4d5831b0dc51bd6197833b0de917e624685f89087210c794c32f063220ca421c843064620c2793c6f1062e1c0a360c84d10ae0c6c3604bf797ee07026dbc13d1b6d190600386409e4b057c792435982f20d62792c2b9081d102e1ca840a9e4702946494f219e2a151a78fc21b04693c7600580a11ced3c6e09e87249e333554619817919fd3c5e1cb840c9c5f06dc78b8e2e950711dc5414f1786260bfc04b8e04948329041dc44d78746135a788c27b06011ae619c831f0d712e3623c8f169603121c5c647a58ae60ee2304c3670f490a4e54d82930bdd17e609e842308f21824167813d091a06dc0e0853d0a8216ac2ea83bb1602380a03ec5f900f93c262d08df7038e070404b84511e120c02690c41f1e21138e211841f10f10d561b3836d06aa138c2dc4bc986560d9c23c84470aea34841da8bc89e2f04f42234f159d263aba789c5610a1115ce2d585729c6338c42574af1891a2bc2425c423083e212a788c4a91c6336d47184a55893a0ffc25a4609836e1822512ca5514493c3e1a08aa89e1b07d463c4c01836e3002785c13d0e6928761b3836314393c2613783ba8b3316641c44f0786ce211201ec36d00793c160268e0918e51bf61b6836f0df9269e1b689a69053109c4144f03872a1032694c4bf1a513c061b38363142d27461b3836313a122f61b3836311793bfe09e85f91c613bf6709855b8ab6070a77dc3f716752b6e1b48adb15f93bd60c5808098a711e46294dcb8132372a01fc0f501ee00fc0504ef3836e3bca4e7c3c30092050a2c9c593139e0c8437246eb9dea277c18d86ea9b57380c6d584e08d77045435d4ef988ee2a7264ec59b193928c61fe8a309def045473a4ef5862e0cc437f4593863a0cdc37a457f8b2615fc2ae4df585aa0dac6fa4ef38132372c2eb4ef1803e008c1704a7b897a12fc53d4eef86d20e1a776c3331a193bae1b484ee9dd30da47574ee79be2380a55dc84107f221da530c4bf14c1111e55d854103821134223850e86ab0b4c1aa4ee58f560fe43c84ed9865a0cc44fb46fb944a0ce437d4ca3836e12340e74acf86ce0d94529498f931e2672509ca5305a6288a367c6cf116e239419488c48d9f284c3678ca2942722c419788be931f0cd44c749af86ce0d944d746f99db22b3c74e802f8df200bc5094ed99dca323476c4a1b86c6286a772ca0f14460c8c4e94ee39bb20faa76cc9f7062e290a76bcd170336351a75dc09918bd236e479836d11b53ae61a382fc91973ad4365832711953ad619c831f0d913ac608080f4953311dc54c4eab8d820c8442b4e9d86720c7c19a86e69d0f01ec08f8db89cfb39f4193833b13bd39f637583230dfd39de034806701f132d665a823319cd381623e8e049577175455d4e6d858a0b321c7c337071d302e16784531815269e1b789a69ca3122c1918c5c9c8b119417a84b296bf025c5af4e3d9bb20fb20d4c36f063e06a2605cc0b060138ce095814294c3) (ReplayFast.packedGroup 6 0x9bc0c48af50b9615f4772855d18c214e419f81690272163c175845305a20704464458f86ce2354550896c82d305a41e2418991f628ec0aa887700560b34137842903120d7e19f8d53186205e40b88cfd0bfe35020c4caf50b9615f42fe858f108e208a0aaca3b00560fcc1fe84af0b9615f40aa835f059a213c0c489da8d0b0d9c3d8435f94760fcc25785cb0a7205542da83fd057223cc015857d109e276c47d8189065204e455081c1131625844bf896b089a2722194c3c7067e05a61cf816904670ca46988c2502ea339a0c4c26f0faa1ec469b87be82ab0fcc25785d30b3e28ec1fe868502aa0da42948be9042e2afc1b4838702e70d9c3b54155885228ec1fe834d02aa39ec1af815509921a1421483f3095e17246d485cb0a7228ec1fe88fb0056120459982c7086e13641198173027239742ff833f0eda08440c48f4509ba35540b88c328edb352462d8aa1157e2a6c3b64173895e17542af83c7073e0cfc0b481731e32137411a8329865205bc0bc8c20865330640b88ce2846712bc2e48da90b96152c29c85fd0fea04e41948217154208cc6a447f5878e11bc1ae80d101c60cfc1948cd9042e20940dc82338fea1fe4467417399f630bc0bc8d5082ab1a1421483f3095e17542af85cb0afa0ff451d88fb00562084166826f078210dc2c7833f02aa044c7a4876f0aba1daa0aaccd902e6055410884dd046505ce67c8cb502e5055625785c91b5235247108155157e0db43b7458f895e17246d485cb0afa17f4423880f10be163c49b48478aba0db44234825842e0812410ca3b10ed207e26e8cfa8d0b10a41f984af0ba6167c1fe8a3b134e1a1440f83691285207e1a68e7b06bf0d7c06c807e8d0b10a451d83fd05720fcc25785d30d0a2094410881f19411a163c587890d0a1df24d3c3f307fa12bc2e9859f134e250e2948943070e0d9c3bf43dd94a200dc1ee85c0903f207c1b3882494770e6c4bd8859058e0f0a4bdc97b086e2c1a4bdc97b086e0e6c20b82c7152e0f1a4bdc4c71c7123ce44b88ef11e61ffc1cb816115ed143e57a85d3090e12f423b850f084225ec6508966939f363426e8d9093930d9c2108a82882315c40fb833f1af500be18d802f0f161e240b0841093572aec4ed83f90fc525ce06d89aa92830dec1af48fb885206ca46ec1610405236e52e85ed09761ebc5d087c890b30e6c1e2885900920f0a452cee50a6b0cac6464429841a00ac24084d9098e10a40d88197032604fc0b544298902083426c84c9098e14d408e806509e210a45288829006e21de13682c49053390c71b8171147910a626484c71ca610a401b45358902083426c8469002614d41e345ff824e05a229ac20d01ee03ec40885bc825311c409489ce8a4b041c7134269803e09a2009c01301ee03ec034881101163a5c023803707cb097c01240c3818631045c580c1187108f604180a8832f06c40cb40c381862e8c0638c7c818702ec05e8bb0805700ac240820d105213642648e610a1621dc11e823f14a214d445283e501ea0d1c7628a871d12149406185ff010e2ad454448a588d6039458b48778902083426c82c9006d218e7a087fc87bb131c72083dc905300ac1068e61090213641a486f9150d2046011801f1c961fee298803683bf07b40ef81e880571204165802b0ff60d1c598480d85ae3ae23fdc02b059603c433ec347060519c652e85ed0a7212ec3a687d315423a644b946619b3a28ec1b78a528c83237443189731bd6297a29dc53b0381163e430842710bd101e23e8b7482ab15242ea855f046a17246d4816f17de316a015c6f9005601e41658481080e01040a1839f07860b2426484d902aa03a4706835e880f0b2c6c48079078e0e7c0d9833f02b607fc76b434d8cc21902194c81106de203218dc94107f224d20c4cd4309ba34fa017cf3f103900ae6778041027221dc03c82cb1b1212040a1839f07860fcc194802b063600bc15c81550422062441689b3114e26f44e589c706c611f462a41898a9222940824155887a398401b84d901e203bc19f81ff02a900be6a5858f173d00ae19483f3086e10f4164802f0df201040a18125003e06243388e27042204e41a6802b08122b3c7038211080d19c670382110272041c1a68409159e101c01544099cfa2132203ca61080e3cec73e847b08122974615867111b62392338c5cf03720d4460f8a5e881317b43388574880f101c6158c6d1542272429f84090b3e0e1c53844079aae066c696434d805605ce2a485d50abe08dc0828be908ee05cc54e834d070223ea0b9c5490baa157c11a85c91b52172c29c8105080e19f40b98c5b17de1dda33ecbf315421fea017c43d086e0fcc01b84d901de0cfc0ff8f35105219f40174b1589262c52194c3f302720ca2499c98d042624ca677c2cb079210f4165887707920f1c21b8079073e05a437c833f03fe33bc79e487780f20b2c6c4848107360f1c1e1887705723d1a7a4c217046d3d1e1f98139098e39840c48417084a10e426c80f101de3d1c1088f489c1338245504f498652041452e85ed0a7212ec3a681c11542114c4b98e9912f90ca61948f49095e1fa27a4c5cb0a721d3c550877a9e8f0cfc0ff86f902a921de1cd841b024e21da342c4210d09352e4168f271396352c4e34f459b0a300c6c98d8d042e0a8c3b4423399aa36141198d5097f7))) (q (ReplayFast.packedGroup 6 0x83443b43ef85020fba0cac51703292fce6c5887497e309ec15f82cc97d313244b84ad380d601b45694b7b850e2dea5e9c39f027e2c3a5e7c47f09061be25d9c48d195631ca5d5cdd50f992e8e22881c08b1b39542c64b1788462c5a5d0c41f1a512e7e5158b4514d12e2e1978b8a972f27cc5a289d497170cd450f47098dfa1c243884b79885e2b025bac4831b812b160dc8ac4968308940594b31812e2cc2048c1e903da042c04880b296633ab41898c44962f04f44ed4af785020bf2578c4d5031e0f72570c19b19bd2b6e24384231b6d2b3616b8b12958f120c5964ac198ee3a4c6fe425f8ff6097c01b4abf808e0bf255dc21d0376080a051c3a101452ad621680b0953b36841098ea4952f207c2774a7b9d9a3a42054c7db1b761d32043c0870151298610680f694bf04cc0b24a5d804e0162529cd97091a122c4854a5185720d6a520c48b1b2d08160dd820483bb07940ee8250947718c47154a31825a0562509cac70169184604c861093b7276c2218a4093b7327c25549cf88fa2bc24e5c15702850a4e18f829289bf122421384de9393330470549c7899238024d9c4c71c0124161d083e88a8b150455045078416141a299c049005d144655483130aea39d42ac8ada8827124c2a285b8830703f448240ab815614cc28884131c82060c26c419180d6019c0c8860a9357096c14741359c82059409a8414934f0e6c20b498b885e10fa49bc9370ab1261e21784168c3b08447754007800e18724bfc48b0c750e3608a838c817b02f40e1497b8922151454d49619d9a3d224a1c363070d24de2a588fa926707ec12648fb837208122e6c3670656173247cc0bd01762ed2479c4c3037213da478c539098606e460584f6839f06ec10981ce91db31a475e48e9836210fa46dc4a50bfe11c40f843ef87de0f1a467c13302d5232605d823c912f01e4166440b883e102a43cc41f1e0521de2628e388a67104c2994875883e3a9a173c4bd05cd216623e88e8909f2e5c756484788f234e231ac6350372372a1d1c3a31bb120b62628dc090532b842554821898a136240fc22300fd156e2ad8f488ff3317c5f180bd192517a62f48ea08feb0db42dc476d882e2a541f8471980ce01b4166468380d201b41b046818d162fc45fd8c048cef366c6c982a9180519c60dc82170a7509fe1ce827f078519b605780948c07180c19a83390bf5180e301833b0cf1190672980368a4f149c28043e387c611d22ffc4a507d917f6679881f19fd0b6e16b82db1c4d173e59e815107d110a65e9816a82a310b40b54015802a083c21481ff090201940a8458f81fa389a2bfc0fb01ee022c5ab455d92662732287c16b032913c61b785e289cb15fc5d04409872e38520bec217179e2a82015c16102f9005600a8313005619fc340840905020b3418182fd00da313404f846f1b462c3c1e18127086e105a208ceab10d1102637c801487cb2ecc5d58c0917050f8616b836101ce0c021a6ca51105213c2194c1b910490c6e0af80d1040d0bae0b7823485cf130c25f898a84db130c44b418985023622051c42d082d005600a802b01460a046f482cc82d32a840aac16f1591028e1cd801505022c3c1e18437082e3afc04f867c802b00543f4801502aa29ec2148407005612040c4826d1b12319c1cc826f050a09f409c81290286102409280a302d20d342648dab1ba20cfc47c40a3903221a441687fd042e06e42e783671682028c29d426d831200540aa8a7b085200ac39982e707920b3409c82b904d90b9e53d840704de1f4c3c687af06ce0bac2298676831300540aa8a7b085200ac1fe8189059a0ae421e873304da04e4194426d880e102413682e706ce0c6c44a88ed1a8e23c218dc7e50842176c2df85af1bee31bc550898683130ff400a815514f610a413781890fa60c6c1afc3670f5d0d364e588a7128a26f42108aa106ce376a18dc78d080e0bac22986770cda28cc62a8a3085d71de43f282171a150b9e4be88e51bd629c2136c9cb114e271c4a284210372123c1cb842705cd06262038819109a21a43fe887510f20d9c0dc848f072e1154168885682d31024567867705a619044d94155802a10a41cd897b10b20f141e182b9058604e413780491d7e105c216815511ea28d43338c8701321c620aac42502aa05a410b877882d319c446d8a1282ab229c79389451c121392051c0d1012e2b02031c9cf1b0100be03683e4802b10a4015848102aa0054341802f1b12319c1cc827d050a09a40948143003604940b48e2d1dc606241368dab0286049400d826900c637441f0833f03ee028a136c4d5006e392c5bc41898d060a5c0c4402f802a055451d88fb005626ac1af884e802b0554214802b090200bc6c48c67073209f414282690252050c00a801b024a05a47168ee3084a3524108803703120cfc71e8dd9159a028a0c4cdab082105a61638d88805f055447d802f06d212b4294402f8aba3184772818908522bd42e5857d0a72055451d88fb005600bc1ad82cd067e0b3c137816905d604e41b3826d0636085c2c7431b913e2a8418d426d95ea17246d485cb0a721db2017ca3b02aa06244b98e7b0aba31847728429069a2bd42e48da90b9616d429c82b904da00bc57f81390eda085c28783670b1f25e41fc894e8abb10a40aa833f03fe35ea0c4c155147623ec0158877059a) (q (ReplayFast.packedGroup 6 0xcac3ab459799a2165c4d5486f8cfe1c0c4f383371485119e233847107d1138e271886f084229da67fc2c301612bde57b846f161d08de068823699fb0c7416a836b0bd531ae247836d1c15081e0af8206974311e45d0430f84260c3c63f4c3798d63ab2537c64912a91d26537874895ab32ac45a4937842e2b521c4c59b0ab204541c48e128c3b0db42e743898c3a0e2211bc937046d2e161098da50b9617542a5855f1b42066411a40c5970a031461b4ad5846e2b542a44cf99b2a1e1a327ced30c9d33ce04a84d698ff084c1024c43988623e463f4cef842e1dda209c2130376104c0264c31834e068c682496b83fe30c249fc139168d173e10b8b0088db24fc4b5445f88ce117c2368473119d04ce238846708da11cc09985ce861b0b541b8830c99cf087454d4c55891a121c4904a638cc2298a18bc31718a932fe2488cbe805710840154cc188de3302655ccab0a8d323622d8c8c869b396c1a64ce5898e2ca206ec1b101b9338e013805a99b30c147604be9898e2fa222ac47b08a9111e23e8446979313045e442f188f60bc2660c2dd1b55004e26a8012996b108477f417f884605fa655cecf1e29065e1058196994306f46e84c4b87f6312a53dc25d14f527764ee89f106de27aa64fc0451c31148e0dc8522991b118c23884691de9321e04f809d09ad31f61098498988f0a0413f83c308de0e7c1808aef188d13f61b784fc98db10c43184c5b814a316a634c517002931960d88ec7032d31861068ac698b708740dd897a98ab0d9c6504c4d82ae04da24cc1bb0931311624882171c223b347054b5588ee2d52620c3271e45092e105824a987300241378c650b9623c42e44b41827a2cea507c41f084620aa4e9c4a303d22d040f646f788f211ec4ea46f587420e940b546eb8d260c8c37a45938b261bac4e986f7064a283a61ac2fb067930ce24f83ff0a8e10c463c81d907d130c602781ec985f32e464280c117812bee23d8afa8b1b16342774c2786d21432565c4771595309626181bb029d2e8e211813d0b4e14e45d183b8959f0e442218e69082d2ac6567846f1625209610b8ef915ea2c042ea83810abe3d22209c4130bda17cc29c854b0abe3ab47a48ab11049308e71a8af498430c7c3024c1f842e2a6a60dca0b13f20c7c4f44ab3804638f2064c0c915652fde0dc8bf68bc70d8c18e85e298330fd42448e808b1b091c126433d808e2fe41444181885e18c201dc18100750a3e1c18305051e163419e4c09894213ba603c213043a2662568c04515a111262df8449076d30162068d3b04052fae1058ac692071b7c481459986da16625ccc66114e52e5601181649707128424d840295d30b0c5744b7986561792087c10f0a8d2dde23e8dc48ff30a0c18047b389161eca0b8c171184e306c0b78c2289bb1fe426e8c3501962e6226ec0c5017e2e0a0f5c46508e607aa125c1b1049509866018c0709ba2faa028c05104c12d4e068820106c20ae46a64b51884a23a2586c16115752b5e1a382fe8c2306dc30885cb1b4d2b3e161841a944700946d18f1094372b3c50d8a22849f01dc14182cc82f336f40d94175841a093a0b8c1711a6605d4674417182f205c46724261824a098201dc03b1d7d0f8e1cd83c6819f097406743df87be0f8a566c4eb08c6105255cc1bd1aee3742549c0cd00b129ee13383008317062c6ec426184c22d42502cb0d11f5250625f8940938b0ccc19c8a1e935b1ec410b876a92e3267c10b895a92d724c44e28213130924fe4b58907043a24fa4b5c21b042e23f22aeca250ab9251e6d28930928313042618970920b11fc0d881ff120919a65e78668920b2f3c1598b4a8d271e4419587968d1301e407b467988fe2a4a33ac47f03ee2d4a334c3491695197e2168904800b001414745f186f2183c03f41b58be212cc0da83408cb3040c08f464984362812313c96b1242084c4d646038e7634ac3c341b5836a0dec1ba8109159917c60da84651bae0dec0848b128a1b04542868388836b347c2178b7918ee0da40da41438016006c0a1408d8be20232116c06b083e108c32680a30c910286313806700d203cc301801900160284116862b0cbd08b611683fb0cb1184e6d28dfb1b41180e301862700ce01a433486790cea184c079467986c619e2334c6030c4e08b400c800b07f618fc05086130c561a4c1b186908c7f019c03480f28c7318e456986328c0708b4301863f0c56189c116806700d203cc6048097128219a44bf868892830fec321842316ed18fe31380670032002c03480a101e518ae14087188c4f01ec08f820d157201b403380191e3a39dc7118e7f006e19041a6461b80ce01ac56b41438286319a30bca7b0099184e6d78019001602822f1c36b0bc5183e03d806d00d2250220ec06d00d610722dec46708e20f9a2adc1b90ab508b631e8c19045a0fcc30b84c3093e01ec00c800b0c1e11f40dc8613012e02840e18daf1d0e1504315862f023e083c1b184b30c16134c2de84230c65184e03d806700d2251a1becdaf06ed08b61168c1903e908b660c83f318f212d4602807b06fa08b430d86130c7e185c315862704262e5260cc3f30c3238aa2dec0670032002c00d806901e630242de80a105f60f22604c20f1b71089e03d8e2b044d18062338600980b01b4034846506c113f610e84fc97f701b4035841a8a2f) (ReplayFast.packedGroup 6 0x1a843c9836306422bfa456c49b085e165463b822506ed20de2fd88ad103a04d441b48ad903a17ec456883783ea31e41f98836915b126c2178595155a31da41bcc870e451b0610986c0903b13145ba84968ff30dcc57e81070be91fbe0b08b808bf717ec378c4970ddf120c2628dbc8bf717ec3f786f08ddb0e4c2448477187117ee3f78497098a17ec5ba86b68bf71b142fd86ed0846364c58b8cbb07e632ac37747ef903a125c3fc84c516ea1fbc4cb883f152e22dc4fb8953154206e408a83630a7a14ec4f785b30422325c09a8ebd140e1094419c16110f1202e487836312191fbe2628b7510de0d1c3f7880b106615642e58da7154a27444f185470422384c4c848338a7216d473884c516ea22c416b81351642388c3a580e702c20a4415c8360901722144a7894b027a0d8c24586291ae225323f7c7ef106e20cc405836312fe35c441a47f9892e20744f988b306c627b44a887f913fe0d1c4f08b21012e25fa455c327129520e643f880111ee30a409e8e34903b125c2628b75107222ac40e87f9084620fc19c8836903b2654211881d107e20dc456880a932b26544ff89f312a222b608a8c10915720e443784c5092e2dd442c8d8b1156134c2ba85410b96369441f8c75116d22ae6c58b5b13fd20e6262849716ea22b443788390846372c40e8801107e1fbc41b880b085e128c1c48ebd0a72084455083b314fd20e64ca89ff122227cc459883912a2128c08a8389084214e44fe8aa1115605ec61348ad90de125c42c8aed098a2dd46c585750b96290452984a3115a265c45b8aff13ed22b66d388ac95db362c4ca891113e6128c5764a539b16294c4894a419b16254c520894a9853244c3688da712151fe64ff8c2913e5025604a87f90049325e4a989970426244a643c7990e7a1da43ce8c47837232d260cc221044f089c37b458f8b1e03e21c5c36b071530366398e3f02722f2604b823896ff09bc5a2cc0b139d2bfe23c8d8b1c762bb409e86b695db15d41c4449984260454707849895d323dc4058c7b110908e659f82391d6d22c64588363115d2b56718874a952f2a5c45b4ac1841e39ba54bc13d107d288e0838eb0800f001c69f42dd800e0b724fdc00719e527d60038c9e93d7001c643458d800e16324f2c007188d135e00384d68a67001c29949d7800e288a4eac007192d24960038aec8be3001c2f8483d800e2a5a418c0071e41207e0038ac08def001c40f402f800e00ba33dc0071e6d06fe00381be8ce7001c57f4571800e15c20e6c0070399190e0038924848f001c12345bf800e3a4a03fc00700fd009600380248a8b001c6d145238a8a16b224bc791098a148c59487690dee1e643cb84971b960d9c2df8d8b06ce34c439e45bf800e372c6c58643107a20cc3f78f21072a0b440dc8c0d1075125e24b8523098a2ca409a45238ed219cc24b87690dee362c6cb81350cf6372c29189f7107e20c445b45239b161be42df836713be27d445889d105a2122c1ca85228b7f372c6c585bf0bb6116455289d113aa0e54456848b13ae02845bc48ad90662e3445649d79b160b4424584f716f206e41f98ad493ab362c54189e493a318144ef467b93fe27cc4fd8839116627f41b384210cf504d621782c3026a2ba21f8ca8d07e122d6003820d1a3e2c6c22b881f0b2922ae217805f09d608442518b7f122120c61b38d308d83058460245a9846a057c0d68e94892f1e44360847f098a362c6e087690f32125c41a89eb115e108c6dc44978e7a20c43914203872606e41098497196616a42ab854d046a06641014831827a108c1b28db68d831b044a4867393aa27646cb8831115619cc0dc813d162e30641f98cab13ad1b066cb86c113da27bc457883513d6108c09e89d10656111a360cdc51b2e1bdc6c58365116a1b3c36089fb084634c24fdcb4513e522d669288b5084620fc41b89fb106522d61b28d8b116a22dc698883e916b0d946c585bf0bc211642cf8aa5116a2f246c848b5916222d477483869a4b27fc4f989e113f70d94302836b1be119ee33d8d8b1a4a2a646ca89fa9b2f13146e089051d6e3a54093816b000e083c2628dc1120a392422b842f1b2e16526e5c423083e20f23b6c3a10ed937164a9894d06ca221477686d6936708344d94db9827a274471d4db79b1638ea6d5c319121536761fa879a959b001c2178d1f159a105474984630b29366e00384a31d7a365e74984ea9b2b0fcc6554433874210cc76d4d938d8a04f43764d91971a20da6c6c1db08e934a61cd898683b7001c0ed486f9a5221ba6c5c4c30ed130262508c0909d60844212820308a210322c7c58f01f5360613d82fc8307001c03c8b3f030603e212bc25704e918ee04c863a88ab0b4422a4d77844207c2175c21305d636826abc20f031d355617d8f2c9aa73b6c2378b04964b1e7c3ed83f70fc1297e52f841a85e30bc40e1844d08a62c926a8c39f024a0f126a6ca6702c225da6a5cbab0e89351e24186f916e1350e72687fa8d833ca43604d419c9a00da310c621051131562458c549a7f368c180427985d200d413c42dd85be0b740124cf388de33ca69dc041029134e625e84c31319149e06a852700ad0ea61d48163082d28fe51f8a6a9a6f3bbc5824d339d9207c2698c13d1c7534b6785874e9a57378404340578052031c02b4d298cfe27dc19086f094ef))))) (q (q (q (ReplayFast.packedGroup 6 0x1ab2294c281166d13761e483c308e2118c27981f088cf02841f983c904fa19ca22dc1290789104e253801500c50eb657a85d50abe172c2a5821718460554708435586c60d9c50c433d885e366a122c423083e21ca121c4c306a907ae0f5804e83bb28fc5264179938a1aaa09bc11d0499018e031812398963674625879881871b743b4406380c6048c2538e7f0b9e087c061869306922a1c09b8145067a04740ba817916c62a8c6448b02826f087c2b840c38246173c10f83f3094a104c03180a113d604740ba8c611c4a10ec01b8de707cd018e09185cf00c6040c23340638246173c10f85bd028a04dc3498c6d0bfa2bd42e58539094e0d240328a87094a0fcc0318425087614a41d68243018603fc07e84dd06ba09146d940c38186014c0ee8cc106b9090e29a86c50c2e0dbc5d58aa080c72a1c1f98d5b087e018c1218af307ce116c26c45cf814201fa2dec1370d26048c63685fd01420fcc47484251a9201fc1088571823a141a233c109154d104e051842d0cbe23a454a43e99b1e1d0a09bc4a70cfa048c25380a1050609ec16382cb037e2ad40f28145026e151456b4137874a04da0f2c20b18c904de0ab8e41026d0786346834c8267120c2a289d48247048c238847303ca129c05081ff068e3ae413d86d08247048c21885fd084a0fa41b4867f0a51048e0f2848319f20fcc209847308ce16f40f081d5151a151c55a8133024615a61ba837b02120d82091c5fd15ce0eb46ae812319dd104e0f284a5094e0d1c24184a701420fcc0ff867f169e0fac0c583e687d711bc4f582fe87d33abc0f28483094e02840ff83470cfe0fa45a783ad12e60b5c59a86c90ae10fa625381ff068e19fc6bc43ad8bfa22cc1fd8c170f99079634981e5084a10c42fe8d4919f2085c1d643a387d60e8c1f4418f831e34ec0c941e599f2129c05083f30df232ac2fe81e506d22c042e783ad8c5215a430b83ad082625da0f2c3f3094e07fc37c834516962d3c37380a1195617f42528d5b03c20794649818b094e07fc2fe8f431af22bd42ea855f19f235b418585351c261ed2373c4a507d6119c0c546dd87f61dca2fec5fd0f411b5e1b2836712d917f61fd87dc84c31fdc3a5406380c6098464485fc8da3120c17f86c91cfe142c4ea46c9957e0bfa349c6930d8f0fec5c546c58d8a0fec36646b7890e0d8c400462992e20fec4a446178dae0fec36e45f993ea0c022b4c88507f6223a29ac6e707f61c021d9c3b30d8e0c9c45d43b386320ccc36443b1866a0fec38543ad8a6a0eb41b3841307621c1436c8ca50766308a1d6c535075a1bfc52284870ad10eb624585f90db6130c168831908ee18141d685ca8ad3026470186291cbe172c1da84530ad10eb629c81b915420eb40a745f985a2026424586050b9615f417783b50c510ec630285cb0afa0ec2223c4c3108d0ec630683b1076a111a2e6c1570bfd104e1b38d0c87032d3462e4355897e260a102c1391581080e10181f913fe11e44898953092e282c10e8493041a27dc10284831636281c20f8837158e27ba102c9ff116e362c4ec8367040a20fc54b84231c7508160d884971416087474a8eb702be04e4562420383f227dc24b8a0b132e254c48989ff116e080c4ec8205083e108c503883f061f131c5ba4205916e11e410e8493106e08144f7830f07023b4478281ad02723adc54b420388f208746c58367040a107c2118a07107e083c03c835513de0b0c55a8a0304060b3c168841316090d561aa836d01a22ffc30b4205892613f44f341f983f2125c2e68205183624743cb831f129627841068483163637fc1ca841f043a0ce424384771b161b142fc88370d6e2fac3744205841a1b4457a85c91b52202c3b4821d10fe1e5c3fa8205043a2bd42e5854b115e308c63d8ac9027220e441a480b958e243c243890d101620061b68ee68da308342418b1b08ee125c6c58955140224544fc8a09091a107c1ca8e030b96309416788b918f638bc420836317d627c22e6c69310021b442e68af50b9236a43cb8ce70f2521fe57a85c91b5227cc67389e08b9b07e440086d1091a25444a785cd10fe0844458487f8a0e2ba22e6c94f1292044c2e6836f129520060fc84971b16245448889091d3a243c57a83670b9621fc10888471002141c0898487121e24242e6836f121521fe24b88ad122920e60af80dc8da3125c3d041f9892e0fc40fc887f115620e443786d0916727741b6837113bd22ae24b83f103f222ac43f48b18526252a455c9350dae22ac36b8da50b92150c4a580a5162a221243fc49713322554379887f064e27a243fc1bb091a341c60880bb1cbe22e241cc99305262642368cda50b9617542a5855f15760664708441386d2104a324c20f0d1118ee199863a83f3125c488822907e2245447b8649090607e45a18dc110711926243887f1212192431d86d0915b243c149890a840b08746d48e85040a16e240ec0a512f508161b4881d040920de1b68c3c861f185c1878369103b03442fa46f19462361a324cdab12110fc61f8890107e2301c49a43f194de084c324891481630fc405844978de2125a2fdc4791a69125e24b85fb106e0b5c40e8799026a1df43b48dcb0f2e1cf439186a10f3a06e409e811502c214ec78482110b6e37f42128878906f17ec41b8799103a126c456877d0ed2372c3cb873d0f2a) (q (ReplayFast.packedGroup 6 0x1c3c19b831d0e051c3e387832514851d866b28be3054635b23a4cbb5178a2ec2143c287013e2c72314c62b050218a238dcb4909ae275236ec8cf15811a4e2688c6f0d26348a366c0db00491ad61a38b208bcb122c18f85e4889312ac2e584590b4e1122342c39516da220415b461b8c3601fa308c7491e020d94526446d85aa202a1d7c88706ce223208cc4bf08ee316203bc67f00ee1d8408c83af00c6123425485d50abe172c2a5853900ee1d2c639873105d61dda08cc0770e960ebc0318118875f1e2c03bc0770d360ebc03b806308da1cdc3a8889b0ead11b6031846d00c612bc2e585390e6e1d447568849154111b63ae871d162e1cda1d7c3af094e03721d7c06300ee12bc2e585b50b4e1d7420f83950f4a07464408874814b0d1c57b407780ee123425380630952172c29c854b01ba029409c8c7308da1cea052c077094e018c06e848d0952172c2a58539014a07441d7846d18021c945eb876a88db1c6c5eb873881730d1c05c43af8d3a1b7434b41d180c6123425485cb0a7202943bf869f18021cea052c07707de2c3c04f809d0c56249203bc077014a018c24684a90b92150c0e886cd11990746052807700c6046424684a90b96152c3968bd70ee5046624684a90b9614e42ea855f181901de0528063091a12a42e485430b96152c03b83af023222140e84119883e1a1205cc4a703fa310442580b90c6e26d408c43af891a12a42e585391c7e31d4444809703061c9203bc063014a123425485cb0b4e21d425f8539075e17242a1854b115a01dc0e8c6b518fa1ce2052c063091a12a42e585a7014a1e1c30182b6814b018c24684a90b92150c45789a911421b8430880a5036e1bd423681d0915f018c44248ad891a221625485cb0b6a2212308c611135122ae0b0842710f1226e04c8c94911f108441a4889883e36942e484bf091a06dc1728c5c910b107c690839517e6220609c887f84de1fda342c5b50a96018c690839517e604e413787f70d0918464cf86111141212e62085bd816e18dc07f85bc8d9b1b3463e888e80ef018c03b8684909304e404b83ee875f313c13783af16890e7623e88f28307083c0c1412382462c92186c49106190e661ce8398908b0b64788484188fa23c241fc4bf15b9112623c84488bc713042f14839897a27222ccc3630b3120d61b38b78901711f46594807898638ea400c5311c011b0e31589e48d6b1ad45eb86c28fef2b04792889680ef12bc2e585390b4e12fc1ca8b7f10e9012e03b804a85cb11dc1ca8b6d05ca13da3f8ca2d06ce29aa3f7c91906ce249a3efc95706c625623a4cf01143d1c2e1b387cc8e0b238c1b388c2866729dc19947018e2e1b5410d86e08deb13145ba41dd982e0772374c48d091224b2373caa118e623f236dc96f06d62592369c90509b11a163a5889b11121fc45eb88808c9726dc1b3899e8c5311bc314892486671b4c19989168bfb12046de45cf937e0d9c4d243b18d0a1f52197c32f100a107c403432f8842108c4974295941e335c4e1427f884229e20a8c963064e1b6a094c84b1092108451440af83761fba031c0af01420fcc4f28062815f02bc253806301bb1204416801480c7018c09140c390ee0052057c063114a018c06180af1b161d24772812307e6313c09c83c50722273c16887928187018c772812300a2129c1fc832f0e5e1f7c3ba875f0dba31a43c440af80a21d52031c3f300c60a54057805103f102be1f980c3015e173c1fd812919f21f342fe833504fd02be02880af07e6129c03180dd0c962dd4235846108d23ae457983ec81bb23a410580dd1c46054459e86f508c22aca057c3f3015e030e14a8062815f0ec41fd87470dce123470185cb0a960fec39687d9018602bc0b085fd1d062b22373c3fb02511b2624384e0895b06b4256406380c6028441885f880c7173c03141f9894e07e2031c6c900c61e6236ec1610c25018e364805118aa018c35546c980a2129c363c3fb03f1173e0508d9488eb12340db80990666397a209ce3f162a02ec607427f95ea172410d85d50abe150c3a38ca3033608d2094c0510eb9018e1fd86c700c61d1c3d481b71cc502be02884a703f20fec06180630e8e1f64396821d02c22f6457a406380a21d541fd875c80a302bc20984c516ea11d42098063015e129c1f982690252128c26284810142145c0ff827f00a2274a23ac0af00c60a043644467898612fc40b43bf9e0e21141b2885a873309f41e142e1894634cc75140fb8082011407d425d8732387412e8e3c815f02bc050841300c620c425184c50902119c1df804904fa06fc23a82e10a6b089403f42e1894613bc29a82e1003e056c76e4535814213761b9807e88cf119c11285ce88cf028441884a309de0fcc26e810d0b9d0e7e08681f0815f028420988310e92129c19f8063082602bc050883107e6229477283c508ce0e7c044853503fe3aea1cfc4a70142104c0318831073e056c238846f09021b72057c3f3014220c41e2839f02b611c425182211d4607c469980af00fd1b7625184c51aee25aa368c28107851b261f983c88d8b31bc349c36914a119ce3e783670f5517e6253801484ff0fcc13f848101420f0c237846908c617e20f6c0af03d9197e0f080368c5302741804617941a1ec222dc47108b516f65f18c5f018e331a2b8ce5d1c5a0f2229ac6a107f2) (ReplayFast.packedGroup 6 0x202e0ee880a8e0f04040818afc82cf059c50e40cb99960aa45d640c58876207a05fc707018a032c05f8b9a8097027c02546bf904e1afc43246398946088441a8ea281231194048462f80a20412311c0a10c7218bc447862291cb10f474a4761841e2dd4563876091c711bc5bd854491ab132460a438b89820e2a416c47f105918962638dbc87fb1894206425d894a36241fe8c6704ba01244e548c785ae13242418d691c650a666468299078500fe408803e917f11f43a348ad82b63bc4027428584fa0a140df441d894a107244bc5f31535221e1378e9a909336c416d47f594660d9c538435f86be1f4a3d2c6090f4e0d943e0460986c618223d1c2d7194219d23b2c48f09221ee23b0c37515111d463bf83670f09112626684d10ea21d143d387b50f9e11243b8475189a20d9c3d887a30e7e24544718b9d0b491ce61d58d4b06ce1ce445b44498372112239cc13d0e7d1c363a5813d0e6107ae24f847f03d6079a274c4e90d2d1b2e1bb8ea28d7b0dcc751421f94e60d9c51a4137841a087c09b409188de11cc048467b8582225a33ac6410cf60a0c04f83028cd323941b388c48cbb268c1b389bc8cb7108c32d444985a21122278c4bd09e1196e09e88488be32a3457982cc8b1f0b5c3454449892a1122025c2830095141e5898b0501b217c2277c65d06c6196a274c13d0d31112623c8b38883b326c04481de848326bc120433b91ce0d9c463432793420d9c4dd42898ec22ad20fcc4c7089101d604b8182801b01d4006400b80160074144871883ef10bc2ca85bf09d5047608e820f01ea01dc26384a7075607e41fd81f70cea13620fbc079041e131c21b843d0806107475b8b75124a181c193411d8756129c07a807709d207e41fd81f7094e03d41d5807709d207e41fd85070b9236a42e584370f4a057c19d89010ea204745d1873883ef03d411484a7075607dc6af8167120113a6456842f1706221c3d2433b86760cd43b286cb15b61af20b1c16315810c9e1078b570b1d09064cd8363133908fe24182d705862bbc5898b0501b6076c76d84e71221054646a88bd117d0476395871d0e3e08742dd87f50e5103d607a8063098e08342538e23163607ec33440f58756047407a8079041a06c40cb8beb1d2a049c006814881eb047410684a701ea388c6df8aef1d72371c285823f04bd03d6497811d0906083458d84a7041a047407a8097049a31540a884a90b96169c12088751b7e094e1378eb881eb03d451182db15ad0936377811c82a3129c0a8870d064e311c465422f9a7a08346f98dc300f22cfc530808b045e149476d84e91609052e74a8e571d6d0476106814b023a092e739807e84831d2c5d18c37102d052e0a58c19125d08be126891709dd052e106822f00f2094c125824115ca3a5475b8dc11d3e049c568814a849708bc253824a8a0f152425784ab091a2482129c22f00f2298474f8506845f08bc08e8e2b00fd09362308b90845f129c129820d03f60934720822f1446041c557803f0a16007c26c8159163e068458442539be6083449c8935045e0474759825308760b2420a4939926a08bc08e810714c124d66f98bfb125e24ce08e807e925f083425389329217242c5b3492d9542205a495c023172506360c6857e90e71bb4439492192560c7c49046df841624922ddc5bb0dbe17a2026cbfd0dbe0132492c2c3165a117448ec35b06c2245e084807e849707ec12546e385ae3b6c58284250dc511261d089d48887057c799444188ee112422184411a6924563d58b410e4923c61d288f09227120c58d464185b23602070c4c9098a372401b8641069a03842e14095908a0252488c4c714bd13f624884fc921f130467e42e184420b82486c47f1a8d242e1518b628bcb1794469470d9bfe1c32484c4251e2d240e02885490b9612f44234761951a1d82480c7350fba2c5c3a748f996361d2a397c13d0e5d23de2648daf05ae2752479c2d107391d9619a8764801b003404f858e91e306f462648359db23b240f34765864629122c6c221094616323a9c745106a1cfa3a8c7530ea21cdc5f7876491d313242fe47398e76184c39c48e3935a1dfa461c437058e2c1a45dc3f30bce018a45cc4c71b1922de39583670e490a9621b82a48323019c0c8417180d605c20c8c233032105c6050806702e122ce2188411836610fa0b8c17103210c9e193841081630e8405848b182c2342c733883e867312340dd8ce082a30ce40a846d988e227ea35cc395072e1f5a19cc339063e1b62193c6b90d7a0c9c42948af996e320c0608bbe815f108405748ad8366262a454c3f315d6018a443ce41085e221c2ca489b98ee2ab46fe488d898612fc4c4488986e622a2443cadf09d5221655684ea910331fc3878da090df057c558476d86ce25da1aac355149e0d94510470f82be034455846df86d210946a946818d021db45c74565985626321ebc39307ae15941dc43a7874e2e5438746278c4e240c10e86df1271212e5cb8b8b173d212623c8c5090173aa452d470f8582106a345c37b06b919863308b9914c60dac52546819886031c0608c3a854b1a0434582a50e1d1db647c8ba68de310b455a86f101451d86216876c8e0721bc33f8702879f2a143b043cd879a0f3c1e88d72879b344c1e68d1c8f4b028c4d38402882f105c20c806d03b51c3e3458be68e07))) (q (ReplayFast.packedGroup 6 0x52e5368367145d04de4ae836712f103660b987708073014458b40098f4a00e445b8009036204dc12080d9029504de0d88039001222dc03c820d0c1e04dc72c80d980f2083412486890afe03640ca4137826e01fa0d8c00903a222da01cc8b7001206c401c81d183a2183c36f41d1845e34f449941b1801222dc13f81b1143603d43084039916e002401c8de31a7a11740bcc88900fd00e600488b704fe06c401c87f101ea087a01cc8b70362002401c80f50b8a124c3fa8329043a07441f9817901a2171c2a985f316a213820e8c4d1116e07440d8800901ea171455d815f053907461ca854d0a9e16842d981d1056d05e630788b700120834344824705e100e600488b704fe06c41d487ef00c6121c0bc84a90b96152c01c83998eda256a178c0091b7e0d7201cc4c9041a08742f483691576171c0af80d11d2a1a241ae845d007109f64708367118109061068e730b1906c60d8800908fe083417841b18012305407cc0790362396a026c0f902be1542004c27d00120e8445b4009801209f445b839900f2013410783bd048204e475b8905165a1e92120c4d113b6090445e43bd8c12083c26483cb09a2276c1d94241895e36d41de400984fa1f4c13e88b7073201e402684d1077e09046cb85cf090e15242e585a70b6a1a144dd82c31d362ad4137800913710f2e09c86d31d6d0efe3b8827d116e365c1df43bd89a20ef44438132877f013410386fb046e239a103c20f0a9224dc10b85cb0baa044c2a5855f0d12081c11a43998116013432583a9073225dc1df88e0840f06b406882071d290efe0458179046f06e42578c95179a08dc2ea439986ce365c1cc43a994560d9c534404d809a0e8632e820f0cd20ca41008d97043d0e1675685371d0a06e41078ac11d6e057c0d68209109e034408986888653257c1b3897c85bb0b746ba8024809b0144026808b0d8e192a026c051009a022c08e8610809b018c028808b1b2e04743f787f1070a01344bb85ed0a9622020a7c1b9042e133426884cf091e109c1cb8bd1180a17b42a5814f06520b3c5a942df81b60b7c58943998116083c32587f112b60804460437b8eae0d9c3ad434d821a0dea13ec47f04fa0bc459484c9069a1b5c3ef434d965213240a88b29098a132433382410407085c10142f1965a0efa13ec20f116d058e249821d09c217b42a58abb0e1e171a09fc4d10d8a137a06ec89906ce227a045c481006f083c03c8037167e1a2404580dd1b8211a40098811078605ac47240dd81ba0e6c5be8ad3027e058c01240dd84fa19ea01bc93d00f2083c06e8e010802271c5728399058a00da13fc27f0802037213fc27f053b06c474a427f927a10a2131c47d04c62ddc2698113035a150459f8b5f1d6d08de09c855f1791080e10180971d5a14dc29c8e850ab216a4564420380f2083c59f80f9022608da100c21700f208042ac85390a963ab45fa88fa84033d247088113035a1a2475b80d1127d065e23d82f0831b124c10e8836824f120c31240fb967a117c751816b1c8207c408681270c86065a061c47d1a4d00fe30380fb018600fc0a440c3831a0512039c36f187e32fa021c60d0afa3272018c25916b23c4c039402f86960dd2010c3b302f22c5c42140179b761f6a008c27f10e100060088023098e00046e3803102b228e4010868d02d6005a010c0110042008c15c802f152229f415082c9052e10f421b834d151606ac14e40318022371c28587690022371c01180c307e6056451c84c908d2118426284c70406164428f868d00620a7451e8de715220fc410083ed07a206c402181611075080e0088dc709aa132426284c700420074011816b147a1d543ce87a10f2a058410e8723053a064c29285bf0592170a061c0111b8e030c101829707fe1d543cd8769098a131c3ce87a1084e087421a85668187135406184010ae20a5a0aac15509f104c60988eac865b087440e42c186ce026419683890a7215f416042ed92c2307a16cc20b10ed0b060e1845305d9069621086c0820b085c1fa8bef034a0412116c05115b507e60318b5482830e8455a8a8d178504fe0a0813f004907860fa849f03fd055e1b78c448163352c08a860281470454288400d904e003405884a5014504ce4ed8ad4816303d403b40a3801a120c25380a309920b5c6308daf15de01dc05881e113a902c60518daf0992120c0068c6100ee1e8c16b839113d60c041378dc10265028e00683cb014611bc1c88df301620fac4f5830104de060c099c313001a04cc2118ede82670c4c2b988750e6102c638c8e8704de083c1168941016217ea051c3ab0796129c051815703c207e4035871904de34bc560813283f32bbc24189d50239078613d8eb882af2bbc6e38297086e10f40ab82c71d71055e01b8d4103c201e40a283dc81470b64239846b001a120c1e5818b058a093c05185450e3209bc17c8183026708b422080b189de2c5c30540a38906047455c8157086e17fa006c11d07422fec2168ab501463b6c160800d152a02c42418aef03f100361d084c70752083c006813281631194058482780a20472405cbe117ca0d445d441dd9016077452440cb81960a841578bae8b8b246c1b3892888a3107c23c8ba118a6171413781390b661fda221c45108862b3a314c629161d0f6e1ed829a800b39ac72a830b000a048240fcef10255) (q (ReplayFast.packedGroup 6 0x39e416580ee814f38b4001c0b31a2a053c689825b1a2205442958519005a31240138003190a020c053816300ce16fc10c8d0e82c702cc1664003821a000a0a8c5630aee00b462480350166345415d827706960eac24b8374829f00b4066cdd9053629ec52a833e81670334059414b86960b12066c2c700ca03345468e8e819b00b41638c4900ca2f04688803501990486090830b0a4215b456c4137810a144c28d40cd804e0332085cbc119ba009c1ac8d0881df174460e40d99c5a3442066c5dd14b902ce1648c1c805b02cc01685931a2d02ce0168340810f009c1ba87091a3100b601680871a262bcc5848b0b05fa1194239818a8157198408e81dc810f00b43208d17010e344459a80aa810f02cc65c802d1a2e0b8c01382c70502345412d80871c5a2f041538497051e0d3468c4087858e345414080b3197200b468b82e3190a021c1538e2d1781021e184825b004e125c14789ab0b2e34642b5834b06f2377c0848087195102ce0168b0b01660a047118d17004e38b45e082a719b6125c07e81030de617d437e8d188167345c0138d11166a374c06f8ec31a3232a464283071a563362016c2e305f6344473f8bc1005a0abc7478d1b068e0ffc14d40ab9bb2344c14f879306120c146428de51a3100b6016802700b214042b1825704ea344c12a8dd8811310ec6844027804e016e21b843d1a3a067c684402780ca2f0468d8027055e0aa4688802b95e6344a013c02b183a01945e080270bba338a015c02b197203bc5848b0b09b100ae015803180ca2f02015c11300aa031c6178c49011200c401580b5083a0a6a015c03100aa044c0668d17018e3124617802b0216022402a8d551a223a3c05a81e9093e0d0c1718d13005a02ac280805a8157158c12b402b80aa044c015403180aa044c0668d1701b2031c6248c2f011202cc60e80ab03c6037406880308157015408980c7189218dc6174031826e32a468780271a3200c468a81a31a0a06740d58d0901563472059c0550226031c6248c2f016618dc0858d0f037a30c46878165030a067468440b3985e023c05940d9997203645e041379aaa344206ec0531951033e15682b1054e344468d80cf1a25036661780c71d963122015cc2f018e177c6244021893631dc56f84ec801304dc06c80dd0012052c5eb802b02c22a7401085530be6053c0d681bb080210fc2128bfd034a0e5c19d84310e09037601580dc804304dc0e4802102a201dc1af414f81b204dc004814b02c22a740d68bd70a9e16cc2a685a10056134413e839510f2109421f83f303a20ee20a5c02b02a21d2a015c15102c6053c09b80d9037600840a880090296192c0b0813d18ea32d429e83f3023616cc01584ad10f1058e0b9814f01b204dc0048bd70a9a37dc0e88aa0829f00843a8800901b205fc0b181510f4a05cc1d8814f1bd631c4339417f826e0724010815100ee10041af416380421d4409b80d903760544010800902da05cc459867302c20e5c54e84ad03490546004816d02a204d43d241518f4a04dc06c83b1058608740b184251aa610641b4815f0b7237bc55d4137826e0dea0a5c021064d04de09b814b19220544028835e8297052c1f98151801200841d8835f01b21d442a485d50abe06bc708414b87e60ffc20081d1043e00240b68021089104de09b83f300a23c3c1af4137836204dc64c835e826f04dc0a584d103a2087c59d85ad0a822a8406c414b8e8a0d9c39f4137826e1c1413e800902da054439c84330e960adc2d285ad0b5e065209bc00909a2087c09e824706aa1f8423f813703722a845fb853d04de046c0378cb5029501be5968e9b00de03a4437817e848f03642688009027a2a8429e85ab07720e440dc8cb5048e10cc3d2424798661fd20d8c00902da06c412386730dd6097406c81d111fd091e24484ab0b96152c29c80090f4a06c458b8021099a1d4431180d915420554108824189ba318a104c3fd159106c6004816d02a206c409a874a836306c42e585d50b6a06520d8c3b3095d06562af800901ba065410881af0469065600483af02c213442a38ebd12121c1206ec0dd0043065425387a5041a00240b681b100a20904596814503a200841a48b0283a300240b687391a960d9c3d441b1832a03d410481b10f4a002425384c9041a38e41cc87ef0fe2091c2128cff00c607445868e850b92212c750420983621e94004819509a2145c1248063041238ac07a83990fde074424681611796152c2da84dd1811082610686bd049506c63d2820d0362145c124820908ba2082104c19500c61e9400484d104fe03d41cc87ef0dd207440dd84ab02c2172c2a585b5041203441b082b9081e0e5c5328367144d09fe0ca80630c620364339842504fd09261618df31b7e106c79581cc83631e943078dbf03620b0c48e41b18f4a06540d884c90bfa002426684d101b219cc244824904fe1d4c2138b170fb909fe00484d1091212ac2e585b50812092600484d103a232f43a542478f4a00241cc821d032a1b240b185ed03a2152c58641b19b7e06c4031424191d21e920cac195048219a20cac7a5099217f40ca83a904831e942648aaa843f1c2c3d441d194ce0d9c5144195801204f40ca41b1916a141a0cac7a51b7e1a0c0bc8507041a1e942648e01165a00240b683290fea0584720814515f105ce3e883670f59) (ReplayFast.packedGroup 6 0x1aac34e81b909a2070429e85370b56046c6d48e8502421abc4d9806f0d3e09bc10b84430775048634c802b0d4600c435580a508fe1a740dc83650d4e13246e0804d038214dc742853d0b561a5c15b8deb161a0fcc34f86190d35029609086b302f600c434c86ab0056134435881210d66029435686ed0d390486358802b09a21a6401886ab02160fec4ed804d0dea0376004802a814b1ac401886ab014a003435140a58d621a6401886ab023a1a74028822d0d4a2f5434b831901b900ae34c80310d5600ac34f80a50d6204740288b170d2e048411b869c82431c0c052c0a508fe00c435581210846107c34b898f0d5d0486359802b0d3e00c434e84bd0d32085c40382630099029634c80310d5620b434e8697009a108c403402b8d3200c435580a513661ac408e805100562c5c34b402b80621aac4d986b10d3a047402886990bee0484359802b0a910486499822e814b1a6401886ab0d5e107c052804d100e1a72052c6a900621aac3578395097e114401886ab0d5e107c23c83f300c61ac430c882d11aa1a6c35986a7031a1a72018c6a50d5200c43598173014a042c1b7817f093a1ab4065816508021abc2b88299024105fe05280cb165500c605280cb006105ce08586a9063a1a92052c70302e6029409c86b102e61a640c285cb0a7205fa0c2ce03095e1234028869a82ff071c04b82810cf905ce0b986b302f71ac437586a30d52042c57a85d3062e1a920b9c6990d62022c34b851703fe1bac00485f70d4a0d0c245838102160194210883105361abc1e782c71599059620080cb155212cc35984631a460f0c2f6826f0afa14a435486a300120b4434341638d521a94359836f0d32120c1b186a70d3a2e943b0869f0d2e01346f541558d3202b4356810b098e2ca40538697009a1a7435584230a463bea0a8c4231c3e31d2065c0a7068102d606580b4811f2e2400a4087811e021a0a7c3a50b99016e244805a828f12fc17240af897e02ba035c06b0321050624188f6824306d433b410b8e7a1e4c3b486a102161e44004863482171e4c3cb86a10e7a1da40dc80d902421df4106806502161e84196875503e6142c700410b8242042c3be41218e7a1a843cb87690f2603646c5811509320bb43aa87a1093e125c37a8723022e1e5414388c70c51045e190847d06c60dac1c48ef70a1a14e40bd8aa081bb025c01640d981ba1cf43cf8117024205040c482810f36122425585cb0b9214e460580d90ed105063cb8141063e1e4a0a0c11702821df2090c79f022e1df43cb8d8b0f22002419584af1532172c2ea85390a96157c09081418f322c5c39182370ed104863cf877d0c3e005404588310e461e6c3b4842109122a843ce815505d610bc1088ebd0ea9045e1f9805100c61d5408e811681bb1e7c39e80dd07e60144031875501ea045e3788799115222ec1408139114a313a06ec0dd0f42042e28b849681bb136c06e80150f3103763cf873d0a92172c2da85a7090e2c5c391820b0f2e03743ce80ef883e1a1206ec61f122624943c8879506561ada06ccaa1073a04e458840d580a21522015c93b17aa172c09c80970055033e09e839508420584550853d0a6e16cc742840d03562b22066c8331cce2372064c065150102de2c282ee816b334c66682a3176902ce03d86cb1c5502b62168140814f1004361409b80fe0dcc41e40899d360b5c58e80e51625021e0eb80b4810b10840fc405d947606ca02dc48f092a292a02cc4010029015e3f087bd051a1e7a02ac7370e3a04f43ae404d89d21aaa024c31508f613c201dc2170b7500d616b82df0dc62bbc0ed403188022aa2016cc2315ea04e42e5802b8a9600a61078079009a2b02013c2170c5d000e001802d1bb2099c0668d17005a0bfc2c94003800632e401380ff16122c2c01480b700a6024431c868b010d00a60018cb9136a009e0328c851a2602cc68a802d1892009c0148031005626aa018cbc1006a344a014c02917823214689830b1a3200c401ac2a900b500c66898003197202cc68a80271ba60d2c1658cd1183a15e47468a5c805300b46248bc10052321404180b31a2a344c0018cb9004e344474781211a32374c1a58cd10af23a3402e402b8ad6377c11e40058136140c06a4003806200ac6888003055e016a001c02b00aa01240168d11000600146898dd9108a0d02002c027005a312401a805909fe0a2c0568005190a00ec684843b079a016a024cbc11a2200b462480271a2e0ba415683030dc900ee0ce81991a1e341403589748057000c0168c490076321401588c91bbe14147168057178100ae185802a807738b406e8bc1005a31240598d1500060d442934003814e34740018d170076033c5e080d9014e34740018d1700760a7c1558d1307b6346a01dc0a71a3a012468780031a2e00b4624803b178200a454985050a5e022201dc0491a1e000c68b8d19016634540168c49033a30c468481cd0076042466e8ca9010a10f47168d1b1a220ed412c80c904f2155428a4089804e045c04440a7809206ac6874049805a3464089863f0b7d000e001814f1a26012468882a100b7016c68d4049800602cc68a814f1a26096c0168c49059630742e885090ac20af471680b316122c2c5e082a91a3610f421b84d902163a2c02483c1030e051a001cd19005a31240138003014e2f0401480590a02)))) (q (q (ReplayFast.packedGroup 6 0x13ac09a837681a7365c23b80090282172c0698539003203642ba8129026e050c20f817b902e054e3868aa08287191c409886d028610c46cd41438282172443583970286215209bc03508421f6206cc467006a090a069c8930aea006413040af8c2606840e7405f81f601da019c4a3094212140d180af01f601dc08e805f0f4e1dfc70185cb0b9214e425d85430b0e034c0d58919144e284471f8c730066036450b836b1bea2a7c0bd82d50b1604dc1e981ce81a702bc07d805f0946047403b81751181017e25180af023a03ec03b81a300121284242846303520b4c0d58e030b96172425d8543085e105415c835706a60da402f821101a61d14532892702a6328a069cd9f119a247c4d48b851de606dc0698d06835702bc25180fb02ea01da0d4c4a301f601dc0ba84a301f601dc06c810b0942118c62b8a4d14ae28dc4d88923051a261c2c5815f0c261b6a06cc46308ca3b6c2738b04815f02bc24d874c815f02bc24d87ae815f06a424d84a10fc2068c20384a3090a11940ba808b111a1d8c0db87d30f7a1ccc3f280d90ef20b441cb80af121e17ac15c8f390f9106a60d4849b0fb506a60d481b7093612843f0839308ae13143de87af0ef2050c29b81c11b8236ea0d4c49b09461d8a0d1c49b0df105d6045819c81f7093437786310442128c028820d098a39cc4998175085e03ec26c8439165e068c5ae41a59a9604320cac6f709d902360468c6a81970d04040406f8802032c040806e82871254479411b8236083c2408b2d06e9046e1078876821b046c3a24109894606c2081c4371b3502ce47181a880d7086c0db855f09f608d40cd8dec808b1304571401b8116006a020ce0508a62bea00dc1430032029c0ce82991e1e1be419f81fb1af635b40318056803300640538c98803306ac05386f904ba0104022807f003600646d6815b05c206cc035404588e206bc12e829b032a01141e0810b09460a941e781d309d9011605386f908e611c40da806900da36b41b0806b016606ca020c4a304ba029c262848100f6089463183730206042408688ad03e213d40dd81a5008a010407941bb88e206d614283c6835f397471683c6832b128c0d7845b032a06c6112839f18c5065603f81af003236b40ca83c4835f35440a1815a8357029c19f419588e20b840ca4143828620c2053c0a7050206ac75c846f05ae1b4421b888509d906ae232849b03530a0475c4045808a06962628e32833b06741f188c30bcd06765b98d28828301440a04195836605c206ac0d51591064641186bb10b505466ee88d8818b20b4062819107d205420c8c54707fe29540ca81d91e1905463e2882d0e52108c085819d0e862cec2d6854115421dba087c10f1d5d0316416810b075602040a283e9032206740a8807b0e0e088c0628251096207cc0ae8ae119d105460858191033a20b41f486cb0e521d0c3e281510eb1064626d8547032229520cec3f70f89065624d843107fe0e8a0b5c8cf1de205aa0c8c1f3044e1f2a0c3c421037222c2014c0291c2e08e20c0c097005105b62128d9a828319fc257413381ee17d4081858e81ab154c44b4089822a2c8a01cc31f06de06a40d585e8806b060401a8039084605b408e8051162e1d1406a826f030e0d8c46f8b3501120c4c696813281ab04740288b170cca05b424184231bf21104477836311be132416b8aef194219d418984af0b96169c1db887507221d2c1d38140806b00d407a8051090e12f42118acb032200d407a822d03021d1410680d50b9616d42418363111623e41b188ab001a23620c8c03518c2060201ac18103220474028822d01aa172c2e485b51b5206543a2865706c6227401a82d70e9604fc00688a2832b240c08e4191904e121c25585c91b52172c2da8423097a2b2c56d81810e8a0d8c006818d0caa222c448803505ae1a4c3a5418d904a0dfc73241818072002421181810df62e3401c81810012108c3a288d304da2a0a0c0c0090846129c0c086cf1df1060625e8009084608b459383331df100e601c8827162d00e64138039031a12bc2e585d50b4e16d42af819100120d8c0c0811d094606540cbcd1f03ed065608e874b01ba21d4137819505720a44205816f084a23b20cac719090620846cd83e1084a20cc445418180720d8c004818102da129c32b889d05ae08fc3a5825310e906460c684af0b96111c2118a990982222c211818d153212fc3a5816d0269063675a8038830303d40288b1703021d2c25f867f095e172c42386ef001100e608e80390e89061e5aa818711be13042f2418785ae2cd41898a99095e12fc2e9874b0b3e34da0aac1550e8905266a78148830b38140dc8778806f2d5c13480370c0d05ee260846c810300ac040817b02ff0c94085417b82f62aaa064ce2d1cfe0c0a040ca8f1c362aac0328461000205ec25987930102032414f8a7d087a10dc16382cb1a86197a0bdc065150d05ce1638b1882cb11e445f4163864629220aacead0ee1048604c819682372a843b840dd8e96018c15b40a58726196a037c4b303c212e2018c0c310820022015c06f0d660374052849b0056134434c80310d5617dc35483630d4e20b416b869d0d2e013411f81b90d5e0e540e2854d0b6e0332037c0a5005600c426d806f02aa1abc032816280df00c4052802b0d4611fc1b286a70992370402686970d32) (q (ReplayFast.packedGroup 6 0x72e439874a839321d4714403b806a00ec0e48d1f0ca5072608e803b067a00d439a403b806a1c7c01a811d00a207243a287ed1196187401d800483930eac08e8141038e14e40dc8aa1032a180a0e3c5cb028204720e0c4770aea2d5413641bb898e143c40880f6836f083409a41b59ace358c1a88cac83030014264816282d72a847568139030102ae055816a806f02ac01b41b18156263a01fc0ab007d06be055881e812302ac048404f8156013a0d1c0ab1171067e055826a832702ac596419181561b720c5c0ab0e3505de05581ca82df02ac0c5416981560f7a0b1c0ab1b81054605581ee828f02ac650412f815604ba095c0ab0255050e05584d8827723d40dc898c826b02ac41040ef8f7a04743db40bb83aa180205cc045034900c600283630e8a21944298771072a122c01840af81fe03ca03bc027094e01dc02f801480ef009c035c4a700c7029c00a40559c2205bc7994027823a009c02a89a9004e0154483810b136e0cd437084a701710156055802700ee042c031898f123e220c19186050b9614e402a86e680c701ac0138063015e02ec6168c110dea1afa05dc0af00d6018c37a8812815f00ac2468027094e30b470185d50abe172c2a581fd068e02bc62088cd189e0bac4b240af942616f2035c10b017601ac0b1848d01de17242a180af130901ae05d8135185a03bc03585d4826b086c3a28293119902ee09a810b1262201444188fd01760eb209ac063004e0c3c03b406380be009c0858b8b00c623ac013810b1716018c34c802702162e2c0318883004e042c5c58063026a303c08a8744826b009c0858b8b1142018e02f80ef0b92150c2e5853900c6121c09d81351232104c3bf413b81de17542af85c90a861b5438086e11946066c78f413580be03bc2e585390c76300447e406380be24c438b84751459009e05580f501f6032c0318c2d004e24c46cc8ef9041a2c6c1974027815603d401380630196001461680fb01de172c22c8477026a011435b88710842083458d8a78826b14e4639854b14d621943b88abb0b8e1a540bb834f018503be57a894681971324062c0ab1b7902ee191891e80c702ac25381fb00ca142c6e0402781ea1d1a002c0270f06018c065800480c700140378aab08d6018c577807903c9018e0a2820d000a019470086ef026a1f2c1ba83e91a96305c544403d81ee0c6c0c940278e86018c01580270f82045401e813d0ce21dba031c063007a136c00283750f823cbc59480651511020e19b810a80c700f4118885b03222144176880e807b00143e580c5004f001403787c2800b1f2400280270f96017c0538063124605042e585b50a96128c37a885d0d22235c01e81f712de29640b08421072e0822031c0270f921f2c02f86f5014e050c01e802702161f241fc80050f96017c37a80a7162e1914401833d00c500f601387cb0f92017c37a810b007a0fec006885f162e236201ec005004e1f2c3e4805f0dea029c0a388d71362248c42e8a570282151c2e585d5042214e42a5855f046a05a44b740058f92009c3e5805f014e051c0e480771a3e00f404180051b2a295a041c03d004e1f2c3e4805f0dea042c1fd800d02a22ecc46c403d8f92072408583f9023a001601387cb0f92017c0a3848d0dea0b8c05388d7136221744b781b91766084c19c8b870276176441480bb01060012013c4db004e00543e140278f9204743e481af007a009c077808b12dd03be01e87c90282172c29c8075004e00f404588d6804f00f401387c90282172c2da85a700a2121c077403d901e051c41187c9028217246d48e65007a216a013c7c9028217542af8147034606c4411880f1c22067c01341b18f9206be0a084db002a00d40a389b112de235c0d5c1b90329068e05581a317d237020d1c1a30f9205042e581a98a7201d20d1c7c900a2051c103889c80c721843e4814700ee05042e585a700c6217443a826f072a14e42e4805f1816203c3d9839c828f02ac1068b1b028e1f240d180f50282172c2da85a700a203ec3e5848701de1f1a0a3c0ab0f92068c07a80fb0f96083458d81410b96169c02883ab07d20adc0a380dc811f04e404741a38f861f2407d8014834302ac312417582ea0052014c02907090666139810a832b17542af85cb0a9638440cc8f32829b22ec57b8b3107dd051e430822d14b1050e3f9803511ad02162028084826f299401a8866815701945e780ab05662a8a055c13701560acc5798b62815704dc08582af05662dc421b80ab0566120c240800b08ae117454681430ad104de09b810b0566051a09bc47f090604dc24184810016042c1548271015611745b882c70ad210dc22b8143832a040c33c40ab8902115c23f848308ba068408581a30566050c0a3826f058e0b2c1ad86f916ce2dac55b82a904b6243421b84eb015607743308035028205342e585090b4e158443a82bc828f242c15682a716c1050e15981a3021606842408457090611745798143086e3764275826506b62f3c5b181dd04e6185a0a1c1470285068e23f848305661be45b741a188fe120c5e783431545051e15882ad16c9050e5b182af16e104de1a28b668157120423f80aa8053025c01441359c4a01942e041298372051a059c62b17a602ca03ac0751d59034e1b6894280bf034c02f8d1f006607da069cd9701a600cc2ca8225085e) (ReplayFast.packedGroup 6 0x128c059805f003600346cb805d0066037202ec027000a1d141b18d970166079401084a30036017402f800d083e216403a81e9072e02260b6883e80a302cc0138005004201d40d6805100de006408d82d903d2017c6318397042214d40e8811903ae075411a82d5092a0e742ab40518042365c0448d9701360024059802100a200f6054803c813702cc37a809a8167008468f833c8137008404d8051004e001405481a106c600f601e80d881370084044c6190365017602f800d02d6046401981d6804f008401380190236318c73d8534804f0174013820f1c9d0176013814502e210ec02e4027804e00860448017802e008421b889a8113005c24d84b5036e07d2010c01700de022400b849b004210dc059807e8043005c010849b013502ce3fc8c8e814f04ac0a44033827a2a8429e85370b663a140dc80cc802f01d40ae84c502c601d40f48017033a10bc0a280a9032e118c20a8b330246100c67b8cdf07aa340a00bc0d900ea07a402f83970066029c091800d002e078c72380b2806711f403a81e9072e00240198105030e0372059caa10209023e3a28a050ee101d6262816300e902266d7800a80eb151c044807502690226218843f07fe043c0c6807e80eb08ec0d94045811e065408284fd01e900f64038104805301e4059820f1c9e019c02f800d083e216402280750052076c0a68771039e00f40e04075821601e4107805f005205343b881cf063a01d42cd85ed197e07842528089000a132416b8bf10266051c0c88aef1d72036c29982dc811302240154075821601e4107841f097e169c2ba8363000a132416b8bf102662bbc75c81bf01b609bc0c5887507ee07a201ec491153620dc2f785f3000a157c16b823516d23c22014c079041e00a40868745039a085c0ab82ed183e06b408985ed0a9600f2014c20f083e08040dc8029027e04e4403807d06c609bc4068004808b019c1ca841f02a6071c0e481cb0f0212441b780d503b206a42f68d2303d201d403c820f0a6e37dc1ce8045059e001457784c917e204cc0a386cc81ab06e41b784911536035441c85ef02be0b3c10281c4801b00343ed413b801a04ea0c2c00d0309015e0068056802f003400b41e9801a1f82054c00d01510796006886283c7003427141e1801a15920eec00d1a71076e006855c83b3003451241d7801a198a0eac00d0d1d0746006866e839f00344b441cd801a23420e5c00d1289072600689bc838f003445341c1801a22520d5c00d1189068600687d2832b00343f4418d801a18f20c1c00d109905ee006886882f3003443e416b801a19420a9c00d13990536006898c82830034525413f801a29ca09bc00d146904a60068818823b00344af4119801a19aa086c00d11e90416006877881f7003442b40f5801a1ef2077c00d0ff90376006873281b300343a640cb801a1e32047c00d0ec5021600687ae80ef3184002406b87ee042a02fc00d0fc90146006801909c500e616b8004805b260c2108812804f14d4120400d80ee0034047806b0ee6009c02f80090f521f74195844515ea025c2e9859f005a034c3968005075a13240628786804f01ac00680390fba03ec3c3808f0ee618cc03b84a708ee042c013833500a2050464a823708b2025c396833d0fb2108402286b5000900e603b808500a2003403580390f6d0216006806b0ee602142e48da900ee1d7467387b6810b01dc2538141184203ba035c06b0109023e253808f00c600343a3408f801a1d1c042c05f0bf101de03b81410b9614e400687450f9a02143c28771021a06e409c814d00be06543ea4085801a1f34045808f0fa203ec3ea800d0f9a01dc3a281410b9614e439587711542021409c814d0011023e07d800d0f9a01dc3a281410b9614e41cd8771011e2a8205ccb1d0009019e07c8b74801b019c08e81410b9616d42d38051001a036426889db0272032c1ca80b881b30364033811d0282172c2a58539001a037407a816b12cd03d608e81410232172a06ec10b00ce032c25f841f1ca1032e06c8067023a05042e585390196025c0c1800c800f1c6400340d9898e058c00640cb9d5a1dda033c00d0362019a05cc87f10e9019e08e80510282172c2d3874b10ea09bc06e81390b6a107c00683950fed0036033800d01ea05042e5805101722e8c0d0874a8173019c00680f50282172c29c80b902f61d2a05cc1a100190246065800480cf019c002800d01ea05042e5841f0a7211641d584770171019e065800c807711ac048403586b60012018c5f5000900361d581c7023a01440a085c9007600c4006803500ce036420f826110f606ac40b40d98062003401d82e7038e11dc004857480cf0b9c23b8a0f105e20243f6882b0efe15d42438128801b00d4018800d007604740a085c91b52116402881c70756019c3f587ed0ffe09840e0818d0e89019e1d5847701b2019c00280450ee21bb409b40d98756107c122829510f6041440b406785ae0b9c2da85a708ee07242ba826f166a2c741898097192a206c40b813f102900c601d811d00a2071c2d3805f006236bc033801d1cda00d413788750c9900c608e805f0076050422c8477006a00c43b88817083e01140bc8004806300ec1d5811d01b2071c29c8031083e054c1304031806a017c00681410b9201442d383ab08ee15d40e4826f039600c40bcc2d702f1))) (q (ReplayFast.packedGroup 6 0x2b4006413580022af2099c0010d7d04b6000816682533b54006412783d60032092c0010c4d048e000822a82430004296411f800226d208ec0010c0504660008658821f3734006410d800206ca082c801001903ee25c800c81f312cc00640f5893e0032071c0010f0d0386000877e81bb000411440db8002047a06cc0010f15035e00089c081ab00043c240d380021e22065c4b7001903160008720818700043b340c186e20db43da40bd800207d2057c0010f0102ae0768142815301d4050c0e70285026e000873a8123002c024406f81c6050a013c00d062601741f984b1004e1d240878cc280930034037874f0fba00ac3ea8049001a108c20f873519ca1f9a024c0010f1e04543df847d009201d40068b290ef634b40dc82150a7502167168e7f01710206006804519e212c46804077801a01bc3d44017802e1edc03587b880b733b4675810f176d00060068081018a016c0004047808e1882000c07500ca0a5c0008a8101b629f416582c701c2004a000c00d08d2186423084b515e60f0c145800101f201940a28a9105721fec2c883dc80d329540064067915e02ac06a80db1775017e06d8a8080ab01540da405b8962019428540599afa0e0c6bf405180a23cc4388405186e2014202bc3ff00190156405810f017901461b686fe808b33d467d810900ca2ef201eca8f00190066037800c802b01a4057400d80320164006820f0032005403281ff0a16388a006c1050016065406c800d01ba04f455085371b52006401e8015019500f610b8b4701a203d42488e0b06d20dc401840158016005200dcbe31aca043c6b64015802a0064033801b031200342118045094a0a2402f803d00a21d140678770808b006400a8189003600342118859008a01440d04045808a0682028c01906c601da00dc01900ce037200ac0150035008601c803480370064093801900ce078c02f80a903d2002c02d800d0246065402b842707ad0066042801b0116006200dc00b03ba0024203801b021a1d142f0859f0d9e034c04880208033101c00d80090016077402885e10b061d140d58021041a00ac2eb801880a3002c0ee800900360612019c4bd08f60b4424884f680430364065803300a20084203801b0012130c2ed8e85018615640dc800b100e026c09b80550305026e004801b100e101c26185e10b06176c74280c30ab206e4005809b0c1a0c544218055027d026e0a0805501f500ce005801b023a1dc4019814c80a3006c010800900a2048401540518196014408e408b813200aa010c021010901460058203026d008606c802101160282010c01b0342002c0ee836704de00846648807027600ce01981ce804304e405480510791006e01080c100160054006841f00be108c26884cb030605e4421817b0332026c55a81e90726123c00d845501f5026e15c84e50135030600a800d084604a4010c015001a107c010401b8372006a05ecd6f195e0d446b540af80da028a055ccb11772030464040a183320032014c3f3005202f424e80a1050602ac0578a5509660bec579814f0176275c03f80d70cd902be5798283017a028408c89eb059601fc26b80d7015e1b6208cc02901560fcc05e849d1c5a0f9c1f681590217008c097812d024a14c421d8af0815700a41f98e4480fb0b1c2b44029817a0a0413782c7156a0034005807d005202a203ec0d900be01f40dc810480e702ac03940bd817a0a0409140bd817a042c03587b900161f8c3e7802b18b61dd2085c06f00161f343db87dd0056316c3b940bd82660fcc137800b00de046424f8619096601ac18987b70fba1e1c01587650f9a1d1c059836f071a166c2ce85390ade162408583111dc202f2099c133023301bc08c413387e618643dc800b0f121f8c3e7802b022a0bb43ba412b822a0bb44c0411b80720bfa08cc75f00d61d7208bc0df0061042e15a810a821f0a8c0854109854e042a081c2a9021503be156810a81b70a8408540d5855e042a066c331021502d614f810a81670a3408540ab863a042a052c34b1c4d00161ae800481470d84002409b85860012044c2bf000901d6264800480c7083c0dd405980de018a028c00b00b101261b1838a80670d9c02440218362017a00dc0210036017a010c421083e03bc045800c8037131c0ba800d0846058c07740158016005200cc1930009005e3dc87270f6e02943a0400b8042006c00b806f086e040c63b807b06fa002a00bc01b00ea005c6cb80190805009e66284b1199d006e01084a3004e0014059801b00de1864019805101121c343e8878b00561d2c23e84b3062613041b180a30712108c29c892c81131d2c260898310da1c5453389c3022e291a028c0b3004e008425184c500a21bd4055403380660084251801b0c3201bc013800500ea13140b287470d721aac3e687870ee60b041b187a9030e2dd4396405d816a042a019c021016600cc0288b3d08be395c084861a80a3008400d84a300a201bc01384c5041e1bd46ab81af031d00ce1ca841f08f20084251801b0c3201bc0288027000a05140b8805d013600cc0b0874506c6022204dc4c101360d8c395409b88f2134c2a081a50056028c390405d88f2107c01380050ee20d8c010801b00561864260810b0bc60e3c3c0401b804e0014260807503d2006c0068d9700ba026c3b8812906c601ac052409b8042) (q (ReplayFast.packedGroup 6 0x4f40cc8ca7016e0b443dd40158012001c01e831300260664002871f0372022c1794013812200540078007001a001400f80130406008c6f58016800f001c00e802b004a06640028007019a02640138181005206e475682f30a7a14fc26885ab0b060bbc227872f077500a60038774804f001404c80cd000e193c3ba4025800e1f5a000c001006d008e0008f1a801300040044021800200fa00fc0010f59007600087aa802f0004392401580021ea2009c0010ed5003e07180050026006c005800d0092036406183950372003c04b80cf167e0312007c00101c2003c0e1401381a6001e0488007000a123c2158013003200ac04c801509c217b429c8ead0ee5005600c80e3042e1dca009c00100ee001e00080130856123c00380e1000a1dac1018f1b02f9004e003800100161ec2007c0af006614da003c00100120014015800b009210ac247839300d6066406686150b0215ec2d88da907b2069c27040058e82000439f874515860024005804900321d1c0cc804280070104225844d1b9d000600580050006003c00980150a6e161c07a80f90626000401787d500ca001c023830d003205146a58d0102062ef200ac0190349004e0098b3f001e019400b4013800a03d400780f905f600540094017826a007a00ac003000a03d4007809702aa14dc2c380f906261f54000828b061a001a009c0650046058a007c04b001e005417e82ff006a1924025801505fa2bcc0098000802b001407a846b08e605bc025800116ea004e0178019028a00040018045000e352c0bf804719f5003e02583f300020014032800301ea014c007846b08e6024c16d816f020e1dc43ea8007009e13d410b8047003200f45ba84f3023a0202007c04b05fa0bfc06f80e701ca004c0a1400180ea00e4000804b0236015401c804b1825000600187d50002035401880d10ee2085c047809700bd000600280f5002a003c01c807500ca01f41a6805d0032050c053802b00ce083c000401580722a340128020801f018402840078f6a000e00a80590096003c0028065000e0b1c5468027003a0b2407982f7013a027c54682c700da00bc07a86c30592192407b814501621354001819f0346168a001c003002d00760328a8d058e009c025801d0602027407380a5020e006408281431256007c05885c0803b014c0328a8d058e009c025805b1b860514058801780ce00aa003c05900ca012c007800700a6005c00e80290d0200aa00ec30108d6050c07482cc802f0bec034400780b2019400a802f0b86050c01d8005001e005402c8065005e170c0a1820f0032012c086843f084a093c00e8363098203cc1658007029e0124039801680770bec07882cc803b00140328015005e003c07a8af31bb2007453d80690b8605bc026803b022201fa034c0e50599016e02586c2804b2a342b44015800a021401c801500ea016402580f500b6383403e8569069a02e4044809d013e2dd40df8025015a042c0f8405b80b6017e01082c70171016e054803080b3003c0648059150e016c01c811b05fa01f4050803080b700bc015804906c60db41c38c0319aa166c06381150a72030c756809a80b3020c01540558142028a007c00501ea015407c8061001e006c14d813500ca10f406d80190c8201ec07f87fb0cea2dd40a18151037a01140a280ed03e2020c05f8c8b0466048202ac04900960c4c00d806100ca044c3b2805506de2a240288599084a2dd4056405580361d94189806102261ee4215859900a301d40378030809f00bc0238bed1b0a04246c14003810e000a026c1770005012e03880028077074c00140359cfe0be4163811901be028c2e180aa8037015c006801b006a37642f880eb14f500d6001801b007a036c03d80650202007c720800500320514478804b0a8a02b407e811f0176236c04a8169178e008e14b805f14f9007e0b1807904be0a5c53e85f100bd006e1a0803c801f045c08d4005817a000e0058069000603d400d834100ca142c007800505ea007c03d804f04f60a0c01281bf03d9007e01a8005003601941d5802b186a036c1f2801b01b630d4029862c800b000c032801b053600141a0811f004e007c2858035075603d4053802b00b6058c00040058006019428580051c1a049a002c0650a16007c00d8341004602e405080048047007c0018129087a006c14d80650a1603d4027804d004e2854023813700a1007e007800302b600ea007c003025210dc00d829b00ca142c1a080f5001e007c01181bd03be04bc64582f50072105c01780551092000a02ac14b00a900d600c804900360d0400180f5006a00bc03a8039009e383441a4035806a01643db836f0f99016614d8d6f01661eda01ac7b914ca035c53a812b0e25000e034815d001603740328003087a04b414d8bdb1abe040c6ac400380060374096819b1a89006e032801b007a0a6c05a80cb08ca043c1638569006a01640238be5021235ba02cc03d01f6006c14d80b501961194163810f0ad200d42318173086e03d43dc810f009204943da87bb084e0164046401b807a032c232810f00ca012414d801b058e15a46bc80c1006902d605a8bdf01de358205ac0b502122f72026c12303cd011600c8145001601440268044808f0dac1b887d4806f2fe401b8046826f1ed408a80ae81630134000c001016102b60008410801b) (ReplayFast.packedGroup 2 0xc8005001e001c009800b007a00341898001002a002401580990006004401681b9042e156c0988efd1a9a04ca00ac0070036083c0b180790042018a000c015002606640038057000a00ac0b18065013214740008a7c802b004c003803d0626003400280150116))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23407 : (runProg 6 (evenMask 217) (s23407,get4 s23407 0) p23407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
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
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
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
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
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
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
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
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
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
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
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
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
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
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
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
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h23 h28 h30 h64 h76 h78 h84 h90 h93 h102 h104 h107 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u14 := (R u78 Z652 78)
  have u87 := (R u23 Z1129 23)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s23407 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5210 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1461,(R Z5697 u100 100),Z1461,Z1461⟩,⟨(R u120 Z2703 120),Z6870,(R u120 Z2703 120),(R u120 Z2703 120)⟩,(R (R Z4022 u76 76) u112 112)⟩,⟨⟨Z387,(R (R Z5318 u90 90) u107 107),Z387,Z387⟩,⟨(R u102 Z1755 102),Z5960,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7207,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4506 u100 100)⟩,⟨⟨(R u71 Z739 71),(R Z5431 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z2187 u110 110),Z6368,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3352,Z7564,Z3352,Z3352⟩,(R (R Z4870 u76 76) u107 107)⟩,⟨⟨Z1103,(R Z5572 u93 93),Z1103,Z1103⟩,⟨Z2458,Z6737,Z2458,Z2458⟩,⟨Z3712,Z7772,Z3712,Z3712⟩,(R (R (R Z5118 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5238 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1586,(R Z5769 u112 112),Z1586,Z1586⟩,⟨(R u62 Z2781 62),Z6978,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4150 u20 20) u84 84)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5346 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1821,Z6008,Z1821,Z1821⟩,⟨(R u121 Z3055 121),Z7276,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R (R (R Z4756 u20 20) u76 76) u84 84) u100 100)⟩,⟨⟨(R u1 Z814 1),(R Z5480 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2249,(R Z6456 u28 28),Z2249,Z2249⟩,⟨Z3430,Z7610,Z3430,Z3430⟩,(R (R Z5060 u20 20) u84 84)⟩,⟨⟨(R u23 (R u7 Z1141 7) 23),Z5613,(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨(R u121 Z2544 121),Z6758,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3763,(R (R (R Z5137 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5257 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1640,(R (R Z5798 u107 107) u112 112),Z1640,Z1640⟩,⟨(R u57 Z2938 57),Z7078,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4206 u100 100)⟩,⟨⟨Z551,(R Z5376 u90 90),Z551,Z551⟩,⟨(R u102 Z1903 102),Z6172,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7428,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4782 u76 76)⟩,⟨⟨Z909,(R Z5516 u93 93),Z909,Z909⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),Z6532,(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3570,Z7683,Z3570,Z3570⟩,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107)⟩,⟨⟨(R (R Z1310 u28 28) u30 30),Z5638,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2602,(R Z6808 u28 28),Z2602,Z2602⟩,Z3835,(R (R (R Z5165 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z5288,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u65 Z1694 65),Z5834,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2954 121),Z7141,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4306 u90 90)⟩,⟨⟨(R u78 Z680 78),(R (R Z5397 u90 90) u112 112),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z2131 u107 107),Z6260,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3233 u64 64),Z7506,(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4832 u76 76)⟩,⟨⟨Z1032,(R Z5550 u93 93),Z1032,Z1032⟩,⟨(R Z2346 u110 110),Z6602,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3620,(R Z7741 u28 28),Z3620,Z3620⟩,(R (R Z5098 u20 20) u84 84)⟩,⟨⟨Z1378,(R (R Z5674 u100 100) u107 107),Z1378,Z1378⟩,⟨Z2656,(R Z6842 u28 28),Z2656,Z2656⟩,Z3876,(R (R Z5185 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5222 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1472 u30 30),(R Z5704 u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2735,Z6881,Z2735,Z2735⟩,(R (R Z4122 u20 20) u84 84)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5331 u90 90) u93 93) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1762 u100 100),Z5972,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z3020 57),Z7221,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4600 u107 107)⟩,⟨⟨(R u71 Z746 71),(R Z5444 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2198,(R Z6410 u28 28),Z2198,Z2198⟩,⟨Z3372,(R Z7578 u28 28),Z3372,Z3372⟩,(R Z4882 u76 76)⟩,⟨⟨Z1108,(R Z5582 u93 93),Z1108,Z1108⟩,⟨(R Z2477 u64 64),Z6742,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3719,Z7799,Z3719,Z3719⟩,(R (R Z5122 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5242,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1601 u87 87) u93 93),Z5775,(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨(R u23 Z2840 23),(R Z6994 u28 28),(R u23 Z2840 23),(R u23 Z2840 23)⟩,(R (R Z4158 u20 20) u84 84)⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z5351 u90 90),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1828,Z6022,Z1828,Z1828⟩,⟨(R Z3092 u64 64),(R Z7322 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R (R (R (R Z4761 u20 20) u76 76) u84 84) u112 112)⟩,⟨⟨(R u65 Z845 65),(R Z5492 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2253,Z6470,Z2253,Z2253⟩,⟨Z3445,Z7628,Z3445,Z3445⟩,(R (R Z5065 u20 20) u84 84)⟩,⟨⟨(R u23 (R u7 Z1148 7) 23),(R Z5619 u107 107),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨(R u121 Z2551 121),(R Z6769 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3778,(R (R Z5151 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5271,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1649,(R Z5806 u107 107),Z1649,Z1649⟩,⟨(R u57 Z2942 57),(R Z7097 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4236⟩,⟨⟨Z559,(R (R Z5382 u90 90) u107 107),Z559,Z559⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6192,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7450 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R (R Z4790 u76 76) u90 90) u107 107)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5522 u93 93) u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z6544 u28 28),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3589,(R Z7694 u28 28),Z3589,Z3589⟩,(R (R (R Z5083 u20 20) u84 84) u90 90)⟩,⟨⟨Z1341,Z5646,Z1341,Z1341⟩,⟨(R Z2612 u118 118),Z6814,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3858,(R (R Z5170 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5296 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z1701 65),(R Z5841 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2958 121),Z7155,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4400 u93 93)⟩,⟨⟨(R u78 Z686 78),(R Z5406 u90 90),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z2151,Z6300,Z2151,Z2151⟩,⟨Z3257,Z7520,Z3257,Z3257⟩,(R (R Z4841 u76 76) u100 100)⟩,⟨⟨(R Z1074 u93 93),(R (R Z5557 u93 93) u107 107),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2401,Z6646,Z2401,Z2401⟩,⟨Z3644,(R Z7746 u28 28),Z3644,Z3644⟩,(R (R (R (R Z5103 u20 20) u84 84) u93 93) u100 100)⟩,⟨⟨Z1389,(R (R Z5679 u100 100) u107 107),Z1389,Z1389⟩,⟨Z2661,(R Z6847 u28 28),Z2661,Z2661⟩,Z3880,(R (R Z5192 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5228 u93 93) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1553,(R Z5755 u107 107),Z1553,Z1553⟩,⟨Z2745,Z6904,Z2745,Z2745⟩,(R (R Z4130 u20 20) u84 84)⟩,⟨⟨(R u65 Z428 65),(R (R Z5335 u90 90) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1788 u3 3) u39 39),Z5988,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u57 Z3030 57),(R Z7250 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4628⟩,⟨⟨Z754,(R Z5448 u100 100),Z754,Z754⟩,⟨Z2214,Z6424,Z2214,Z2214⟩,⟨Z3413,(R Z7589 u28 28),Z3413,Z3413⟩,(R (R Z4888 u76 76) u112 112)⟩,⟨⟨(R Z1125 u118 118),(R (R Z5589 u100 100) u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2507,Z6747,Z2507,Z2507⟩,⟨Z3735,Z7814,Z3735,Z3735⟩,(R (R (R Z5128 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5248 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1606,Z5781,Z1606,Z1606⟩,⟨(R u120 Z2856 120),Z7032,(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R (R Z4166 u20 20) u84 84)⟩,⟨⟨(R Z540 u76 76),(R (R (R Z5356 u90 90) u100 100) u112 112),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1838,Z6052,Z1838,Z1838⟩,⟨Z3117,Z7403,Z3117,Z3117⟩,(R (R (R Z4766 u20 20) u76 76) u84 84)⟩,⟨⟨(R u65 Z853 65),Z5498,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2257,Z6488,Z2257,Z2257⟩,⟨Z3503,Z7639,Z3503,Z3503⟩,(R (R Z5069 u20 20) u84 84)⟩,⟨⟨(R u120 Z1223 120),Z5626,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2572,Z6789,Z2572,Z2572⟩,Z3789,(R (R Z5156 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5277 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1657 u128 128),(R Z5819 u112 112),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u57 Z2946 57),Z7105,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4248⟩,⟨⟨Z599,(R (R Z5388 u90 90) u107 107),Z599,Z599⟩,⟨(R u57 Z2086 57),Z6220,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z3191 62),Z7471,(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R Z4801 u76 76) u100 100)⟩,⟨⟨(R u23 Z928 23),(R (R Z5526 u93 93) u100 100),(R u23 Z928 23),(R u23 Z928 23)⟩,⟨Z2310,(R Z6560 u28 28),Z2310,Z2310⟩,⟨Z3595,Z7727,Z3595,Z3595⟩,(R (R (R Z5088 u20 20) u84 84) u93 93)⟩,⟨⟨(R Z1364 u28 28),(R Z5664 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2623,Z6823,Z2623,Z2623⟩,Z3862,(R (R (R Z5174 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z268 u5 5) u8 8) u14 14),Z5302,(R (R (R Z268 u5 5) u8 8) u14 14),(R (R (R Z268 u5 5) u8 8) u14 14)⟩,⟨Z1714,(R Z5848 u112 112),Z1714,Z1714⟩,⟨(R u121 Z2962 121),Z7168,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4474 u100 100)⟩,⟨⟨(R u78 Z695 78),(R Z5413 u90 90),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z2161,Z6328,Z2161,Z2161⟩,⟨(R Z3261 u128 128),(R Z7528 u28 28),(R Z3261 u128 128),(R Z3261 u128 128)⟩,(R (R Z4847 u76 76) u100 100)⟩,⟨⟨Z1079,(R Z5562 u93 93),Z1079,Z1079⟩,⟨Z2413,Z6694,Z2413,Z2413⟩,⟨Z3656,(R Z7752 u28 28),Z3656,Z3656⟩,(R (R (R (R Z5108 u20 20) u84 84) u93 93) u112 112)⟩,⟨⟨Z1393,(R Z5686 u100 100),Z1393,Z1393⟩,⟨Z2665,Z6859,Z2665,Z2665⟩,Z3885,(R (R Z5199 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5233 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1558 23),Z5763,(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨(R Z2769 u118 118),Z6955,(R Z2769 u118 118),(R Z2769 u118 118)⟩,(R (R Z4138 u20 20) u84 84)⟩,⟨⟨Z456,(R Z5342 u90 90),Z456,Z456⟩,⟨(R (R Z1814 u100 100) u103 103),Z5998,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u57 Z3034 57),Z7265,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90)⟩,⟨⟨(R (R (R Z780 u8 8) u14 14) u15 15),Z5467,(R (R (R Z780 u8 8) u14 14) u15 15),(R (R (R Z780 u8 8) u14 14) u15 15)⟩,⟨Z2245,Z6444,Z2245,Z2245⟩,⟨Z3424,(R Z7594 u28 28),Z3424,Z3424⟩,(R Z4903 u76 76)⟩,⟨⟨(R u23 (R u7 Z1132 7) 23),(R Z5597 u100 100),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨(R u121 Z2535 121),(R Z6754 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3758,Z7832,Z3758,Z3758⟩,(R (R (R Z5132 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5252 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5792 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u120 Z2911 120),Z7049,(R u120 Z2911 120),(R u120 Z2911 120)⟩,(R (R Z4176 u20 20) u84 84)⟩,⟨⟨(R Z545 u107 107),(R (R Z5362 u90 90) u100 100),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1871,Z6112,Z1871,Z1871⟩,⟨(R Z3123 u128 128),(R Z7413 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩,(R (R Z4775 u76 76) u107 107)⟩,⟨⟨Z864,(R (R Z5512 u93 93) u107 107),Z864,Z864⟩,⟨Z2261,Z6508,Z2261,Z2261⟩,⟨Z3564,(R Z7649 u28 28),Z3564,Z3564⟩,(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93)⟩,⟨⟨(R u57 Z1242 57),(R Z5633 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2582,Z6798,Z2582,Z2582⟩,Z3806,(R (R (R Z5160 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R Z5284 u107 107),(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R u1 Z1666 1),Z5824,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2950 121),Z7121,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4268 u90 90) u100 100)⟩,⟨⟨(R u78 Z629 78),(R Z5392 u90 90),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u121 Z2117 121),Z6244,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),Z7485,(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩,(R (R (R Z4817 u76 76) u93 93) u107 107)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5544 u93 93) u112 112),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2334,Z6580,Z2334,Z2334⟩,⟨Z3615,(R Z7734 u28 28),Z3615,Z3615⟩,(R (R Z5094 u20 20) u84 84)⟩,⟨⟨Z1372,(R Z5670 u100 100),Z1372,Z1372⟩,⟨Z2635,Z6837,Z2635,Z2635⟩,Z3868,(R (R Z5179 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u102 (R u78 Z293 78) 102),Z5308,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1736,Z5859,Z1736,Z1736⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7192 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4488 u100 100) u112 112)⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5422 u93 93) u107 107),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z2171,Z6354,Z2171,Z2171⟩,⟨Z3333,Z7553,Z3333,Z3333⟩,(R Z4866 u76 76)⟩,⟨⟨Z1088,(R (R Z5567 u93 93) u112 112),Z1088,Z1088⟩,⟨(R (R Z2451 u103 103) u112 112),Z6727,(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3665,(R Z7763 u28 28),Z3665,Z3665⟩,(R (R (R Z5113 u20 20) u84 84) u93 93)⟩,⟨⟨(R (R Z1443 u76 76) u90 90),(R (R Z5692 u100 100) u112 112),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2674,Z6863,Z2674,Z2674⟩,(R (R Z4002 u76 76) u100 100),(R Z5203 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5214,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1469 u30 30),(R Z5700 u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6878,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,(R (R Z4024 u76 76) u112 112)⟩,⟨⟨(R u1 Z389 1),(R Z5321 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u102 Z1756 102),Z5962,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7213,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4510 u100 100)⟩,⟨⟨(R u71 Z740 71),(R Z5434 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z2188 u110 110),Z6386,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3353,Z7566,Z3353,Z3353⟩,(R (R Z4874 u76 76) u107 107)⟩,⟨⟨Z1104,(R Z5573 u93 93),Z1104,Z1104⟩,⟨Z2461,(R Z6738 u28 28),Z2461,Z2461⟩,⟨Z3713,Z7779,Z3713,Z3713⟩,(R (R Z5119 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5239,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1589,(R Z5772 u112 112),Z1589,Z1589⟩,⟨(R u62 Z2790 62),Z6980,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4152 u20 20) u84 84)⟩,⟨⟨Z493,(R Z5347 u90 90),Z493,Z493⟩,⟨Z1822,Z6014,Z1822,Z1822⟩,⟨(R u121 Z3057 121),Z7287,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R (R Z4758 u20 20) u76 76) u84 84)⟩,⟨⟨(R u1 Z823 1),Z5482,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2250,Z6460,Z2250,Z2250⟩,⟨Z3434,Z7614,Z3434,Z3434⟩,(R (R (R Z5061 u20 20) u84 84) u100 100)⟩,⟨⟨(R u23 (R u7 Z1143 7) 23),Z5615,(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨(R u121 Z2547 121),Z6760,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3764,(R (R (R Z5148 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5268 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1643,(R (R Z5800 u107 107) u112 112),Z1643,Z1643⟩,⟨(R u57 Z2939 57),Z7080,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4208 u100 100)⟩,⟨⟨Z553,(R Z5377 u90 90),Z553,Z553⟩,⟨(R u102 Z1905 102),Z6176,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7445 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R (R Z4785 u76 76) u90 90) u93 93)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5517 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z6536 u28 28),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3572,Z7684,Z3572,Z3572⟩,(R (R (R Z5080 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),Z5639,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2607 u118 118),Z6810,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3837,(R (R Z5166 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z5290,(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u65 Z1695 65),Z5837,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2955 121),Z7150,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4308 u90 90)⟩,⟨⟨(R u78 Z681 78),(R (R Z5398 u90 90) u112 112),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z2136,Z6272,Z2136,Z2136⟩,⟨(R Z3234 u64 64),Z7508,(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4836 u76 76)⟩,⟨⟨Z1056,(R (R (R Z5552 u93 93) u107 107) u112 112),Z1056,Z1056⟩,⟨(R u62 Z2351 62),Z6614,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3633,(R Z7742 u28 28),Z3633,Z3633⟩,(R (R Z5100 u20 20) u84 84)⟩,⟨⟨Z1379,(R (R Z5675 u100 100) u107 107),Z1379,Z1379⟩,⟨Z2657,(R Z6844 u28 28),Z2657,Z2657⟩,Z3877,(R (R Z5186 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5223 u93 93) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u126 Z1541 126),(R Z5707 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2740,Z6883,Z2740,Z2740⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R u65 Z418 65),(R (R Z5332 u90 90) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1765,Z5976,Z1765,Z1765⟩,⟨(R u57 Z3021 57),Z7232,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4602 u107 107)⟩,⟨⟨(R u71 Z748 71),(R (R Z5445 u100 100) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z2207,(R Z6412 u28 28),Z2207,Z2207⟩,⟨Z3373,Z7582,Z3373,Z3373⟩,(R (R Z4883 u76 76) u112 112)⟩,⟨⟨Z1114,(R Z5583 u93 93),Z1114,Z1114⟩,⟨(R (R Z2478 u40 40) u64 64),Z6744,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3722,Z7801,Z3722,Z3722⟩,(R (R Z5123 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5243,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1603 u87 87) u93 93),Z5777,(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨(R u23 Z2843 23),(R Z6997 u28 28),(R u23 Z2843 23),(R u23 Z2843 23)⟩,(R (R Z4160 u20 20) u84 84)⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R (R Z5353 u90 90) u100 100),(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨Z1832,Z6024,Z1832,Z1832⟩,⟨(R (R Z3093 u28 28) u64 64),Z7337,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R (R Z4762 u20 20) u76 76) u84 84)⟩,⟨⟨(R u65 Z847 65),(R Z5493 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2254,Z6472,Z2254,Z2254⟩,⟨Z3470,Z7629,Z3470,Z3470⟩,(R (R (R Z5066 u20 20) u84 84) u112 112)⟩,⟨⟨(R u23 (R u7 Z1149 7) 23),(R Z5623 u107 107),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨Z2560,(R Z6783 u28 28),Z2560,Z2560⟩,Z3780,(R (R Z5152 u20 20) u84 84)⟩⟩,⟨⟨⟨Z87,Z5273,Z87,Z87⟩,⟨(R Z1654 u128 128),(R Z5816 u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z2943 57),Z7099,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4238⟩,⟨⟨Z561,(R (R (R Z5383 u90 90) u107 107) u112 112),Z561,Z561⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6196 u28 28),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u62 Z3181 62),Z7461,(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R (R Z4792 u76 76) u90 90) u112 112)⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5523 u93 93) u100 100) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2295,(R Z6554 u28 28),Z2295,Z2295⟩,⟨Z3591,Z7710,Z3591,Z3591⟩,(R (R (R Z5084 u20 20) u84 84) u90 90)⟩,⟨⟨Z1355,Z5648,Z1355,Z1355⟩,⟨Z2613,Z6816,Z2613,Z2613⟩,Z3859,(R (R Z5171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5298,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z1703 65),(R Z5842 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2959 121),Z7156,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4416 u93 93)⟩,⟨⟨(R u78 Z689 78),(R Z5407 u90 90),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z2157,Z6304,Z2157,Z2157⟩,⟨(R Z3258 u128 128),(R Z7523 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩,(R (R (R Z4842 u76 76) u100 100) u112 112)⟩,⟨⟨(R (R Z1075 u87 87) u93 93),(R (R Z5558 u93 93) u107 107),(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨Z2402,Z6658,Z2402,Z2402⟩,⟨Z3647,(R Z7748 u28 28),Z3647,Z3647⟩,(R (R (R Z5105 u20 20) u84 84) u93 93)⟩,⟨⟨Z1390,(R (R Z5680 u100 100) u112 112),Z1390,Z1390⟩,⟨Z2662,Z6852,Z2662,Z2662⟩,Z3881,(R (R Z5194 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5229 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1554,(R Z5759 u107 107),Z1554,Z1554⟩,⟨Z2761,Z6915,Z2761,Z2761⟩,(R (R Z4132 u20 20) u84 84)⟩,⟨⟨(R u65 Z431 65),(R (R Z5336 u90 90) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1790 u3 3) u39 39),(R Z5990 u28 28),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R u57 Z3031 57),(R Z7253 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4652 u112 112)⟩,⟨⟨Z758,(R Z5452 u100 100),Z758,Z758⟩,⟨Z2242,Z6426,Z2242,Z2242⟩,⟨Z3415,(R Z7590 u28 28),Z3415,Z3415⟩,(R Z4889 u76 76)⟩,⟨⟨(R Z1126 u118 118),(R (R Z5591 u100 100) u112 112),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2509 57),Z6751,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3737,Z7827,Z3737,Z3737⟩,(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5249 u100 100) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1614,Z5784,Z1614,Z1614⟩,⟨Z2862,Z7033,Z2862,Z2862⟩,(R (R Z4168 u20 20) u84 84)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5357 u90 90) u100 100),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1839 u40 40),Z6068,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z3118 u128 128),Z7404,(R Z3118 u128 128),(R Z3118 u128 128)⟩,(R (R (R Z4767 u20 20) u76 76) u84 84)⟩,⟨⟨(R u65 Z854 65),Z5508,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2258,Z6492,Z2258,Z2258⟩,⟨Z3505,Z7641,Z3505,Z3505⟩,(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),Z5630,(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2573,Z6790,Z2573,Z2573⟩,Z3801,(R (R (R Z5157 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5278 u107 107) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1658 u128 128),(R Z5821 u112 112),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u57 Z2947 57),Z7106,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4252⟩,⟨⟨(R (R (R Z620 u5 5) u14 14) u15 15),(R (R Z5389 u90 90) u107 107),(R (R (R Z620 u5 5) u14 14) u15 15),(R (R (R Z620 u5 5) u14 14) u15 15)⟩,⟨(R u57 Z2089 57),Z6232,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7472,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R (R Z4806 u76 76) u112 112)⟩,⟨⟨(R u23 Z935 23),(R (R Z5530 u93 93) u100 100),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z2316,(R Z6562 u28 28),Z2316,Z2316⟩,⟨Z3596,Z7728,Z3596,Z3596⟩,(R (R Z5089 u20 20) u84 84)⟩,⟨⟨Z1368,(R (R Z5665 u100 100) u112 112),Z1368,Z1368⟩,⟨Z2629,(R Z6829 u28 28),Z2629,Z2629⟩,Z3863,(R (R (R Z5176 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),Z5303,(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨Z1726,(R Z5852 u112 112),Z1726,Z1726⟩,⟨(R u121 Z2963 121),Z7172,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4476 u100 100)⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5414 u90 90),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z2162,Z6336,Z2162,Z2162⟩,⟨Z3317,Z7535,Z3317,Z3317⟩,(R (R Z4848 u76 76) u100 100)⟩,⟨⟨Z1080,(R Z5564 u93 93),Z1080,Z1080⟩,⟨Z2443,Z6708,Z2443,Z2443⟩,⟨Z3658,(R Z7753 u28 28),Z3658,Z3658⟩,(R (R (R Z5109 u20 20) u84 84) u93 93)⟩,⟨⟨Z1427,(R (R Z5687 u100 100) u112 112),Z1427,Z1427⟩,⟨Z2666,Z6860,Z2666,Z2666⟩,Z3886,(R Z5200 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5234 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1560,Z5766,Z1560,Z1560⟩,⟨(R Z2770 u118 118),Z6957,(R Z2770 u118 118),(R Z2770 u118 118)⟩,(R (R Z4140 u20 20) u84 84)⟩,⟨⟨(R Z462 u14 14),(R (R Z5343 u90 90) u107 107),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6000,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u121 Z3045 121),Z7270,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R (R Z4753 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z783 u8 8) u15 15),Z5471,(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,⟨Z2246,Z6448,Z2246,Z2246⟩,⟨Z3425,(R Z7595 u28 28),Z3425,Z3425⟩,(R (R (R Z5057 u20 20) u84 84) u90 90)⟩,⟨⟨(R u23 (R u7 Z1135 7) 23),Z5609,(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨(R u121 Z2538 121),Z6755,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3759,Z7849,Z3759,Z3759⟩,(R (R (R Z5133 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5253 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1634,(R Z5794 u107 107),Z1634,Z1634⟩,⟨(R u120 (R u104 Z2914 104) 120),Z7051,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R (R Z4182 u20 20) u84 84)⟩,⟨⟨Z547,(R (R Z5373 u90 90) u107 107),Z547,Z547⟩,⟨(R (R (R Z1893 u5 5) u38 38) u39 39),Z6120,(R (R (R Z1893 u5 5) u38 38) u39 39),(R (R (R Z1893 u5 5) u38 38) u39 39)⟩,⟨Z3124,Z7416,Z3124,Z3124⟩,(R Z4776 u76 76)⟩,⟨⟨Z881,(R Z5513 u93 93),Z881,Z881⟩,⟨Z2262,Z6512,Z2262,Z2262⟩,⟨Z3566,Z7654,Z3566,Z3566⟩,(R (R (R Z5075 u20 20) u84 84) u90 90)⟩,⟨⟨(R u57 Z1248 57),(R Z5634 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2585,Z6799,Z2585,Z2585⟩,Z3823,(R (R (R Z5161 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z5285 u112 112),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u1 Z1672 1),Z5827,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2951 121),Z7126,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4284 u90 90)⟩,⟨⟨(R u78 Z632 78),(R Z5393 u90 90),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u121 Z2119 121),Z6248,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3211,Z7486,Z3211,Z3211⟩,(R (R (R Z4819 u76 76) u93 93) u112 112)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5545 u93 93),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z2342 u110 110),Z6592,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3616,(R Z7737 u28 28),Z3616,Z3616⟩,(R (R (R Z5095 u20 20) u84 84) u112 112)⟩,⟨⟨Z1373,(R Z5671 u100 100),Z1373,Z1373⟩,⟨Z2645,(R Z6839 u28 28),Z2645,Z2645⟩,Z3873,(R (R Z5181 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z5309,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u102 Z1743 102),Z5871,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7195,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4492 u100 100)⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5423 u93 93),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z2177,Z6356,Z2177,Z2177⟩,⟨Z3339,Z7561,Z3339,Z3339⟩,(R Z4867 u76 76)⟩,⟨⟨Z1089,(R (R Z5568 u93 93) u112 112),Z1089,Z1089⟩,⟨(R (R (R Z2452 u103 103) u107 107) u112 112),Z6731,(R (R (R Z2452 u103 103) u107 107) u112 112),(R (R (R Z2452 u103 103) u107 107) u112 112)⟩,⟨Z3707,(R Z7764 u28 28),Z3707,Z3707⟩,(R (R (R Z5114 u20 20) u84 84) u93 93)⟩,⟨⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5693 u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2680,Z6865,Z2680,Z2680⟩,(R (R Z4004 u76 76) u100 100),(R Z5204 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5216,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1470 u30 30),(R Z5701 u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2719,Z6879,Z2719,Z2719⟩,(R Z4030 u76 76)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5328 u90 90) u93 93) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u102 Z1757 102),Z5964,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z3018,(R Z7217 u28 28),Z3018,Z3018⟩,(R Z4590 u107 107)⟩,⟨⟨(R u71 Z742 71),Z5435,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2194,Z6404,Z2194,Z2194⟩,⟨Z3355,(R Z7568 u28 28),Z3355,Z3355⟩,(R (R Z4875 u76 76) u107 107)⟩,⟨⟨Z1105,(R Z5576 u93 93),Z1105,Z1105⟩,⟨Z2467,Z6739,Z2467,Z2467⟩,⟨Z3715,Z7791,Z3715,Z3715⟩,(R (R (R Z5120 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5240 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1598,(R Z5773 u112 112),Z1598,Z1598⟩,⟨Z2825,Z6988,Z2825,Z2825⟩,(R (R (R Z4154 u20 20) u84 84) u107 107)⟩,⟨⟨Z503,(R Z5348 u90 90),Z503,Z503⟩,⟨Z1826,Z6016,Z1826,Z1826⟩,⟨(R u121 Z3059 121),Z7288,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107)⟩,⟨⟨(R u65 Z840 65),Z5487,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2251,Z6464,Z2251,Z2251⟩,⟨Z3441,Z7616,Z3441,Z3441⟩,(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R u23 (R u7 Z1145 7) 23),Z5616,(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨(R u121 Z2548 121),Z6761,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3775,(R (R Z5149 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5269,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1644,(R (R Z5801 u107 107) u112 112),Z1644,Z1644⟩,⟨(R u57 Z2940 57),Z7095,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4224⟩,⟨⟨Z555,(R Z5380 u90 90),Z555,Z555⟩,⟨(R Z1923 u103 103),Z6184,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7446 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R (R (R Z4787 u76 76) u90 90) u100 100)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5519 u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z6538 u28 28),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3575,(R Z7688 u28 28),Z3575,Z3575⟩,(R (R (R (R Z5081 u20 20) u84 84) u90 90) u112 112)⟩,⟨⟨(R Z1312 u28 28),Z5642,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2608 u118 118),Z6811,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3840,(R (R Z5167 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R Z5292 u112 112),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u65 Z1698 65),(R Z5838 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2956 121),Z7151,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4312 u90 90)⟩,⟨⟨(R u78 Z683 78),(R (R Z5401 u90 90) u112 112),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z2141,Z6284,Z2141,Z2141⟩,⟨(R Z3235 u64 64),Z7510,(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R (R Z4839 u76 76) u100 100)⟩,⟨⟨(R (R Z1070 u87 87) u93 93),(R (R Z5553 u93 93) u107 107),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u62 Z2354 62),Z6622,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3641,(R Z7744 u28 28),Z3641,Z3641⟩,(R (R Z5101 u20 20) u84 84)⟩,⟨⟨Z1384,(R (R Z5676 u100 100) u107 107),Z1384,Z1384⟩,⟨Z2658,(R Z6845 u28 28),Z2658,Z2658⟩,Z3878,(R (R Z5188 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5226 u93 93) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5753 u107 107),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2741,Z6888,Z2741,Z2741⟩,(R (R (R Z4126 u20 20) u84 84) u90 90)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5333 u90 90) u93 93) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1773,Z5980,Z1773,Z1773⟩,⟨(R u57 Z3022 57),Z7240,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4614 u107 107)⟩,⟨⟨(R u71 Z749 71),(R Z5446 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2210,Z6416,Z2210,Z2210⟩,⟨Z3375,Z7584,Z3375,Z3375⟩,(R (R Z4885 u76 76) u112 112)⟩,⟨⟨Z1119,(R Z5586 u93 93),Z1119,Z1119⟩,⟨(R (R Z2479 u40 40) u64 64),Z6745,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3725,Z7812,Z3725,Z3725⟩,(R (R Z5125 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5245,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1604 u87 87),Z5778,(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R u120 Z2852 120),Z7018,(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R (R (R Z4162 u20 20) u84 84) u112 112)⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R (R Z5354 u90 90) u100 100) u107 107),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1833,Z6028,Z1833,Z1833⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7354 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R (R Z4763 u20 20) u76 76) u84 84)⟩,⟨⟨(R u65 Z849 65),Z5494,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2255,Z6484,Z2255,Z2255⟩,⟨Z3471,Z7631,Z3471,Z3471⟩,(R (R Z5067 u20 20) u84 84)⟩,⟨⟨Z1182,(R Z5624 u107 107),Z1182,Z1182⟩,⟨Z2564,Z6785,Z2564,Z2564⟩,Z3783,(R (R Z5153 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5275,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1655 u128 128),(R Z5817 u112 112),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u57 Z2944 57),Z7100,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4240⟩,⟨⟨Z564,(R (R Z5384 u90 90) u107 107),Z564,Z564⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6200,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u62 Z3182 62),Z7466,(R u62 Z3182 62),(R u62 Z3182 62)⟩,(R (R Z4793 u76 76) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5524 u93 93) u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2297,(R Z6555 u28 28),Z2297,Z2297⟩,⟨Z3593,Z7714,Z3593,Z3593⟩,(R (R (R Z5086 u20 20) u84 84) u90 90)⟩,⟨⟨Z1358,Z5652,Z1358,Z1358⟩,⟨Z2619,Z6818,Z2619,Z2619⟩,Z3860,(R (R (R Z5172 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5299,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z1704 65),(R Z5843 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2960 121),Z7157,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4422 u100 100)⟩,⟨⟨(R u78 Z690 78),(R Z5410 u90 90),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z2159,Z6308,Z2159,Z2159⟩,⟨(R Z3259 u128 128),(R Z7524 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩,(R (R Z4843 u76 76) u100 100)⟩,⟨⟨Z1076,(R (R Z5559 u93 93) u112 112),Z1076,Z1076⟩,⟨Z2404,Z6672,Z2404,Z2404⟩,⟨Z3651,(R Z7750 u28 28),Z3651,Z3651⟩,(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107)⟩,⟨⟨Z1391,(R Z5681 u100 100),Z1391,Z1391⟩,⟨Z2663,Z6853,Z2663,Z2663⟩,Z3882,(R Z5195 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5230 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1555 23),(R Z5761 u112 112),(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨(R Z2766 u118 118),Z6916,(R Z2766 u118 118),(R Z2766 u118 118)⟩,(R (R (R Z4134 u20 20) u84 84) u93 93)⟩,⟨⟨Z436,(R (R Z5338 u90 90) u93 93),Z436,Z436⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z5992 u28 28),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R u57 Z3032 57),(R Z7254 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4686⟩,⟨⟨Z777,(R Z5453 u100 100),Z777,Z777⟩,⟨Z2243,Z6428,Z2243,Z2243⟩,⟨Z3420,(R Z7591 u28 28),Z3420,Z3420⟩,(R Z4890 u76 76)⟩,⟨⟨(R Z1127 u118 118),(R Z5592 u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2512 57),Z6752,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3739,Z7828,Z3739,Z3739⟩,(R (R (R Z5130 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5250 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5788,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2877 u87 87) u103 103),(R Z7043 u28 28),(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,(R (R Z4170 u20 20) u84 84)⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5358 u90 90) u100 100),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1840 u40 40),Z6080,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R Z3119 u128 128),Z7407,(R Z3119 u128 128),(R Z3119 u128 128)⟩,(R (R Z4768 u76 76) u90 90)⟩,⟨⟨(R u65 Z856 65),(R (R Z5509 u93 93) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2259,(R Z6496 u28 28),Z2259,Z2259⟩,⟨Z3531,(R Z7646 u28 28),Z3531,Z3531⟩,(R (R Z5072 u20 20) u84 84)⟩,⟨⟨Z1235,Z5631,Z1235,Z1235⟩,⟨Z2576,Z6791,Z2576,Z2576⟩,Z3803,(R (R (R (R Z5158 u20 20) u84 84) u107 107) u112 112)⟩⟩,⟨⟨⟨Z141,(R Z5279 u107 107),Z141,Z141⟩,⟨Z1659,(R Z5822 u112 112),Z1659,Z1659⟩,⟨(R u57 Z2948 57),Z7112,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4260 u90 90) u93 93)⟩,⟨⟨(R (R (R Z621 u5 5) u14 14) u15 15),(R (R Z5390 u90 90) u112 112),(R (R (R Z621 u5 5) u14 14) u15 15),(R (R (R Z621 u5 5) u14 14) u15 15)⟩,⟨(R u57 Z2095 57),Z6236,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3199 126),Z7483,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4807 u76 76)⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R (R Z5531 u93 93) u100 100),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z2318,(R Z6568 u28 28),Z2318,Z2318⟩,⟨Z3613,Z7729,Z3613,Z3613⟩,(R (R (R Z5090 u20 20) u84 84) u100 100)⟩,⟨⟨Z1369,(R Z5666 u100 100),Z1369,Z1369⟩,⟨Z2632,Z6831,Z2632,Z2632⟩,Z3864,(R (R (R Z5177 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u78 Z290 78),Z5305,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1734 u38 38),Z5856,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2964 121),Z7189,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4484 u100 100)⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5417 u90 90),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z2164,Z6340,Z2164,Z2164⟩,⟨Z3319,Z7549,Z3319,Z3319⟩,(R (R Z4859 u76 76) u107 107)⟩,⟨⟨Z1082,(R Z5565 u93 93),Z1082,Z1082⟩,⟨(R (R (R Z2448 u103 103) u107 107) u112 112),Z6714,(R (R (R Z2448 u103 103) u107 107) u112 112),(R (R (R Z2448 u103 103) u107 107) u112 112)⟩,⟨Z3661,(R Z7755 u28 28),Z3661,Z3661⟩,(R (R (R Z5110 u20 20) u84 84) u93 93)⟩,⟨⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5689 u100 100) u112 112),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2668,Z6861,Z2668,Z2668⟩,(R (R (R Z3978 u20 20) u76 76) u84 84),(R (R Z5201 u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5235 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1566,Z5767,Z1566,Z1566⟩,⟨Z2771,(R Z6961 u28 28),Z2771,Z2771⟩,(R (R (R Z4142 u20 20) u84 84) u100 100)⟩,⟨⟨(R u78 Z473 78),(R Z5344 u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6002,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u121 Z3046 121),Z7274,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93)⟩,⟨⟨(R u78 Z787 78),(R (R Z5474 u107 107) u112 112),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z2247,Z6452,Z2247,Z2247⟩,⟨Z3427,(R Z7596 u28 28),Z3427,Z3427⟩,(R (R Z5058 u20 20) u84 84)⟩,⟨⟨(R u23 (R u7 Z1137 7) 23),(R Z5610 u112 112),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨(R u121 Z2541 121),Z6756,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3760,Z7851,Z3760,Z3760⟩,(R (R (R Z5134 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5254 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1637,(R Z5795 u107 107),Z1637,Z1637⟩,⟨(R u120 (R u104 Z2923 104) 120),(R Z7072 u28 28),(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨Z548,(R Z5374 u90 90),Z548,Z548⟩,⟨(R (R (R Z1894 u5 5) u38 38) u39 39),Z6136,(R (R (R Z1894 u5 5) u38 38) u39 39),(R (R (R Z1894 u5 5) u38 38) u39 39)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7417,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R Z4777 u76 76) u112 112)⟩,⟨⟨Z882,(R (R Z5514 u93 93) u112 112),Z882,Z882⟩,⟨Z2264,Z6524,Z2264,Z2264⟩,⟨Z3568,Z7675,Z3568,Z3568⟩,(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100)⟩,⟨⟨(R u121 Z1276 121),(R Z5636 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2586,Z6803,Z2586,Z2586⟩,Z3830,(R (R (R Z5163 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),Z5286,(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨(R u65 Z1689 65),Z5830,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2952 121),Z7127,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4288 u90 90) u112 112)⟩,⟨⟨(R Z651 u93 93),(R Z5395 u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u121 Z2126 121),Z6252,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3231,(R Z7491 u28 28),Z3231,Z3231⟩,(R (R Z4820 u76 76) u93 93)⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z5546 u93 93),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R Z2344 u110 110),Z6594,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3618,(R Z7738 u28 28),Z3618,Z3618⟩,(R (R Z5096 u20 20) u84 84)⟩,⟨⟨Z1375,(R (R Z5672 u100 100) u107 107),Z1375,Z1375⟩,⟨Z2646,(R Z6840 u28 28),Z2646,Z2646⟩,Z3874,(R (R Z5182 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z5312,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u102 Z1744 102),Z5956,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7198,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4494 u100 100)⟩,⟨⟨(R u71 Z733 71),(R Z5425 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z2183 u110 110),Z6360,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3341,Z7562,Z3341,Z3341⟩,(R (R Z4868 u76 76) u107 107)⟩,⟨⟨(R Z1098 u30 30),(R (R Z5570 u93 93) u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2453 u103 103) u107 107),Z6732,(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,⟨Z3708,(R Z7765 u28 28),Z3708,Z3708⟩,(R (R (R Z5115 u20 20) u84 84) u100 100)⟩,⟨⟨(R (R Z1445 u76 76) u84 84),(R Z5694 u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u120 Z2693 120),Z6866,(R u120 Z2693 120),(R u120 Z2693 120)⟩,(R (R Z4014 u76 76) u107 107),(R Z5206 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5218,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z1471 u30 30),(R Z5703 u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2722,Z6880,Z2722,Z2722⟩,(R Z4042 u76 76)⟩,⟨⟨(R u1 Z398 1),(R (R Z5330 u90 90) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1758,Z5968,Z1758,Z1758⟩,⟨(R u57 Z3019 57),Z7219,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4594 u107 107) u112 112)⟩,⟨⟨(R u71 Z745 71),Z5437,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2196,Z6408,Z2196,Z2196⟩,⟨Z3357,Z7572,Z3357,Z3357⟩,(R (R Z4876 u76 76) u112 112)⟩,⟨⟨Z1107,(R Z5579 u93 93),Z1107,Z1107⟩,⟨(R (R Z2475 u40 40) u64 64),Z6741,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3716,Z7792,Z3716,Z3716⟩,(R (R Z5121 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5241,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1600 u87 87) u93 93),Z5774,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2836,Z6990,Z2836,Z2836⟩,(R (R (R Z4156 u20 20) u84 84) u107 107)⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z5350 u90 90),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1827,Z6020,Z1827,Z1827⟩,⟨Z3071,Z7290,Z3071,Z3071⟩,(R (R (R Z4760 u20 20) u76 76) u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z5488 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2252,Z6468,Z2252,Z2252⟩,⟨Z3443,Z7622,Z3443,Z3443⟩,(R (R (R Z5064 u20 20) u84 84) u107 107)⟩,⟨⟨(R u23 (R u7 Z1146 7) 23),(R Z5617 u107 107),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨(R u121 Z2550 121),Z6762,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3776,(R (R (R Z5150 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5270 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1646,(R Z5803 u107 107),Z1646,Z1646⟩,⟨(R u57 Z2941 57),Z7096,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4232⟩,⟨⟨Z557,(R Z5381 u90 90),Z557,Z557⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6188,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7449 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R (R Z4789 u76 76) u90 90)⟩,⟨⟨(R Z913 u84 84),(R Z5520 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R Z6542 u28 28),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3579,(R Z7693 u28 28),Z3579,Z3579⟩,(R (R (R Z5082 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R Z1314 u28 28) u30 30),Z5645,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2611 u118 118),Z6812,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3854,(R (R Z5168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5293 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z1700 65),(R Z5839 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2957 121),Z7154,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4374 u93 93) u100 100)⟩,⟨⟨(R u78 Z684 78),(R (R Z5402 u90 90) u112 112),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z2143,Z6292,Z2143,Z2143⟩,⟨Z3254,Z7518,Z3254,Z3254⟩,(R (R (R Z4840 u76 76) u100 100) u107 107)⟩,⟨⟨(R (R Z1073 u87 87) u93 93),(R (R Z5555 u93 93) u107 107),(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,⟨(R u62 Z2360 62),Z6638,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3642,(R Z7745 u28 28),Z3642,Z3642⟩,(R (R (R Z5102 u20 20) u84 84) u93 93)⟩,⟨⟨Z1388,(R (R Z5678 u100 100) u107 107),Z1388,Z1388⟩,⟨Z2660,(R Z6846 u28 28),Z2660,Z2660⟩,Z3879,(R (R Z5189 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5227 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5754 u107 107) u112 112),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2744,Z6899,Z2744,Z2744⟩,(R (R (R Z4128 u20 20) u84 84) u90 90)⟩,⟨⟨(R u65 Z427 65),(R (R Z5334 u90 90) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1787 u3 3) u39 39),Z5984,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R u57 Z3029 57),(R Z7249 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4616 u107 107)⟩,⟨⟨(R u71 Z751 71),(R (R Z5447 u100 100) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2212,Z6420,Z2212,Z2212⟩,⟨Z3376,(R Z7588 u28 28),Z3376,Z3376⟩,(R (R Z4887 u76 76) u112 112)⟩,⟨⟨(R Z1124 u118 118),(R Z5588 u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6746,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3733,Z7813,Z3733,Z3733⟩,(R (R Z5126 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5246,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1605 u87 87) u93 93),Z5779,(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨(R u120 Z2853 120),Z7031,(R u120 Z2853 120),(R u120 Z2853 120)⟩,(R (R (R Z4164 u20 20) u84 84) u112 112)⟩,⟨⟨Z531,(R (R Z5355 u90 90) u100 100),Z531,Z531⟩,⟨Z1834,Z6036,Z1834,Z1834⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7355 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R (R (R Z4764 u20 20) u76 76) u84 84)⟩,⟨⟨(R u65 Z851 65),Z5495,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2256,Z6486,Z2256,Z2256⟩,⟨Z3472,Z7637,Z3472,Z3472⟩,(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R u23 Z1184 23),(R Z5625 u112 112),(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨Z2570,Z6786,Z2570,Z2570⟩,Z3784,(R (R Z5155 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5276,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1656 u128 128),(R Z5818 u112 112),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u57 Z2945 57),Z7101,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4246⟩,⟨⟨(R Z572 u28 28),(R (R Z5386 u90 90) u107 107),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z2083,Z6202,Z2083,Z2083⟩,⟨(R u62 Z3189 62),Z7470,(R u62 Z3189 62),(R u62 Z3189 62)⟩,(R (R Z4797 u76 76) u90 90)⟩,⟨⟨Z917,(R (R (R Z5525 u93 93) u100 100) u112 112),Z917,Z917⟩,⟨Z2299,(R Z6556 u28 28),Z2299,Z2299⟩,⟨Z3594,Z7716,Z3594,Z3594⟩,(R (R (R Z5087 u20 20) u84 84) u90 90)⟩,⟨⟨(R Z1363 u28 28),(R (R Z5663 u100 100) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2620,Z6822,Z2620,Z2620⟩,Z3861,(R (R (R Z5173 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨Z247,Z5301,Z247,Z247⟩,⟨Z1712,(R Z5845 u112 112),Z1712,Z1712⟩,⟨(R u121 Z2961 121),Z7161,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4464⟩,⟨⟨(R u78 Z692 78),(R Z5411 u90 90),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z2160,Z6316,Z2160,Z2160⟩,⟨(R Z3260 u128 128),(R Z7527 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩,(R (R Z4844 u76 76) u100 100)⟩,⟨⟨Z1077,(R Z5560 u93 93),Z1077,Z1077⟩,⟨Z2407,Z6690,Z2407,Z2407⟩,⟨Z3654,(R Z7751 u28 28),Z3654,Z3654⟩,(R (R (R Z5107 u20 20) u84 84) u93 93)⟩,⟨⟨Z1392,(R Z5685 u100 100),Z1392,Z1392⟩,⟨Z2664,Z6856,Z2664,Z2664⟩,Z3883,(R (R Z5196 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5231 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1557,Z5762,Z1557,Z1557⟩,⟨(R Z2767 u118 118),Z6939,(R Z2767 u118 118),(R Z2767 u118 118)⟩,(R (R (R Z4136 u20 20) u84 84) u93 93)⟩,⟨⟨Z440,(R (R Z5339 u90 90) u93 93),Z440,Z440⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z5996,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u57 Z3033 57),Z7261,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R (R Z4751 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R (R Z779 u8 8) u14 14) u15 15),(R Z5466 u112 112),(R (R (R Z779 u8 8) u14 14) u15 15),(R (R (R Z779 u8 8) u14 14) u15 15)⟩,⟨Z2244,Z6440,Z2244,Z2244⟩,⟨Z3422,(R Z7593 u28 28),Z3422,Z3422⟩,(R Z4893 u76 76)⟩,⟨⟨(R Z1128 u118 118),(R Z5596 u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u57 Z2518 57),Z6753,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3756,Z7829,Z3756,Z3756⟩,(R (R (R (R Z5131 u20 20) u84 84) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5251 u100 100) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5790 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u104 Z2910 104) 120),Z7044,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,(R (R Z4174 u20 20) u84 84)⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5361 u90 90) u100 100),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1844 u40 40),Z6086,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R Z3120 u128 128),Z7409,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R Z4772 u76 76) u100 100)⟩,⟨⟨Z859,(R Z5511 u93 93),Z859,Z859⟩,⟨Z2260,Z6500,Z2260,Z2260⟩,⟨Z3563,(R Z7648 u28 28),Z3563,Z3563⟩,(R (R (R Z5073 u20 20) u84 84) u90 90)⟩,⟨⟨(R u57 Z1239 57),(R Z5632 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2581,(R Z6796 u28 28),Z2581,Z2581⟩,Z3805,(R (R (R Z5159 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R Z5283 u107 107),(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R u1 Z1663 1),Z5823,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2949 121),Z7116,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4264 u90 90)⟩,⟨⟨(R u78 Z626 78),(R Z5391 u90 90),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u121 Z2115 121),Z6240,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3206 126),Z7484,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R (R Z4814 u76 76) u93 93) u100 100)⟩,⟨⟨Z958,(R Z5543 u93 93),Z958,Z958⟩,⟨Z2320,Z6576,Z2320,Z2320⟩,⟨Z3614,Z7731,Z3614,Z3614⟩,(R (R Z5092 u20 20) u84 84)⟩,⟨⟨Z1370,(R Z5667 u100 100),Z1370,Z1370⟩,⟨Z2634,Z6835,Z2634,Z2634⟩,Z3866,(R (R Z5178 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u102 (R u78 Z291 78) 102),Z5306,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R Z1735 u38 38),Z5858,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7191,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4486 u100 100) u112 112)⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z5419 u93 93) u100 100),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z2166,Z6348,Z2166,Z2166⟩,⟨Z3321,Z7550,Z3321,Z3321⟩,(R (R Z4861 u76 76) u112 112)⟩,⟨⟨Z1083,(R (R Z5566 u93 93) u112 112),Z1083,Z1083⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),Z6724,(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,⟨Z3663,(R Z7756 u28 28),Z3663,Z3663⟩,(R (R (R Z5111 u20 20) u84 84) u93 93)⟩,⟨⟨(R (R Z1442 u84 84) u90 90),(R (R Z5691 u100 100) u112 112),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2669,Z6862,Z2669,Z2669⟩,(R (R (R Z3980 u20 20) u76 76) u84 84),(R Z5202 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5237,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1585,(R Z5768 u112 112),Z1585,Z1585⟩,⟨(R u62 Z2777 62),Z6976,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R (R Z4144 u20 20) u84 84) u100 100)⟩,⟨⟨(R u78 Z484 78),(R (R Z5345 u90 90) u112 112),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1820,Z6004,Z1820,Z1820⟩,⟨(R u121 Z3048 121),Z7275,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R (R Z4755 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u112 112),(R Z5475 u107 107),(R (R (R Z809 u72 72) u76 76) u112 112),(R (R (R Z809 u72 72) u76 76) u112 112)⟩,⟨Z2248,(R Z6454 u28 28),Z2248,Z2248⟩,⟨Z3428,Z7599,Z3428,Z3428⟩,(R (R (R Z5059 u20 20) u84 84) u93 93)⟩,⟨⟨(R u23 (R u7 Z1139 7) 23),Z5611,(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨(R u121 Z2542 121),Z6757,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3762,(R (R (R Z5136 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5256 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1638,(R (R Z5796 u107 107) u112 112),Z1638,Z1638⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z7075,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,(R (R Z4188 u20 20) u84 84)⟩,⟨⟨Z550,(R (R Z5375 u90 90) u112 112),Z550,Z550⟩,⟨(R u102 Z1902 102),Z6138,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7427,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4778 u76 76)⟩,⟨⟨Z897,(R Z5515 u93 93),Z897,Z897⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z6528,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3569,Z7682,Z3569,Z3569⟩,(R (R (R Z5078 u20 20) u84 84) u90 90)⟩,⟨⟨(R u121 Z1277 121),(R Z5637 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2596,Z6804,Z2596,Z2596⟩,Z3833,(R (R (R Z5164 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),Z5287,(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨(R u65 Z1692 65),Z5833,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2953 121),(R Z7133 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4292 u90 90)⟩,⟨⟨(R u78 Z679 78),(R Z5396 u90 90),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u121 Z2128 121),(R Z6256 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3232 u64 64),Z7499,(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R (R Z4829 u76 76) u107 107)⟩,⟨⟨Z1023,(R Z5549 u93 93),Z1023,Z1023⟩,⟨(R Z2345 u110 110),Z6600,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3619,(R Z7739 u28 28),Z3619,Z3619⟩,(R (R Z5097 u20 20) u84 84)⟩,⟨⟨Z1377,(R (R (R Z5673 u100 100) u107 107) u112 112),Z1377,Z1377⟩,⟨Z2652,(R Z6841 u28 28),Z2652,Z2652⟩,Z3875,(R (R Z5183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R (R u71 Z333 71) u72 72) u87 87) u103 103),(R (R Z5315 u90 90) u100 100),(R (R (R (R u71 Z333 71) u72 72) u87 87) u103 103),(R (R (R (R u71 Z333 71) u72 72) u87 87) u103 103)⟩,⟨Z1746,Z5958,Z1746,Z1746⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7200,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4498 u100 100)⟩,⟨⟨(R u71 Z736 71),(R Z5429 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z2185 u110 110),(R Z6364 u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3351,Z7563,Z3351,Z3351⟩,(R (R (R Z4869 u76 76) u107 107) u112 112)⟩,⟨⟨(R Z1101 u30 30),(R (R Z5571 u93 93) u112 112),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2455,Z6735,Z2455,Z2455⟩,⟨Z3710,(R Z7767 u28 28),Z3710,Z3710⟩,(R (R Z5117 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5696 u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u120 Z2697 120),Z6867,(R u120 Z2697 120),(R u120 Z2697 120)⟩,(R Z4018 u76 76),(R Z5207 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23407 ok23407)
