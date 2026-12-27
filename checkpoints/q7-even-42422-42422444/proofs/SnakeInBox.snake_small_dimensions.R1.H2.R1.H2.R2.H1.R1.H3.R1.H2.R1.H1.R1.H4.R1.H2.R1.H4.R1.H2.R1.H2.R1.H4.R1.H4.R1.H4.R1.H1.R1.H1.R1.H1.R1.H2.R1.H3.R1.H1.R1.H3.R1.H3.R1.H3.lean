import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s30261 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 837764092583575559) (lf 155653) (lf 155653)) (node (lf 103915728511141) (lf 1144030862041055272) (lf 103915728511141) (lf 103915728511141)) (node (lf 1827015) (lf 1117009263874359380) (lf 1827015) (lf 1827015)) (node (lf 2089211) (lf 6051252706886319079432) (lf 2089211) (lf 2089211))) (node (node (lf 81000834017446539126980612) (lf 8412634115505134338072) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11585104751532957909034) (lf 1026915280154820652) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825498701915) (lf 1130491476795719692) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162383) (lf 8781541968785162420236) (lf 3162383) (lf 3162383))) (node (node (lf 10805780631) (lf 119859250413626) (lf 10805780631) (lf 10805780631)) (node (lf 46734143692867) (lf 1116994970222805046) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407143526567) (lf 1103489671583268896) (lf 131407143526567) (lf 131407143526567)) (node (lf 3522875) (lf 882806692772347936) (lf 3522875) (lf 3522875))) (node (node (lf 12013887651) (lf 837764092583575592) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 900825485704495168) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958065) (lf 134701986414640) (lf 1958065) (lf 1958065)) (node (lf 3162479) (lf 130854232637544) (lf 3162479) (lf 3162479)))) (node (node (node (lf 106663500726404) (lf 125351439925259) (lf 106663500726404) (lf 106663500726404)) (node (lf 1958059) (lf 136347495776296) (lf 1958059) (lf 1958059)) (node (lf 1843353) (lf 9150612004428334268512) (lf 1843353) (lf 1843353)) (node (lf 2007229) (lf 6494019600652427411464) (lf 2007229) (lf 2007229))) (node (node (lf 3288604689) (lf 15301640232) (lf 3288604689) (lf 3288604689)) (node (lf 12953559213) (lf 918839882200645684) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348640) (lf 134699570495500) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3244315) (lf 738671709728833556) (lf 3244315) (lf 3244315))) (node (node (lf 10404368998033136959498) (lf 139650862661696) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125908377247941) (lf 1026937269984591926) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500754985) (lf 1103489671851704356) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260743) (lf 891813892295540772) (lf 3260743) (lf 3260743))) (node (node (lf 125355869642914) (lf 119852807651368) (lf 125355869642914) (lf 125355869642914)) (node (lf 13758931085) (lf 1144019866924957760) (lf 13758931085) (lf 13758931085)) (node (lf 111830139851395718072385586) (lf 1130512370872401982) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3473785))) (node (node (node (lf 10000375941) (lf 139648178307096) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 981879282806997036) (lf 1466419) (lf 1466419)) (node (lf 51133398212635) (lf 1130480481410842632) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249067257) (lf 5682263784414951669772) (lf 17249067257) (lf 17249067257))) (node (node (lf 12013756563) (lf 11543593004) (lf 12013756563) (lf 12013756563)) (node (lf 139650863194298) (lf 1008918473160097844) (lf 139650863194298) (lf 139650863194298)) (node (lf 15369789635) (lf 1103478675795738646) (lf 15369789635) (lf 15369789635)) (node (lf 3457321) (lf 738672809240461334) (lf 3457321) (lf 3457321))) (node (node (lf 4228112407) (lf 136353133035596) (lf 4228112407) (lf 4228112407)) (node (lf 15503794375) (lf 136347495776310) (lf 15503794375) (lf 15503794375)) (node (lf 109412288176133265261609002) (lf 1103486373450989606) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3359067) (lf 882806693175001126) (lf 3359067) (lf 3359067))) (node (node (lf 57727649128487) (lf 864793387331960872) (lf 57727649128487) (lf 57727649128487)) (node (lf 6107603027) (lf 1026930673317609544) (lf 6107603027) (lf 6107603027)) (node (lf 991349) (lf 1103492972668338246) (lf 991349) (lf 991349)) (lf 3506559))) (node (node (node (lf 79791760605864921497911300) (lf 1143997876691959832) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 65425170161703) (lf 918828889097732140) (lf 65425170161703) (lf 65425170161703)) (node (lf 9224371956382669815962) (lf 1130507969201946632) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3350935) (lf 6493929530858903093260) (lf 3350935) (lf 3350935))) (node (node (lf 1237015) (lf 12482723894) (lf 1237015) (lf 1237015)) (node (lf 9445602263833815416992) (lf 1144037459110920244) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1099008066820260036) (lf 1103478676064174106) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3309873) (lf 909809595080851478) (lf 3309873) (lf 3309873))) (node (node (lf 15033958561) (lf 126458870415456) (lf 15033958561) (lf 15033958561)) (node (lf 1646729) (lf 8412634134196832010298) (lf 1646729) (lf 1646729)) (node (lf 15906676909) (lf 1103490771766001706) (lf 15906676909) (lf 15906676909)) (node (lf 3391845) (lf 855785096081817648) (lf 3391845) (lf 3391845))) (node (node (lf 102266125508770) (lf 1026930672914726952) (lf 102266125508770) (lf 102266125508770)) (node (lf 51132995625029) (lf 1117004865827848268) (lf 51132995625029) (lf 51132995625029)) (node (lf 2040055) (lf 5460866824533992112136) (lf 2040055) (lf 2040055)) (lf 13690830859)))) (node (node (node (node (lf 286731) (lf 125351036878859) (lf 286731) (lf 286731)) (node (lf 6936768500368374268044) (lf 1144034160575987752) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1630359) (lf 1008926170412744794) (lf 1630359) (lf 1630359)) (node (lf 1007709) (lf 720650714149552136) (lf 1007709) (lf 1007709))) (node (node (lf 13691363460) (lf 9150566928849641881624) (lf 13691363460) (lf 13691363460)) (node (lf 105016045559987) (lf 1116987273641803820) (lf 105016045559987) (lf 105016045559987)) (node (lf 12913153249393756454942) (lf 1103475376589717516) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293455) (lf 7453160227091591118868) (lf 3293455) (lf 3293455))) (node (node (lf 10805780629) (lf 12483117114) (lf 10805780629) (lf 10805780629)) (node (lf 55531042054213) (lf 1026926274868150326) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 1130525562998865952) (lf 131407143297191) (lf 131407143297191)) (node (lf 3350935) (lf 101165808025632) (lf 3350935) (lf 3350935))) (node (node (lf 55528894275619) (lf 954857684640038952) (lf 55528894275619) (lf 55528894275619)) (node (lf 12249124504285601153092) (lf 8265096213702441074752) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 958563) (lf 138001461477438) (lf 958563) (lf 958563)) (node (lf 3285391) (lf 8781541999571487998020) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 10200989720) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176731369638) (lf 864785690750517292) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 15101239497) (lf 9372063005305799114848) (lf 15101239497) (lf 15101239497)) (node (lf 9445858999802391134396) (lf 7453277314084833198088) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 3422724115) (lf 17046683688) (lf 3422724115) (lf 3422724115)) (node (lf 69823350956091) (lf 1026926274868150324) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843423) (lf 138001058529300) (lf 1843423) (lf 1843423)) (node (lf 3211553) (lf 6494019607249497178132) (lf 3211553) (lf 3211553))) (node (node (lf 12483518610) (lf 123158724870216) (lf 12483518610) (lf 12483518610)) (node (lf 8412670172896167502018) (lf 1144030862041055286) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731139051561) (lf 1130525563267301412) (lf 57731139051561) (lf 57731139051561)) (node (lf 3162443) (lf 855774096133701668) (lf 3162443) (lf 3162443))) (node (node (lf 125355869642884) (lf 136347495333928) (lf 125355869642884) (lf 125355869642884)) (node (lf 5302214727) (lf 8486421118188385828936) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 134702925938750) (lf 2007219) (lf 2007219)) (lf 3219847))) (node (node (node (lf 13221666949) (lf 918817891967893528) (lf 13221666949) (lf 13221666949)) (node (lf 3557187603) (lf 8043618180232095678508) (lf 3557187603) (lf 3557187603)) (node (lf 50033349713947) (lf 1103469878763061256) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105593) (lf 6272559594774731063308) (lf 2105593) (lf 2105593))) (node (node (lf 46732801122323) (lf 12482723892) (lf 46732801122323) (lf 46732801122323)) (node (lf 175926223028256) (lf 981901273039798324) (lf 175926223028256) (lf 175926223028256)) (node (lf 1035953273856082082) (lf 1103489670912180246) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244331) (lf 6494019608349008805910) (lf 3244331) (lf 3244331))) (node (node (lf 35736342749209) (lf 125358553464916) (lf 35736342749209) (lf 35736342749209)) (node (lf 57729259987013) (lf 7822284280641524072506) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 1130512369261789222) (lf 1941613) (lf 1941613)) (node (lf 3490139) (lf 101166210678822) (lf 3490139) (lf 3490139))) (node (node (lf 57727112224777) (lf 1008908577555300392) (lf 57727112224777) (lf 57727112224777)) (node (lf 6107586579) (lf 1144024264971468872) (lf 6107586579) (lf 6107586579)) (node (lf 2040053) (lf 134703462809670) (lf 2040053) (lf 2040053)) (lf 327691))) (node (node (node (lf 109961364447364) (lf 1116976278525100056) (lf 109961364447364) (lf 109961364447364)) (node (lf 11437512780695877238806) (lf 8486457131592242069548) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241869901) (lf 1130512367248523272) (lf 6241869901) (lf 6241869901)) (node (lf 3547567) (lf 828750301761896460) (lf 3547567) (lf 3547567))) (node (node (lf 10256632915856606773254) (lf 14227767350) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5570601027) (lf 1144039658134208564) (lf 5570601027) (lf 5570601027)) (node (lf 1892455) (lf 1130511268944838682) (lf 1892455) (lf 1892455)) (node (lf 3473717) (lf 828753601236353050) (lf 3473717) (lf 3473717))) (node (node (lf 2617548835) (lf 126459138850916) (lf 2617548835) (lf 2617548835)) (node (lf 58829979607107) (lf 8486484160886587736122) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324303) (lf 138000118644778) (lf 69826438324303) (lf 69826438324303)) (node (lf 3539301) (lf 882802290967740464) (lf 3539301) (lf 3539301))) (node (node (lf 59926672416811) (lf 1144024264971190312) (lf 59926672416811) (lf 59926672416811)) (node (lf 12544308438262509879364) (lf 9150566961834990714964) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2039929) (lf 5903624711100845686792) (lf 2039929) (lf 2039929)) (lf 14630469643)))) (node (node (node (node (lf 548899) (lf 864793387331960839) (lf 548899) (lf 548899)) (node (lf 8707709974640019669132) (lf 1117015860944044072) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966907031) (lf 9150612001129799385178) (lf 14966907031) (lf 14966907031)) (node (lf 2056429) (lf 828752500516749320) (lf 2056429) (lf 2056429))) (node (node (lf 253969) (lf 442408) (lf 253969) (lf 253969)) (node (lf 105015911276699) (lf 125351036895284) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321435) (lf 134702523580428) (lf 15101321435) (lf 15101321435)) (node (lf 3162391) (lf 7010483405318030360596) (lf 3162391) (lf 3162391))) (node (node (lf 10805780617) (lf 112163071557696) (lf 10805780617) (lf 10805780617)) (node (lf 112713432342723) (lf 918844280247222326) (lf 112713432342723) (lf 112713432342723)) (node (lf 1071983720075411622) (lf 1103475378200330276) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3506497) (lf 828753601907441700) (lf 3506497) (lf 3506497))) (node (node (lf 55528894308389) (lf 94565113888808) (lf 55528894308389) (lf 55528894308389)) (node (lf 12249124504285601103884) (lf 9150539929242110165056) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 974931) (lf 138002266783818) (lf 974931) (lf 974931)) (node (lf 3359091) (lf 1071965570348154950) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630618117) (lf 112160387203096) (lf 4630618117) (lf 4630618117)) (node (lf 11215908654132547092496) (lf 1026915279751774252) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 16711852185) (lf 1144039658134257764) (lf 16711852185) (lf 16711852185)) (node (lf 14093884496544902529118) (lf 7231979435594699227144) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5570256915) (lf 105564659515436) (lf 5570256915) (lf 5570256915)) (node (lf 69823216705567) (lf 954873077803057204) (lf 69823216705567) (lf 69823216705567)) (node (lf 2105569) (lf 1130512368053829652) (lf 2105569) (lf 2105569)) (node (lf 3227941) (lf 7453376399873705295892) (lf 3227941) (lf 3227941))) (node (node (lf 119859250946194) (lf 136352864600136) (lf 119859250946194) (lf 119859250946194)) (node (lf 8412670172895966150788) (lf 1144034160575987766) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030211084331) (lf 1103475378334548006) (lf 61030211084331) (lf 61030211084331)) (node (lf 3457357) (lf 999889284209819684) (lf 3457357) (lf 3457357))) (node (node (lf 10847144904496058220550) (lf 109955995058216) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7449731143) (lf 8265096218100487585864) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 1130512371275055172) (lf 2023603) (lf 2023603)) (lf 3441021))) (node (node (node (lf 319495) (lf 1026904284635398168) (lf 319495) (lf 319495)) (node (lf 102266595197074) (lf 7527172396562072010796) (lf 102266595197074) (lf 102266595197074)) (node (lf 104576584816600607743361050) (lf 1103473177297993736) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17248821441) (lf 7231790286609372577804) (lf 17248821441) (lf 17248821441))) (node (node (lf 10182981059645284720658) (lf 14227767348) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 106115691389089) (lf 116555346772020) (lf 106115691389089) (lf 106115691389089)) (node (lf 59930430971941) (lf 1130525562327777302) (lf 59930430971941) (lf 59930430971941)) (node (lf 3375405) (lf 7305703369191469744150) (lf 3375405) (lf 3375405))) (node (node (lf 53330676293649) (lf 139652204838996) (lf 53330676293649) (lf 53330676293649)) (node (lf 1477237857281671176) (lf 8486367067296275890234) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7315693645) (lf 134701315325990) (lf 7315693645) (lf 7315693645)) (node (lf 3342687) (lf 891803992664358950) (lf 3342687) (lf 3342687))) (node (node (lf 10920940892388331913224) (lf 954868679756480552) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14295916739) (lf 9150539935839179931724) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 1130525565817438282) (lf 8523817079) (lf 8523817079)) (lf 425995))) (node (node (node (lf 106507) (lf 8486340027006813945880) (lf 106507) (lf 106507)) (node (lf 136352328261784) (lf 8265123224305089069100) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101305051) (lf 134699302060040) (lf 15101305051) (lf 15101305051)) (node (lf 3227913) (lf 738667311682322444) (lf 3227913) (lf 3227913))) (node (node (lf 18143619768341) (lf 15435874358) (lf 18143619768341) (lf 18143619768341)) (node (lf 14161584323) (lf 900822184887795766) (lf 14161584323) (lf 14161584323)) (node (lf 65427989127207) (lf 137999044902938) (lf 65427989127207) (lf 65427989127207)) (node (lf 3408183) (lf 738678306798600224) (lf 3408183) (lf 3408183))) (node (node (lf 2886000675) (lf 15435907174) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 1026922976736215098) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1648386740300070990) (lf 1130507971886301232) (lf 1648386740300070990) (lf 1648386740300070990)) (node (lf 3342697) (lf 891817192172601406) (lf 3342697) (lf 3342697))) (node (node (lf 11068262641749675245580) (lf 1026932871938015272) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12544308438262509764628) (lf 9150593983432754987092) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 206716307144808) (lf 828743704423596040) (lf 206716307144808) (lf 206716307144808)) (lf 15435874315)))) (node (node (node (node (lf 1597573) (lf 112157300195339) (lf 1597573) (lf 1597573)) (node (lf 1564849) (lf 1144039658134208552) (lf 1564849) (lf 1564849)) (node (lf 2040021) (lf 1144034160576118874) (lf 2040021) (lf 2040021)) (node (lf 2105565) (lf 828753600028393480) (lf 2105565) (lf 2105565))) (node (node (lf 2214731789) (lf 13690830888) (lf 2214731789) (lf 2214731789)) (node (lf 9224218816401005428890) (lf 1008908577555300404) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139653010940122) (lf 1130512367516958732) (lf 139653010940122) (lf 139653010940122)) (node (lf 3293463) (lf 6272631656766815633428) (lf 3293463) (lf 3293463))) (node (node (lf 1269787) (lf 125357211287616) (lf 1269787) (lf 1269787)) (node (lf 117111747322053) (lf 1144024264971190326) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500755045) (lf 134702523777060) (lf 66527500755045) (lf 66527500755045)) (node (lf 3195205) (lf 828759099465662500) (lf 3195205) (lf 3195205))) (node (node (lf 88255274378863047984037892) (lf 105557411659816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112713566560397) (lf 1026926275271098432) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007667) (lf 134706147819630) (lf 1007667) (lf 1007667)) (lf 3375481))) (node (node (node (lf 9463472261) (lf 125354526933016) (lf 9463472261) (lf 9463472261)) (node (lf 11215908654132547092496) (lf 1144008871808237612) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 52233044189259) (lf 138000118751274) (lf 52233044189259) (lf 52233044189259)) (node (lf 9445881521099734106334) (lf 891787499989942280) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14161191059) (lf 119858310889516) (lf 14161191059) (lf 14161191059)) (node (lf 12953575611) (lf 109958276907060) (lf 12953575611) (lf 12953575611)) (node (lf 6913040483) (lf 1130488178931875862) (lf 6913040483) (lf 6913040483)) (node (lf 3260711) (lf 720658410730946582) (lf 3260711) (lf 3260711))) (node (node (lf 6375612447) (lf 123158993305676) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 1144039658134208566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076801067) (lf 101166210785318) (lf 61030076801067) (lf 61030076801067)) (node (lf 3424597) (lf 7010555472807673069606) (lf 3424597) (lf 3424597))) (node (node (lf 26940786663461) (lf 126450682740776) (lf 26940786663461) (lf 26940786663461)) (node (lf 1843405) (lf 981894677043822664) (lf 1843405) (lf 1843405)) (node (lf 1859763) (lf 1130525565414785092) (lf 1859763) (lf 1859763)) (lf 3359103))) (node (node (node (lf 22541666230281) (lf 8412490000317058220056) (lf 22541666230281) (lf 22541666230281)) (node (lf 1387172460461588500) (lf 900814490588217388) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245001371) (lf 1130500272620437512) (lf 122610245001371) (lf 122610245001371)) (node (lf 3252619) (lf 666609717644263436) (lf 3252619) (lf 3252619))) (node (node (lf 116558434312338) (lf 15435874356) (lf 116558434312338) (lf 116558434312338)) (node (lf 106115288670369) (lf 1117012562409111604) (lf 106115288670369) (lf 106115288670369)) (node (lf 107598678076773038304280612) (lf 1130491477735243802) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522861) (lf 7453376400973216923670) (lf 3522861) (lf 3522861))) (node (node (lf 87046201075363972919787536) (lf 14630600794) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13490512009) (lf 8265042167208377647162) (lf 13490512009) (lf 13490512009)) (node (lf 1941733) (lf 1130500274902138922) (lf 1941733) (lf 1941733)) (node (lf 3490145) (lf 891813892698193962) (lf 3490145) (lf 3490145))) (node (node (lf 10994736873683535806474) (lf 1116998268757737512) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1728659) (lf 9150611993433217990732) (lf 1728659) (lf 1728659)) (node (lf 8523800631) (lf 134705073422430) (lf 8523800631) (lf 8523800631)) (lf 12482723851))) (node (node (node (lf 1155085) (lf 7527172385566955733016) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 9371927868729675431980) (lf 1531963) (lf 1531963)) (node (lf 15101305037) (lf 1130484879725854732) (lf 15101305037) (lf 15101305037)) (node (lf 3178765) (lf 792710507210866700) (lf 3178765) (lf 3178765))) (node (node (lf 1261025489527685140) (lf 105565599039546) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 14161633475) (lf 1008908577555300406) (lf 14161633475) (lf 14161633475)) (node (lf 65428391780391) (lf 1103478676466827296) (lf 65428391780391) (lf 65428391780391)) (node (lf 3359035) (lf 828755800662294560) (lf 3359035) (lf 3359035))) (node (node (lf 12013838499) (lf 17046683754) (lf 12013838499) (lf 12013838499)) (node (lf 14631403723) (lf 1144016568390074426) (lf 14631403723) (lf 14631403723)) (node (lf 17114718439) (lf 1103492971191943216) (lf 17114718439) (lf 17114718439)) (node (lf 3457387) (lf 1071961177267748926) (lf 3457387) (lf 3457387))) (node (node (lf 97318390292645) (lf 1026937269984591912) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002017000365523092) (lf 9150611997831264501844) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1040507) (lf 6124994647185017716744) (lf 1040507) (lf 1040507)) (lf 94560953106443))))) (node (node (node (node (node (lf 286725) (lf 918828887084204043) (lf 286725) (lf 286725)) (node (lf 97318390243469) (lf 1008926169741606952) (lf 97318390243469) (lf 97318390243469)) (node (lf 2023647) (lf 1144030862041235540) (lf 2023647) (lf 2023647)) (node (lf 2056411) (lf 6125039683181291503624) (lf 2056411) (lf 2056411))) (node (node (lf 9887797121270329483274) (lf 9150503878454858579992) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11585104751532957909018) (lf 9150611975841031946284) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701903) (lf 1103472078054785036) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211535) (lf 6051207677487115059220) (lf 3211535) (lf 3211535))) (node (node (lf 101715094462601) (lf 123157785346106) (lf 101715094462601) (lf 101715094462601)) (node (lf 55530236715075) (lf 1144016568389681206) (lf 55530236715075) (lf 55530236715075)) (node (lf 127008828350631) (lf 1130512368859136032) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244351) (lf 891813892027105312) (lf 3244351) (lf 3244351))) (node (node (lf 15235113123) (lf 864785690750451752) (lf 15235113123) (lf 15235113123)) (node (lf 51132458688525) (lf 9371846814931498893376) (lf 51132458688525) (lf 51132458688525)) (node (lf 1941681) (lf 138000521297968) (lf 1941681) (lf 1941681)) (node (lf 3211631) (lf 7305793463174249873470) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1089541) (lf 10200875032) (lf 1089541) (lf 1089541)) (node (lf 1564839) (lf 139646433312808) (lf 1564839) (lf 1564839)) (node (lf 2040009) (lf 9150621011627589025888) (lf 2040009) (lf 2040009)) (node (lf 1941725) (lf 828759097586614280) (lf 1941725) (lf 1941725))) (node (node (lf 1204243) (lf 15435874344) (lf 1204243) (lf 1204243)) (node (lf 105565801365676) (lf 954868679756480564) (lf 105565801365676) (lf 105565801365676)) (node (lf 1585320401457348640) (lf 1130534357749841932) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3277083) (lf 6494001592850987663380) (lf 3277083) (lf 3277083))) (node (node (lf 10404369013426501148682) (lf 112163608428616) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 117111747289221) (lf 1035944469373550646) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273269289) (lf 1103490771363348516) (lf 57731273269289) (lf 57731273269289)) (node (lf 3293511) (lf 909828290805055524) (lf 3293511) (lf 3293511))) (node (node (lf 1026915284114751620) (lf 123151745187880) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14832738445) (lf 9372062987713613070400) (lf 14832738445) (lf 14832738445)) (node (lf 2023669) (lf 1130514569895690302) (lf 2023669) (lf 2023669)) (lf 3506553))) (node (node (node (lf 11074117765) (lf 774702701744554008) (lf 11074117765) (lf 11074117765)) (node (lf 3691421747) (lf 1026915279751790636) (lf 3691421747) (lf 3691421747)) (node (lf 52232909905995) (lf 1130484879457419272) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105599) (lf 5903624713299868942348) (lf 2105599) (lf 2105599))) (node (node (lf 14161240211) (lf 136350985551916) (lf 14161240211) (lf 14161240211)) (node (lf 1581121) (lf 1026932871938015284) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 1130500273559961622) (lf 15369789603) (lf 15369789603)) (node (lf 3522857) (lf 8781388851895389683734) (lf 3522857) (lf 3522857))) (node (node (lf 6375596055) (lf 139651667968076) (lf 6375596055) (lf 6375596055)) (node (lf 15503777987) (lf 139646433312822) (lf 15503777987) (lf 15503777987)) (node (lf 109412288176133265261412394) (lf 1130507971215212582) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3391835) (lf 891813892429758502) (lf 3391835) (lf 3391835))) (node (node (lf 57727112241161) (lf 900822184887795752) (lf 57727112241161) (lf 57727112241161)) (node (lf 5704933443) (lf 9150611991234194735176) (lf 5704933443) (lf 5704933443)) (node (lf 958565) (lf 1130514570432561222) (lf 958565) (lf 958565)) (lf 3539327))) (node (node (node (lf 79791760605869319544422404) (lf 837753097467379736) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 65425170161687) (lf 9150503889449974857772) (lf 65425170161687) (lf 65425170161687)) (node (lf 1810525) (lf 1103489669972656136) (lf 1810525) (lf 1810525)) (node (lf 3416479) (lf 7305586270103599759372) (lf 3416479) (lf 3416479))) (node (node (lf 84022336846697872777953286) (lf 12885426230) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1597507) (lf 1035953265466703924) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260004) (lf 1130500273828397082) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3375413) (lf 8781559988681230073878) (lf 3375413) (lf 3375413))) (node (node (lf 123158188531864) (lf 15033253984) (lf 123158188531864) (lf 123158188531864)) (node (lf 1663051) (lf 918836585679126586) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 1130512369530224682) (lf 15906480301) (lf 15906480301)) (node (lf 3424613) (lf 891813893100847152) (lf 3424613) (lf 3424613))) (node (node (lf 1417261) (lf 1035937872303685672) (lf 1417261) (lf 1417261)) (node (lf 51132995624981) (lf 1144026463994724428) (lf 51132995624981) (lf 51132995624981)) (node (lf 17114783975) (lf 6051162634893771505672) (lf 17114783975) (lf 17114783975)) (lf 14227767303)))) (node (node (node (node (lf 548875) (lf 102258474139655) (lf 548875) (lf 548875)) (node (lf 8707709976289488486564) (lf 1026943867054456872) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 2023575) (lf 9150593986731289870426) (lf 2023575) (lf 2023575)) (node (lf 893021) (lf 6125057697579801018376) (lf 893021) (lf 893021))) (node (node (lf 112161729912964) (lf 1116976278525526040) (lf 112161729912964) (lf 112161729912964)) (node (lf 105016045559963) (lf 1144008871808679980) (lf 105016045559963) (lf 105016045559963)) (node (lf 105785658228184424664121374) (lf 1130496974353940492) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326223) (lf 675621314945531924) (lf 3326223) (lf 3326223))) (node (node (lf 10268876937) (lf 136351925076026) (lf 10268876937) (lf 10268876937)) (node (lf 55531042086981) (lf 105560230330422) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 134700912672800) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375425) (lf 882793494874718240) (lf 3375425) (lf 3375425))) (node (node (lf 29140078370853) (lf 981879282806915112) (lf 29140078370853) (lf 29140078370853)) (node (lf 12249052438445024641036) (lf 8412670166292385923136) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 958547) (lf 134703329247300) (lf 958547) (lf 958547)) (node (lf 3309935) (lf 8191264204709729747014) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4630585349) (lf 102264782405656) (lf 4630585349) (lf 4630585349)) (node (lf 1450033) (lf 900814488306352172) (lf 1450033) (lf 1450033)) (node (lf 16711950549) (lf 9150621013826612281444) (lf 16711950549) (lf 16711950549)) (node (lf 2089087) (lf 792708308187611144) (lf 2089087) (lf 2089087))) (node (node (lf 5570207763) (lf 11543150636) (lf 5570207763) (lf 5570207763)) (node (lf 69823350956087) (lf 1035933474257109044) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321377) (lf 1103486372243030036) (lf 15101321377) (lf 15101321377)) (node (lf 3244321) (lf 7231916391796985692180) (lf 3244321) (lf 3244321))) (node (node (lf 14631002258) (lf 125357748158536) (lf 14631002258) (lf 14631002258)) (node (lf 7822338331541218279556) (lf 1008926169741606966) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500509225) (lf 134701181108260) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195211) (lf 882795693897973796) (lf 3195211) (lf 3195211))) (node (node (lf 1368103) (lf 139646432870440) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 918844282260521032) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 138001460822078) (lf 2056439) (lf 2056439)) (lf 3375485))) (node (node (node (lf 13221798021) (lf 954846689523728408) (lf 13221798021) (lf 13221798021)) (node (lf 3959873587) (lf 837764095804915756) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961290) (lf 1130491476527284232) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249018049) (lf 6493920523659648335884) (lf 17249018049) (lf 17249018049))) (node (node (lf 46732801155093) (lf 12885426228) (lf 46732801155093) (lf 46732801155093)) (node (lf 175926222913568) (lf 1008922871206674484) (lf 175926222913568) (lf 175926222913568)) (node (lf 1876069) (lf 1130512368188047382) (lf 1876069) (lf 1876069)) (node (lf 3260715) (lf 7305676347593705472022) (lf 3260715) (lf 3260715))) (node (node (lf 53330676293663) (lf 126458065109076) (lf 53330676293663) (lf 53330676293663)) (node (lf 40136939708425) (lf 8043645209526441345082) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742821) (lf 1103492970520854566) (lf 7315742821) (lf 7315742821)) (node (lf 3539291) (lf 1071957877524906022) (lf 3539291) (lf 3539291))) (node (node (lf 57727649128457) (lf 102261695397928) (lf 57727649128457) (lf 57727649128457)) (node (lf 12470404363979179180050) (lf 9372062992111659581512) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2007269) (lf 138001997692998) (lf 2007269) (lf 2007269)) (lf 11543085063))) (node (node (node (lf 13422895236) (lf 1143997876691976216) (lf 13422895236) (lf 13422895236)) (node (lf 136902151184537) (lf 954857686116761644) (lf 136902151184537) (lf 136902151184537)) (node (lf 6510321749) (lf 1130514566271811592) (lf 6510321749) (lf 6510321749)) (node (lf 3383707) (lf 6272631652368769122316) (lf 3383707) (lf 3383707))) (node (node (lf 10268893331) (lf 14630469686) (lf 10268893331) (lf 10268893331)) (node (lf 5033746499) (lf 126450951569460) (lf 5033746499) (lf 5033746499)) (node (lf 57731273482279) (lf 1130512368456482842) (lf 57731273482279) (lf 57731273482279)) (node (lf 3506485) (lf 855785094605422618) (lf 3506485) (lf 3506485))) (node (node (lf 2885984291) (lf 15301689444) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 981886980462428218) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438291535) (lf 1130534359763107882) (lf 69826438291535) (lf 69826438291535)) (node (lf 3359079) (lf 7453376415266868084784) (lf 3359079) (lf 3359079))) (node (node (lf 24741897609229) (lf 954875276826345512) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308438262509879316) (lf 9371927890719907987540) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1693419988264583272) (lf 6051198663690790535176) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 15033171979)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102261695397895) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709976289488437388) (lf 1035953265466703912) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1108007568218308758) (lf 9371972930014716657754) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2056381) (lf 7453223270889304653832) (lf 2056381) (lf 2056381))) (node (node (lf 647185) (lf 12482723880) (lf 647185) (lf 647185)) (node (lf 9224227824150620029098) (lf 139646432886836) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140202833862875) (lf 1130507969470382092) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211543) (lf 7453205263087864905748) (lf 3211543) (lf 3211543))) (node (node (lf 12416458905) (lf 116561118134336) (lf 12416458905) (lf 12416458905)) (node (lf 125907571876035) (lf 954873077803057206) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108012517094375590) (lf 1130496975964553252) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3522881) (lf 747687705076613156) (lf 3522881) (lf 3522881))) (node (node (lf 29140078338053) (lf 1116987273641295912) (lf 29140078338053) (lf 29140078338053)) (node (lf 13758980293) (lf 9371900858127027437632) (lf 13758980293) (lf 13758980293)) (node (lf 974899) (lf 134705074077790) (lf 974899) (lf 974899)) (lf 3391859))) (node (node (node (lf 2483200005) (lf 116558433779736) (lf 2483200005) (lf 2483200005)) (node (lf 1369121227708629008) (lf 1035922479140732972) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 16711950489) (lf 9372063007504822370404) (lf 16711950489) (lf 16711950489)) (node (lf 14093884496544902529086) (lf 7305766411889671651336) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10134659219) (lf 109962706092076) (lf 10134659219) (lf 10134659219)) (node (lf 11732417495893935570974) (lf 981894675969933364) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1843361) (lf 134700107366420) (lf 1843361) (lf 1843361)) (node (lf 3162407) (lf 909808495569223700) (lf 3162407) (lf 3162407))) (node (node (lf 2214846491) (lf 139651399532616) (lf 2214846491) (lf 2214846491)) (node (lf 8412670172896167501956) (lf 1026943867054456886) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 59930565173291) (lf 1130496976098770982) (lf 59930565173291) (lf 59930565173291)) (node (lf 3490125) (lf 1071946878650482724) (lf 3490125) (lf 3490125))) (node (node (lf 10847144912192706764806) (lf 116553870131240) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 7449862223) (lf 8412670170690432434248) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 1103492972534120516) (lf 2056419) (lf 2056419)) (lf 3473789))) (node (node (node (lf 581639) (lf 1035911484024356888) (lf 581639) (lf 581639)) (node (lf 1387172460461703204) (lf 7822320301741961707564) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 121510733439179) (lf 1130494775062216712) (lf 121510733439179) (lf 121510733439179)) (node (lf 3187075) (lf 7305577262904345001996) (lf 3187075) (lf 3187075))) (node (node (lf 117108257235091) (lf 14630469684) (lf 117108257235091) (lf 117108257235091)) (node (lf 141300197744825) (lf 1117009263874179124) (lf 141300197744825) (lf 141300197744825)) (node (lf 57731139018789) (lf 134700241584150) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440941) (lf 7453277321781414592534) (lf 3440941) (lf 3440941))) (node (node (lf 10625612834976808763408) (lf 123159932829786) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13490512069) (lf 864793390150582330) (lf 13490512069) (lf 13490512069)) (node (lf 7315693613) (lf 137999850209318) (lf 7315693613) (lf 7315693613)) (node (lf 3375457) (lf 8781541983078813581350) (lf 3375457) (lf 3375457))) (node (node (lf 1400875) (lf 981890277923356712) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 8412697194487219961932) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 134703731245130) (lf 8121147495) (lf 8121147495)) (lf 442375))) (node (node (node (lf 221195) (lf 9371783742546483036184) (lf 221195) (lf 221195)) (node (lf 16644513944) (lf 8412697176895033917484) (lf 16644513944) (lf 16644513944)) (node (lf 14832853205) (lf 137997836943368) (lf 14832853205) (lf 14832853205)) (node (lf 3260681) (lf 828753600296828940) (lf 3260681) (lf 3260681))) (node (node (lf 13745439023113) (lf 868406) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235326147) (lf 918836583665713206) (lf 15235326147) (lf 15235326147)) (node (lf 57731273252903) (lf 1130534358689366042) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424567) (lf 6494001599448057430048) (lf 3424567) (lf 3424567))) (node (node (lf 3422904355) (lf 136354877866086) (lf 3422904355) (lf 3422904355)) (node (lf 120410282221763) (lf 9371972912422530613306) (lf 120410282221763) (lf 120410282221763)) (node (lf 17114718439) (lf 1103489672657010736) (lf 17114718439) (lf 17114718439)) (node (lf 3359083) (lf 909831590682116158) (lf 3359083) (lf 3359083))) (node (node (lf 11068532859376786292772) (lf 112157300195368) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 117112149942421) (lf 9371954912317672259668) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130745) (lf 7231790284410349322248) (lf 16712130745) (lf 16712130745)) (lf 868363)))) (node (node (node (node (lf 1335443) (lf 1026937269984591883) (lf 1335443) (lf 1335443)) (node (lf 1958065) (lf 126450951569448) (lf 1958065) (lf 1958065)) (node (lf 1745049) (lf 9372063002007264231514) (lf 1745049) (lf 1745049)) (node (lf 2105533) (lf 7010510420318724866056) (lf 2105533) (lf 2105533))) (node (node (lf 3288473613) (lf 14227767336) (lf 3288473613) (lf 3288473613)) (node (lf 9224227823600260169882) (lf 102261695397940) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843297) (lf 1130514566540247052) (lf 1843297) (lf 1843297)) (node (lf 3326231) (lf 6493992585651732906004) (lf 3326231) (lf 3326231))) (node (node (lf 50031738740763) (lf 126456722931776) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840344261) (lf 1026932871938015286) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273498697) (lf 101166076616740) (lf 57731273498697) (lf 57731273498697)) (node (lf 3162439) (lf 7453277329477995986980) (lf 3162439) (lf 3162439))) (node (node (lf 125905692565667) (lf 109955995041832) (lf 125905692565667) (lf 125905692565667)) (node (lf 121509793849485) (lf 9150611986836148224064) (lf 121509793849485) (lf 121509793849485)) (node (lf 811091) (lf 1103489673596534846) (lf 811091) (lf 811091)) (lf 3408249))) (node (node (node (lf 10000343173) (lf 126454038577176) (lf 10000343173) (lf 10000343173)) (node (lf 1450157) (lf 837764092583657516) (lf 1450157) (lf 1450157)) (node (lf 52233044189211) (lf 16443179131) (lf 52233044189211) (lf 52233044189211)) (node (lf 9445881521099734106302) (lf 909801898499457032) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10403111059) (lf 123156845821996) (lf 10403111059) (lf 10403111059)) (node (lf 140200686117051) (lf 1144024264971190324) (lf 140200686117051) (lf 140200686117051)) (node (lf 7181475939) (lf 1130491477466808342) (lf 7181475939) (lf 7181475939)) (node (lf 3309863) (lf 6272631657866327261206) (lf 3309863) (lf 3309863))) (node (node (lf 2080595991) (lf 125358016593996) (lf 2080595991) (lf 2080595991)) (node (lf 12027736542807803314182) (lf 126450951569462) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61030076604459) (lf 134702523793446) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473749) (lf 7305703377987562766374) (lf 3473749) (lf 3473749))) (node (node (lf 22542605918217) (lf 7113981992) (lf 22542605918217) (lf 22542605918217)) (node (lf 1843401) (lf 9150566955237920948296) (lf 1843401) (lf 1843401)) (node (lf 1728691) (lf 134703328591940) (lf 1728691) (lf 1728691)) (lf 3383707))) (node (node (node (lf 40134926082057) (lf 9150359763266782461976) (lf 40134926082057) (lf 40134926082057)) (node (lf 34638307680295) (lf 9371846803936382615596) (lf 34638307680295) (lf 34638307680295)) (node (lf 9224371956933029675210) (lf 134702523547656) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260675) (lf 8781316788803793485836) (lf 3260675) (lf 3260675))) (node (node (lf 954846693886673028) (lf 868404) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 141300197695665) (lf 1026943867054456884) (lf 141300197695665) (lf 141300197695665)) (node (lf 107598678076771388835266596) (lf 1130493676758532122) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178801) (lf 8191246163922941165590) (lf 3178801) (lf 3178801))) (node (node (lf 123708011454617) (lf 136354072559706) (lf 123708011454617) (lf 123708011454617)) (node (lf 1646789) (lf 8486403096093294919738) (lf 1646789) (lf 1646789)) (node (lf 1941709) (lf 134702523826218) (lf 1941709) (lf 1941709)) (node (lf 3514795) (lf 7453376411968333201450) (lf 3514795) (lf 3514795))) (node (node (lf 10994736881380117200906) (lf 1144019866924613672) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14698569923) (lf 9371972922318135263308) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 138003608305758) (lf 7986798647) (lf 7986798647)) (lf 12885426183))) (node (node (node (lf 24740152582149) (lf 7822320290746845429784) (lf 24740152582149) (lf 24740152582149)) (node (lf 34638576115755) (lf 8412724198492798189612) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832804045) (lf 1103464381473275916) (lf 14832804045) (lf 14832804045)) (node (lf 3195149) (lf 855785093665898508) (lf 3195149) (lf 3195149))) (node (node (lf 10268893333) (lf 109963645616186) (lf 10268893333) (lf 10268893333)) (node (lf 15235375299) (lf 1026922976333217846) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 1130500274231050272) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391803) (lf 828759099197227040) (lf 3391803) (lf 3391803))) (node (node (lf 15235063971) (lf 139654620758136) (lf 15235063971) (lf 15235063971)) (node (lf 119860459299010) (lf 9372062984415078187066) (lf 119860459299010) (lf 119860459299010)) (node (lf 16040960177) (lf 1130514568956166192) (lf 16040960177) (lf 16040960177)) (node (lf 3506539) (lf 107764488405060) (lf 3506539) (lf 3506539))) (node (node (lf 103915728511147) (lf 1035944469373550632) (lf 103915728511147) (lf 103915728511147)) (node (lf 1827027) (lf 9371972926716181774420) (lf 1827027) (lf 1827027)) (node (lf 1007723) (lf 6493929528659879837704) (lf 1007723) (lf 1007723)) (lf 3489988619))))) (node (node (node (node (node (lf 548869) (lf 1026915279751708683) (lf 548869) (lf 548869)) (node (lf 103915460010125) (lf 119853881704488) (lf 103915460010125) (lf 103915460010125)) (node (lf 1826967) (lf 9372062998708729348180) (lf 1826967) (lf 1826967)) (node (lf 2056379) (lf 6493974564656153624584) (lf 2056379) (lf 2056379))) (node (node (lf 112711552835717) (lf 9371864807339775852568) (lf 112711552835717) (lf 112711552835717)) (node (lf 11585104751532957843482) (lf 9371972904725949218860) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825498701855) (lf 1130493675819008012) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244303) (lf 6493929535256949604372) (lf 3244303) (lf 3244303))) (node (node (lf 10268893321) (lf 125356808634426) (lf 10268893321) (lf 10268893321)) (node (lf 46734412161093) (lf 900825483422728246) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805726941383) (lf 1130514567882424352) (lf 135805726941383) (lf 135805726941383)) (node (lf 3277119) (lf 909828290536620064) (lf 3277119) (lf 3277119))) (node (node (lf 1351717) (lf 900814488306286632) (lf 1351717) (lf 1351717)) (node (lf 51132458639373) (lf 8412634137495366893632) (lf 51132458639373) (lf 51132458639373)) (node (lf 2105521) (lf 1130534360165761072) (lf 2105521) (lf 2105521)) (node (lf 3244399) (lf 882809987549134910) (lf 3244399) (lf 3244399)))) (node (node (node (lf 872488965) (lf 94568200896536) (lf 872488965) (lf 872488965)) (node (lf 1958055) (lf 1144050653250650152) (lf 1958055) (lf 1958055)) (node (lf 1646745) (lf 1117015860944126048) (lf 1646745) (lf 1646745)) (node (lf 1941693) (lf 7010555456314998652936) (lf 1941693) (lf 1941693))) (node (node (lf 1543675923) (lf 868392) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 981890277923356724) (lf 1564735) (lf 1564735)) (node (lf 193520556818464) (lf 1103478675661520916) (lf 193520556818464) (lf 193520556818464)) (node (lf 3293467) (lf 828753600833699860) (lf 3293467) (lf 3293467))) (node (node (lf 85232590957989897410068490) (lf 116561655005256) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907840311429) (lf 116555346772022) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500738633) (lf 1130514568150859812) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342663) (lf 101166076461092) (lf 3342663) (lf 3342663))) (node (node (lf 125355399856260) (lf 125351036878888) (lf 125355399856260) (lf 125355399856260)) (node (lf 15906480269) (lf 7822338331533634011208) (lf 15906480269) (lf 15906480269)) (node (lf 2007267) (lf 1103503967247908926) (lf 2007267) (lf 2007267)) (lf 3539321))) (node (node (node (lf 13221601413) (lf 83566373699608) (lf 13221601413) (lf 13221601413)) (node (lf 3959857203) (lf 94565113970732) (lf 3959857203) (lf 3959857203)) (node (lf 52232909905947) (lf 1130485978969063432) (lf 52232909905947) (lf 52232909905947)) (node (lf 17249067233) (lf 6051198665889813790732) (lf 17249067233) (lf 17249067233))) (node (node (lf 7748434236364146507923) (lf 139649520484396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356162593) (lf 112157300195380) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007363) (lf 134702523662358) (lf 15504007363) (lf 15504007363)) (node (lf 3162411) (lf 828753600967917590) (lf 3162411) (lf 3162411))) (node (node (lf 6375858207) (lf 119860995244116) (lf 6375858207) (lf 6375858207)) (node (lf 126457260597442) (lf 1144050653250650166) (lf 126457260597442) (lf 126457260597442)) (node (lf 109412288167125515646877738) (lf 1103489671985922086) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3440987) (lf 909828290939273254) (lf 3440987) (lf 3440987))) (node (node (lf 26940786647049) (lf 918836583665713192) (lf 26940786647049) (lf 26940786647049)) (node (lf 5704933395) (lf 9150620998433449492552) (lf 5704933395) (lf 5704933395)) (node (lf 958549) (lf 1103503967784779846) (lf 958549) (lf 958549)) (lf 10200743943))) (node (node (node (lf 79791760605869320014209030) (lf 864774695634255896) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11437512784544503578662) (lf 9371864818334892130348) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321755) (lf 1130511267736879112) (lf 6510321755) (lf 6510321755)) (node (lf 3449251) (lf 7453160222693544607756) (lf 3449251) (lf 3449251))) (node (node (lf 10256524826167014998022) (lf 13422362678) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4765294659) (lf 125351439925300) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 138001058578458) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391797) (lf 1071939182069088278) (lf 3391797) (lf 3391797))) (node (node (lf 123158188531864) (lf 136354475212896) (lf 123158188531864) (lf 123158188531864)) (node (lf 58829979623499) (lf 8412670162993851039802) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 1130514568553513002) (lf 1957999) (lf 1957999)) (node (lf 3457381) (lf 101166881767472) (lf 3457381) (lf 3457381))) (node (node (lf 26941055131685) (lf 109958276907048) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734814781461) (lf 8412697198885266473044) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089207) (lf 6272523563778688778248) (lf 2089207) (lf 2089207)) (lf 14227767307)))) (node (node (node (node (lf 286739) (lf 125351036895243) (lf 286739) (lf 286739)) (node (lf 8707655931444491223180) (lf 1035951066443415592) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14967005383) (lf 9371954915616207143002) (lf 14967005383) (lf 14967005383)) (node (lf 1711434936395595868) (lf 6272631650169745866760) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 13691617421) (lf 11543085096) (lf 13691617421) (lf 13691617421)) (node (lf 103916399648923) (lf 102258474139700) (lf 103916399648923) (lf 103916399648923)) (node (lf 12913288357932668928030) (lf 1103478675124649996) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3195157) (lf 6493974571253223391252) (lf 3195157) (lf 3195157))) (node (node (lf 12416393365) (lf 139650460008506) (lf 12416393365) (lf 12416393365)) (node (lf 97926090784102505085681668) (lf 1116998268757737526) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108016365720846534) (lf 1130534359092019232) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3408193) (lf 909815092638990368) (lf 3408193) (lf 3408193))) (node (node (lf 55528357437477) (lf 1008900880973791272) (lf 55528357437477) (lf 55528357437477)) (node (lf 12249124504285601153036) (lf 8486457142587358347328) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1007735) (lf 134703463465030) (lf 1007735) (lf 1007735)) (node (lf 3342703) (lf 8781560015069509140550) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1409392645) (lf 105563317338136) (lf 1409392645) (lf 1409392645)) (node (lf 35737416605737) (lf 918828887084269612) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101239449) (lf 9371981942711529554020) (lf 15101239449) (lf 15101239449)) (node (lf 69826975227967) (lf 855785093397463048) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1812127763) (lf 11543167020) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956063) (lf 1116998268757737524) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843421) (lf 1103489670777962516) (lf 1843421) (lf 1843421)) (node (lf 3277089) (lf 792714905257377812) (lf 3277089) (lf 3277089))) (node (node (lf 14631256219) (lf 126457259802696) (lf 14631256219) (lf 14631256219)) (node (lf 8412634141899923931268) (lf 1035947767908483126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282196222757233557544) (lf 90168208719908) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3244363) (lf 7453376408669798318116) (lf 3244363) (lf 3244363))) (node (node (lf 56628540153895) (lf 102258474139688) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731147) (lf 9150503904843137646664) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 1130534361105285182) (lf 2023651) (lf 2023651)) (lf 3391869))) (node (node (node (lf 73735) (lf 981868287690604568) (lf 73735) (lf 73735)) (node (lf 12550824099) (lf 9371783753541599313964) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825608357357961242) (lf 1103472077786349576) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105569) (lf 828743704692031500) (lf 2105569) (lf 2105569))) (node (node (lf 46732801122309) (lf 13422362676) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115691421881) (lf 1026937269984591924) (lf 106115691421881) (lf 106115691421881)) (node (lf 59930162520101) (lf 1130514567211335702) (lf 59930162520101) (lf 59930162520101)) (node (lf 3309867) (lf 7453250300183650320406) (lf 3309867) (lf 3309867))) (node (node (lf 35736342700049) (lf 14227947604) (lf 35736342700049) (lf 35736342700049)) (node (lf 57729259986953) (lf 8265006138411358617658) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742797) (lf 1130514568285077542) (lf 7315742797) (lf 7315742797)) (node (lf 3277151) (lf 855775195645329446) (lf 3277151) (lf 3277151))) (node (node (lf 10920940892388331929636) (lf 1116994970222805032) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1745107) (lf 8412670172889455689804) (lf 1745107) (lf 1745107)) (node (lf 2007253) (lf 1103512763877933126) (lf 2007253) (lf 2007253)) (lf 11543085067))) (node (node (node (lf 109961364447364) (lf 7084387477402337886232) (lf 109961364447364) (lf 109961364447364)) (node (lf 12886417560) (lf 9150539918246993887276) (lf 12886417560) (lf 12886417560)) (node (lf 6510321741) (lf 1103503963624030216) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 6493992581253686394892) (lf 3178761) (lf 3178761))) (node (node (lf 10201784466) (lf 15033172022) (lf 10201784466) (lf 10201784466)) (node (lf 13356277955) (lf 136347495776308) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 1130514567479771162) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522869) (lf 6125057710773940551712) (lf 3522869) (lf 3522869))) (node (node (lf 3422855203) (lf 136354743648356) (lf 3422855203) (lf 3422855203)) (node (lf 99740291179273090748661770) (lf 9371927876426256826426) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1648378493627318350) (lf 134702523875376) (lf 1648378493627318350) (lf 1648378493627318350)) (node (lf 3408231) (lf 891809490222497840) (lf 3408231) (lf 3408231))) (node (node (lf 26941055082509) (lf 981896874993221672) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308434414017740820) (lf 8412724220483030745172) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1693419988264583272) (lf 6124985639985762959368) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 15301640199)))) (node (node (node (node (lf 1204357) (lf 109958276907019) (lf 1204357) (lf 1204357)) (node (lf 1450155) (lf 125351439925288) (lf 1450155) (lf 1450155)) (node (lf 1843413) (lf 1035947768177016922) (lf 1843413) (lf 1843413)) (node (lf 2105589) (lf 738665112659066888) (lf 2105589) (lf 2105589))) (node (node (lf 9961593097067841011718) (lf 12885426216) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 9224227824150620029082) (lf 864793387331960884) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114603743) (lf 1103489670241091596) (lf 17114603743) (lf 17114603743)) (node (lf 3227927) (lf 720657311219318804) (lf 3227927) (lf 3227927))) (node (node (lf 12416393353) (lf 119859653066816) (lf 12416393353) (lf 12416393353)) (node (lf 125907840311491) (lf 1035937872303685686) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365720617126) (lf 1103478676735262756) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3547567) (lf 828755800930730020) (lf 3547567) (lf 3547567))) (node (node (lf 55528894341157) (lf 1144008871808172072) (lf 55528894341157) (lf 55528894341157)) (node (lf 14832738507) (lf 9371927879724791709760) (lf 14832738507) (lf 14832738507)) (node (lf 1007715) (lf 138003608961118) (lf 1007715) (lf 1007715)) (lf 3424627))) (node (node (node (lf 4630683653) (lf 119856968712216) (lf 4630683653) (lf 4630683653)) (node (lf 1369129474381414416) (lf 94565113954348) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1117015867118911640) (lf 1144050653250650218) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 14093884496544902398014) (lf 855758702970912776) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10403094675) (lf 112161729380396) (lf 10403094675) (lf 10403094675)) (node (lf 11732696719620923932702) (lf 1026930672914726964) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 17248821409) (lf 137998642249748) (lf 17248821409) (lf 17248821409)) (node (lf 3211559) (lf 6493974572352735019030) (lf 3211559) (lf 3211559))) (node (node (lf 2214846487) (lf 116561923440716) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 1117015860944044086) (lf 1630279) (lf 1630279)) (node (lf 59930564976683) (lf 1103478676869480486) (lf 59930564976683) (lf 59930564976683)) (node (lf 3277139) (lf 828755801064947750) (lf 3277139) (lf 3277139))) (node (node (lf 10847144912192639614982) (lf 123151745204264) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15101173961) (lf 954873079279550536) (lf 15101173961) (lf 15101173961)) (node (lf 2056403) (lf 1130514570298343492) (lf 2056403) (lf 2056403)) (lf 3506557))) (node (node (node (lf 1122313) (lf 774702702281457688) (lf 1122313) (lf 1122313)) (node (lf 1387172460461703188) (lf 8412616112101741101100) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 121510733373595) (lf 1130496974085505032) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195139) (lf 7453151215494289850380) (lf 3195139) (lf 3195139))) (node (node (lf 117108257235077) (lf 15033172020) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115557171377) (lf 1144030862041055284) (lf 106115557171377) (lf 106115557171377)) (node (lf 59930162274341) (lf 1103512760656707606) (lf 59930162274341) (lf 59930162274341)) (node (lf 3457325) (lf 855785094336987158) (lf 3457325) (lf 3457325))) (node (node (lf 10625756950164884619280) (lf 125358956118106) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13490512069) (lf 9150449853951027707962) (lf 13490512069) (lf 13490512069)) (node (lf 7315497005) (lf 1130534359494672422) (lf 7315497005) (lf 7315497005)) (node (lf 3408225) (lf 8191264187117543702566) (lf 3408225) (lf 3408225))) (node (node (lf 58827831877675) (lf 1026926274868150312) (lf 58827831877675) (lf 58827831877675)) (node (lf 1794259) (lf 8412724216084984234060) (lf 1794259) (lf 1794259)) (node (lf 8121147447) (lf 138002266128458) (lf 8121147447) (lf 8121147447)) (lf 442379))) (node (node (node (lf 352267) (lf 7822284261949826400280) (lf 352267) (lf 352267)) (node (lf 136352328261784) (lf 8486484153190006341676) (lf 136352328261784) (lf 136352328261784)) (node (lf 14832853197) (lf 1130534357481406472) (lf 14832853197) (lf 14832853197)) (node (lf 3293449) (lf 7453250294686092181516) (lf 3293449) (lf 3293449))) (node (node (lf 18143619768329) (lf 16643981366) (lf 18143619768329) (lf 18143619768329)) (node (lf 13624729795) (lf 954865381221548086) (lf 13624729795) (lf 13624729795)) (node (lf 61029808365607) (lf 1130494776672829472) (lf 61029808365607) (lf 61029808365607)) (node (lf 3506487) (lf 828753601639006240) (lf 3506487) (lf 3506487))) (node (node (lf 11208532131) (lf 139653412798566) (lf 11208532131) (lf 11208532131)) (node (lf 119860459299010) (lf 1035930175990972474) (lf 119860459299010) (lf 119860459299010)) (node (lf 1958119) (lf 1103490772168654896) (lf 1958119) (lf 1958119)) (node (lf 3391851) (lf 999903583229689918) (lf 3391851) (lf 3391851))) (node (node (lf 11068532857727317475340) (lf 1117004865827602472) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14832804037) (lf 8486529211176512684116) (lf 14832804037) (lf 14832804037)) (node (lf 1153058410315284664) (lf 7453151213295266594824) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 16643981323)))) (node (node (node (node (lf 1597587) (lf 116555346771979) (lf 1597587) (lf 1597587)) (node (lf 1400999) (lf 1117019159478976552) (lf 1400999) (lf 1400999)) (node (lf 1843401) (lf 8486529217773582450784) (lf 1843401) (lf 1843401)) (node (lf 2007277) (lf 7305658325498614562824) (lf 2007277) (lf 2007277))) (node (node (lf 2214731785) (lf 14630469672) (lf 2214731785) (lf 2214731785)) (node (lf 12953559227) (lf 1144016568389681204) (lf 12953559227) (lf 12953559227)) (node (lf 53332690051105) (lf 1103503963892465676) (lf 53332690051105) (lf 53332690051105)) (node (lf 3490073) (lf 828752501322055700) (lf 3490073) (lf 3490073))) (node (node (lf 50031738707987) (lf 12885770304) (lf 50031738707987) (lf 50031738707987)) (node (lf 125908377215173) (lf 112157300195382) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273498665) (lf 1103486373316771876) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211591) (lf 792723701350400036) (lf 3211591) (lf 3211591))) (node (node (lf 125905692565637) (lf 112155286732840) (lf 125905692565637) (lf 125905692565637)) (node (lf 14832738501) (lf 9371972915721065496640) (lf 14832738501) (lf 14832738501)) (node (lf 811059) (lf 1130511271360757822) (lf 811059) (lf 811059)) (lf 3424633))) (node (node (node (lf 11074084997) (lf 10201415704) (lf 11074084997) (lf 11074084997)) (node (lf 1581233) (lf 900814488306368556) (lf 1581233) (lf 1581233)) (node (lf 51133398278219) (lf 138002266234954) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445881521099733975230) (lf 999873891047030792) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12013723795) (lf 125355869110316) (lf 12013723795) (lf 12013723795)) (node (lf 17114341567) (lf 954875276826345524) (lf 17114341567) (lf 17114341567)) (node (lf 7181492323) (lf 1130494776001740822) (lf 7181492323) (lf 7181492323)) (node (lf 3326247) (lf 6493992586751244533782) (lf 3326247) (lf 3326247))) (node (node (lf 4228112411) (lf 126457528238156) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106405347334) (lf 1117019159478976566) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 58830516477995) (lf 101166210834470) (lf 58830516477995) (lf 58830516477995)) (node (lf 3490133) (lf 792724800862027814) (lf 3490133) (lf 3490133))) (node (node (lf 57727112241189) (lf 136347495350312) (lf 57727112241189) (lf 57727112241189)) (node (lf 15034056904) (lf 1008916274808094792) (lf 15034056904) (lf 15034056904)) (node (lf 9224480056518695862450) (lf 138001863475268) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3408255))) (node (node (node (lf 79790579942186610048679940) (lf 918817891967991832) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 34638307680279) (lf 7822338316140471222316) (lf 34638307680279) (lf 34638307680279)) (node (lf 9224371956933029675162) (lf 138001058430984) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293443) (lf 6051207673089068548108) (lf 3293443) (lf 3293443))) (node (node (lf 116558232961156) (lf 16643981364) (lf 116558232961156) (lf 116558232961156)) (node (lf 9445602264933595545776) (lf 1035951066443415604) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 107598678076773038304034852) (lf 1130494776270176282) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3211569) (lf 8781541974282720559126) (lf 3211569) (lf 3211569))) (node (node (lf 12886220952) (lf 139652607492186) (lf 12886220952) (lf 12886220952)) (node (lf 13490495625) (lf 9371846811632964010042) (lf 13490495625) (lf 13490495625)) (node (lf 1941677) (lf 1130507971483648042) (lf 1941677) (lf 1941677)) (node (lf 3539297) (lf 8781541985277836836906) (lf 3539297) (lf 3539297))) (node (node (lf 12550774955) (lf 918844280247222312) (lf 12550774955) (lf 12550774955)) (node (lf 14698569875) (lf 1035940071595622476) (lf 14698569875) (lf 14698569875)) (node (lf 17114800375) (lf 1130534363252768862) (lf 17114800375) (lf 17114800375)) (lf 12885426187))) (node (node (node (lf 9887652990688889487364) (lf 8412616101106624823320) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34638576115739) (lf 9150593961442522431532) (lf 34638576115739) (lf 34638576115739)) (node (lf 1826911) (lf 1130488178260787212) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 891813890684928012) (lf 3244301) (lf 3244301))) (node (node (lf 88520954929289) (lf 112162668904506) (lf 88520954929289) (lf 88520954929289)) (node (lf 8338874188302428700867) (lf 1035930175722176566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 134702523744288) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440955) (lf 792721502327144480) (lf 3440955) (lf 3440955))) (node (node (lf 12013854883) (lf 94561490010152) (lf 12013854883) (lf 12013854883)) (node (lf 14631395522) (lf 8412616123096857378880) (lf 14631395522) (lf 14631395522)) (node (lf 2105583) (lf 1103503966308384816) (lf 2105583) (lf 2105583)) (node (lf 3539307) (lf 108864000032838) (lf 3539307) (lf 3539307))) (node (node (lf 103915460059301) (lf 116555346772008) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728711) (lf 1035944469642133588) (lf 1728711) (lf 1728711)) (node (lf 1007707) (lf 828744803935240200) (lf 1007707) (lf 1007707)) (lf 3624206347))))) (node (node (node (node (node (lf 155659) (lf 94565113888779) (lf 155659) (lf 155659)) (node (lf 130303739076749) (lf 1117012562409111592) (lf 130303739076749) (lf 130303739076749)) (node (lf 2023623) (lf 8412724223781565628506) (lf 2023623) (lf 2023623)) (node (lf 1007725) (lf 828750301493461000) (lf 1007725) (lf 1007725))) (node (node (lf 11543879812) (lf 9371900836136794882072) (lf 11543879812) (lf 11543879812)) (node (lf 11585104749883086422042) (lf 1035922479409578028) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825364451407) (lf 1130494775330652172) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260687) (lf 828744804740546580) (lf 3260687) (lf 3260687))) (node (node (lf 12416393367) (lf 126456320278586) (lf 12416393367) (lf 12416393367)) (node (lf 55530505183301) (lf 981890277923356726) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941351) (lf 1103503965234642976) (lf 135805726941351) (lf 135805726941351)) (node (lf 3309887) (lf 999900283084193824) (lf 3309887) (lf 3309887))) (node (node (lf 29139809902627) (lf 918828887084204072) (lf 29139809902627) (lf 29139809902627)) (node (lf 59928551661581) (lf 8043735284817523802176) (lf 59928551661581) (lf 59928551661581)) (node (lf 140753462198448) (lf 134702926594110) (lf 140753462198448) (lf 140753462198448)) (node (lf 3260783) (lf 891817186803892286) (lf 3260783) (lf 3260783)))) (node (node (node (lf 1409359877) (lf 10200973336) (lf 1409359877) (lf 1409359877)) (node (lf 1958079) (lf 94561624293420) (lf 1958079) (lf 1958079)) (node (lf 2039961) (lf 1144037459111002208) (lf 2039961) (lf 2039961)) (node (lf 1810621) (lf 7305703361494888349704) (lf 1810621) (lf 1810621))) (node (node (lf 1812111379) (lf 16643981352) (lf 1812111379) (lf 1812111379)) (node (lf 35738356244535) (lf 1008911876090232884) (lf 35738356244535) (lf 35738356244535)) (node (lf 193520556802080) (lf 134702523645972) (lf 193520556802080) (lf 193520556802080)) (node (lf 3178785) (lf 747678908983590932) (lf 3178785) (lf 3178785))) (node (node (lf 120409073868947) (lf 119860189937736) (lf 120409073868947) (lf 120409073868947)) (node (lf 125908377182341) (lf 1117009263874179126) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500738601) (lf 1103503965503078436) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457353) (lf 1071957877390688292) (lf 3457353) (lf 3457353))) (node (node (lf 1026915284114751620) (lf 126450682724392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854107422429315212) (lf 8412634141893413404744) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007251) (lf 1130525565012131902) (lf 2007251) (lf 2007251)) (lf 3187075))) (node (node (node (lf 11074183301) (lf 900803493189976088) (lf 11074183301) (lf 11074183301)) (node (lf 3557187619) (lf 7084387488397454164012) (lf 3557187619) (lf 3557187619)) (node (lf 52232909840411) (lf 1130488177992351752) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249067201) (lf 6124985642184786214924) (lf 17249067201) (lf 17249067201))) (node (node (lf 1220629) (lf 442420) (lf 1220629) (lf 1220629)) (node (lf 175926223028272) (lf 1144026463994478644) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007331) (lf 1130507970141470742) (lf 15504007331) (lf 15504007331)) (node (lf 3195179) (lf 8781397859094644441110) (lf 3195179) (lf 3195179))) (node (node (lf 1318945) (lf 123159530176596) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 7379562422871689527354) (lf 1646665) (lf 1646665)) (node (lf 109412288176132714901618730) (lf 1103490771497566246) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3473755) (lf 999900283486847014) (lf 3473755) (lf 3473755))) (node (node (lf 57727649128485) (lf 981886979388424232) (lf 57727649128485) (lf 57727649128485)) (node (lf 6107586627) (lf 1117002666804592712) (lf 6107586627) (lf 6107586627)) (node (lf 958517) (lf 1130525565549002822) (lf 958517) (lf 958517)) (lf 10200743947))) (node (node (node (lf 10201669764) (lf 83569997692952) (lf 10201669764) (lf 10201669764)) (node (lf 11437512784544503578646) (lf 8412670155297269645356) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241869909) (lf 1103490769484300296) (lf 6241869909) (lf 6241869909)) (node (lf 3514795) (lf 8781325796003048243212) (lf 3514795) (lf 3514795))) (node (node (lf 10256632915856673923078) (lf 13690830902) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 5033730115) (lf 1117018059967332404) (lf 5033730115) (lf 5033730115)) (node (lf 1099008066820014244) (lf 1130507970409906202) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3424565) (lf 828750302701420570) (lf 3424565) (lf 3424565))) (node (node (lf 1335331) (lf 139653010145376) (lf 1335331) (lf 1335331)) (node (lf 58829979639883) (lf 954865382698156090) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324327) (lf 1130525563669954602) (lf 69826438324327) (lf 69826438324327)) (node (lf 3506533) (lf 855780693203468336) (lf 3506533) (lf 3506533))) (node (node (lf 26941055131661) (lf 1117002666804314152) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132995510293) (lf 8486484175180238897236) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023655) (lf 6493884492663606050824) (lf 2023655) (lf 2023655)) (lf 14630469639)))) (node (node (node (node (lf 548883) (lf 139646432886795) (lf 548883) (lf 548883)) (node (lf 8707709976289488486540) (lf 123152416636968) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16577716423) (lf 1026940568922259546) (lf 16577716423) (lf 16577716423)) (node (lf 2105595) (lf 6493992579054663139336) (lf 2105595) (lf 2105595))) (node (node (lf 112161729912964) (lf 426024) (lf 112161729912964) (lf 112161729912964)) (node (lf 105015911276715) (lf 109955995058228) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913288357382577569822) (lf 1130500272888872972) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3227925) (lf 828750302298767380) (lf 3227925) (lf 3227925))) (node (node (lf 101715631349897) (lf 109964048269376) (lf 101715631349897) (lf 101715631349897)) (node (lf 97926681079912863791333380) (lf 1144019866924613686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365720846502) (lf 1130494776941264932) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440961) (lf 6494001601647080685604) (lf 3440961) (lf 3440961))) (node (node (lf 29139809902597) (lf 1026915279751708712) (lf 29139809902597) (lf 29139809902597)) (node (lf 100344827939107644646129676) (lf 954868681233039424) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 974947) (lf 134703731900490) (lf 974947) (lf 974947)) (node (lf 3482023) (lf 8781650087062056714310) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 109961363914776) (lf 2483134469) (lf 2483134469)) (node (lf 26941055115281) (lf 1008900880973856812) (lf 26941055115281) (lf 26941055115281)) (node (lf 14295834777) (lf 1117018059967381604) (lf 14295834777) (lf 14295834777)) (node (lf 69826438225983) (lf 101164197412872) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5570224147) (lf 102266124582956) (lf 5570224147) (lf 5570224147)) (node (lf 69823216705591) (lf 918844280247222324) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101304993) (lf 882786899080019988) (lf 15101304993) (lf 15101304993)) (node (lf 3195173) (lf 855785094202769428) (lf 3195173) (lf 3195173))) (node (node (lf 119859250946194) (lf 13422641224) (lf 119859250946194) (lf 119859250946194)) (node (lf 8412670170696942895236) (lf 119853881704502) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030211084363) (lf 1130534359360454692) (lf 61030211084363) (lf 61030211084363)) (node (lf 3375437) (lf 8781541981979301953572) (lf 3375437) (lf 3375437))) (node (node (lf 10846928731713944436742) (lf 105557411676200) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 6375989319) (lf 9371864833728054919240) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 1103490773510832196) (lf 2023635) (lf 2023635)) (lf 3416479))) (node (node (node (lf 188423) (lf 1008889885857480728) (lf 188423) (lf 188423)) (node (lf 12550824083) (lf 8412580083304722071596) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357895706) (lf 1130493675550572552) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105537) (lf 7010429357724455305228) (lf 2105537) (lf 2105537))) (node (node (lf 10182981044251920580612) (lf 13690830900) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115691389105) (lf 1035944469373550644) (lf 106115691389105) (lf 106115691389105)) (node (lf 55531981545509) (lf 1103503964563554326) (lf 55531981545509) (lf 55531981545509)) (node (lf 3326251) (lf 8781415873493153955862) (lf 3326251) (lf 3326251))) (node (node (lf 53330676293657) (lf 136353669906516) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729259970569) (lf 8412580091001303466042) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742765) (lf 1130525563401519142) (lf 7315742765) (lf 7315742765)) (node (lf 3318163) (lf 882796793409601574) (lf 3318163) (lf 3318163))) (node (node (lf 10920940892388331929608) (lf 1144016568389681192) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14698586323) (lf 954875278302806092) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 1130534361642156102) (lf 2023543) (lf 2023543)) (lf 425991))) (node (node (node (lf 13423018121) (lf 7527109335172172431384) (lf 13423018121) (lf 13423018121)) (node (lf 16644571321) (lf 9371900847131911159852) (lf 16644571321) (lf 16644571321)) (node (lf 6241820749) (lf 1130525561388253192) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 7453223273088327909388) (lf 3211529) (lf 3211529))) (node (node (lf 1253401) (lf 15301640246) (lf 1253401) (lf 1253401)) (node (lf 13624713411) (lf 139646433312820) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 1130525562596212762) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359031) (lf 828752502127362080) (lf 3359031) (lf 3359031))) (node (node (lf 6644080675) (lf 139653278580836) (lf 6644080675) (lf 6644080675)) (node (lf 99740291233317385855918090) (lf 9371954898024021098554) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1648386740300103758) (lf 1103486374122078256) (lf 1648386740300103758) (lf 1648386740300103758)) (node (lf 3457383) (lf 8781541988576371720240) (lf 3457383) (lf 3457383))) (node (node (lf 59926672416805) (lf 1008918473160097832) (lf 59926672416805) (lf 59926672416805)) (node (lf 102762974726246480931749908) (lf 8486511196778003169364) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 206716307161204) (lf 6493920521460625080328) (lf 206716307161204) (lf 206716307161204)) (lf 15301640203)))) (node (node (node (node (lf 1335429) (lf 1026932871938015243) (lf 1335429) (lf 1335429)) (node (lf 1450151) (lf 1117018059967332392) (lf 1450151) (lf 1450151)) (node (lf 1745097) (lf 9371981937213971415130) (lf 1745097) (lf 1745097)) (node (lf 2105581) (lf 6494001586253917896712) (lf 2105581) (lf 2105581))) (node (node (lf 1140957193) (lf 13422362664) (lf 1140957193) (lf 1140957193)) (node (lf 9224227824150619963546) (lf 900822184887795764) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17114587355) (lf 1103490769752735756) (lf 17114587355) (lf 17114587355)) (node (lf 3277079) (lf 6125057704176870785044) (lf 3277079) (lf 3277079))) (node (node (lf 6789122479188201341064) (lf 123158187999296) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 125908377182403) (lf 109958276907062) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870067985174806694) (lf 1130500274499485732) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178821) (lf 765702103586127908) (lf 3178821) (lf 3178821))) (node (node (lf 55528894275589) (lf 3624304680) (lf 55528894275589) (lf 55528894275589)) (node (lf 13758980237) (lf 8486529200181396406336) (lf 13758980237) (lf 13758980237)) (node (lf 1007699) (lf 16443179112) (lf 1007699) (lf 1007699)) (lf 3252619))) (node (node (node (lf 4630814725) (lf 123155503644696) (lf 4630814725) (lf 4630814725)) (node (lf 1369129474381381648) (lf 1116987273641361452) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1794139) (lf 137999045009434) (lf 1794139) (lf 1794139)) (node (lf 14093884496544365527102) (lf 882780300735184904) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12013707411) (lf 116559775957036) (lf 12013707411) (lf 12013707411)) (node (lf 11732696719070832541726) (lf 1035937872303685684) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1859683) (lf 1130534358286712852) (lf 1859683) (lf 1859683)) (node (lf 3227943) (lf 828750302432985110) (lf 3227943) (lf 3227943))) (node (node (lf 4228128799) (lf 119860458373196) (lf 4228128799) (lf 4228128799)) (node (lf 12027628456416746422278) (lf 125351439925302) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61030076801099) (lf 1130500274633703462) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391829) (lf 828759099599880230) (lf 3391829) (lf 3391829))) (node (node (lf 15436406946) (lf 125351036895272) (lf 15436406946) (lf 15436406946)) (node (lf 1679561) (lf 9150539933640156676168) (lf 1679561) (lf 1679561)) (node (lf 1859795) (lf 1103503967650562116) (lf 1859795) (lf 1859795)) (lf 3539325))) (node (node (node (lf 40134925950981) (lf 774702702415675416) (lf 40134925950981) (lf 40134925950981)) (node (lf 11363716796102272647188) (lf 8486403088396713525292) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245066907) (lf 1103478674856214536) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227907) (lf 8191020978444014092300) (lf 3227907) (lf 3227907))) (node (node (lf 83572884127876) (lf 15301640244) (lf 83572884127876) (lf 83572884127876)) (node (lf 106115557171361) (lf 1008926169741606964) (lf 106115557171361) (lf 106115557171361)) (node (lf 107598678076773038304280644) (lf 1130534358420930582) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506477) (lf 7453367393773962166294) (lf 3506477) (lf 3506477))) (node (node (lf 10625756967207516225552) (lf 126458467762266) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1646791) (lf 9371810782835944980538) (lf 1646791) (lf 1646791)) (node (lf 13429720636300764741676) (lf 1103478677137915946) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3440993) (lf 792726999885283370) (lf 3440993) (lf 3440993))) (node (node (lf 10994520700901422022666) (lf 1035933474257109032) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1728707) (lf 1026932872340865100) (lf 1728707) (lf 1728707)) (node (lf 8523800679) (lf 1130534361910591562) (lf 8523800679) (lf 8523800679)) (lf 12482723847))) (node (node (node (lf 614411) (lf 9371810764144247308312) (lf 614411) (lf 614411)) (node (lf 136352328261784) (lf 981879283881033772) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101305045) (lf 1103463281961631756) (lf 15101305045) (lf 15101305045)) (node (lf 3326217) (lf 765688909446594572) (lf 3326217) (lf 3326217))) (node (node (lf 18143619751945) (lf 17046683702) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235342531) (lf 981886979388424246) (lf 15235342531) (lf 15235342531)) (node (lf 65428391780423) (lf 1130496975696117792) (lf 65428391780423) (lf 65428391780423)) (node (lf 3522871) (lf 747685506053357600) (lf 3522871) (lf 3522871))) (node (node (lf 11476967587) (lf 16643981418) (lf 11476967587) (lf 11476967587)) (node (lf 13691871426) (lf 9371981919621785370682) (lf 13691871426) (lf 13691871426)) (node (lf 2089199) (lf 1130512369932877872) (lf 2089199) (lf 2089199)) (node (lf 3441003) (lf 104465953521726) (lf 3441003) (lf 3441003))) (node (node (lf 11068532859376786243596) (lf 1008922871206674472) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295802005) (lf 1026937270387376212) (lf 14295802005) (lf 14295802005)) (node (lf 2056315) (lf 666607518621007880) (lf 2056315) (lf 2056315)) (lf 17046683659)))) (node (node (node (node (lf 1597603) (lf 1144034160575987719) (lf 1597603) (lf 1597603)) (node (lf 1564843) (lf 1144040757645852712) (lf 1564843) (lf 1564843)) (node (lf 2040033) (lf 1026943867457142880) (lf 2040033) (lf 2040033)) (node (lf 2007261) (lf 747672311913824264) (lf 2007261) (lf 2007261))) (node (node (lf 3288473609) (lf 15033172008) (lf 3288473609) (lf 3288473609)) (node (lf 12685107373) (lf 900825483422728244) (lf 12685107373) (lf 12685107373)) (node (lf 193520556818524) (lf 1130525561656688652) (lf 193520556818524) (lf 193520556818524)) (node (lf 3195163) (lf 7231862348601457147924) (lf 3195163) (lf 3195163))) (node (node (lf 10404224882845061103626) (lf 136352327729216) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 125907571875973) (lf 1117004865827602486) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755017) (lf 1130507971080994852) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227975) (lf 855785095276511268) (lf 3227975) (lf 3227975))) (node (node (lf 94569074278532) (lf 116553870114856) (lf 94569074278532) (lf 94569074278532)) (node (lf 15906480325) (lf 1116998268758081600) (lf 15906480325) (lf 15906480325)) (node (lf 679987) (lf 1103490773108179006) (lf 679987) (lf 679987)) (lf 3449251))) (node (node (node (lf 13221568645) (lf 136349643374616) (lf 13221568645) (lf 13221568645)) (node (lf 12953460909) (lf 918828887084285996) (lf 12953460909) (lf 12953460909)) (node (lf 51133398278171) (lf 138003608412254) (lf 51133398278171) (lf 51133398278171)) (node (lf 9408965512754617893054) (lf 5534689831825006821388) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14161207443) (lf 126455380754476) (lf 14161207443) (lf 14161207443)) (node (lf 17114325179) (lf 981896874993221684) (lf 17114325179) (lf 17114325179)) (node (lf 15504023779) (lf 1130496975025029142) (lf 15504023779) (lf 15504023779)) (node (lf 3424553) (lf 7305649325995941199894) (lf 3424553) (lf 3424553))) (node (node (lf 6375596059) (lf 13691076684) (lf 6375596059) (lf 6375596059)) (node (lf 12027736546106338197510) (lf 1144040757645852726) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 109412288176133265261609034) (lf 138001058676774) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539285) (lf 855785095410728998) (lf 3539285) (lf 3539285))) (node (node (lf 26940786663433) (lf 139646432886824) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728595) (lf 8486529204579442917448) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 1130534361507938372) (lf 2007157) (lf 2007157)) (lf 3441023))) (node (node (node (lf 79791760533807327459983364) (lf 1026904284635496472) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 34638307581975) (lf 8412634126500250615852) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224362949183415074970) (lf 1103486371437723656) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3318163) (lf 6272568601973985820684) (lf 3318163) (lf 3318163))) (node (node (lf 116558434312324) (lf 17046683700) (lf 116558434312324) (lf 116558434312324)) (node (lf 9445602264933595480224) (lf 1117015860944044084) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 125909316706469) (lf 1130496975293464602) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244337) (lf 8191264178321450680342) (lf 3244337) (lf 3244337))) (node (node (lf 15033704600) (lf 125359358771296) (lf 15033704600) (lf 15033704600)) (node (lf 13490495625) (lf 7822338323837052616762) (lf 13490495625) (lf 13490495625)) (node (lf 15906676941) (lf 1130511270018580522) (lf 15906676941) (lf 15906676941)) (node (lf 3375461) (lf 909820590197129258) (lf 3375461) (lf 3375461))) (node (node (lf 102815948431523) (lf 954873077803057192) (lf 102815948431523) (lf 102815948431523)) (node (lf 1744981) (lf 9371981929517390020684) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 138004682096744) (lf 16712130791) (lf 16712130791)) (lf 13422362635))) (node (node (node (lf 9887797105876965343236) (lf 7822338305145354944536) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34638576050203) (lf 9371954890327439704108) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034767) (lf 1103469879031496716) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293453) (lf 7453376395475658784780) (lf 3293453) (lf 3293453))) (node (node (lf 101715631349911) (lf 116560715481146) (lf 101715631349911) (lf 101715631349911)) (node (lf 1613893) (lf 102261695397942) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 1130507970812559392) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473723) (lf 855785095008075808) (lf 3473723) (lf 3473723))) (node (node (lf 15235080355) (lf 94561624227880) (lf 15235080355) (lf 15235080355)) (node (lf 1679437) (lf 8486403099391829803072) (lf 1679437) (lf 1679437)) (node (lf 17248936113) (lf 1130525564072607792) (lf 17248936113) (lf 17248936113)) (node (lf 3244397) (lf 1071965575314260038) (lf 3244397) (lf 3244397))) (node (node (lf 95119232770189) (lf 1117009263874179112) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728663) (lf 9371981933915436531796) (lf 1728663) (lf 1728663)) (node (lf 1007675) (lf 675614717875765256) (lf 1007675) (lf 1007675)) (lf 125351036780555))))))
set_option maxRecDepth 524288 in
private def p30261 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x143a888c6710cf9443e13f81d6a21b01d40eb50f5a1ea0252878c5c121e1442e11682caa2130aa416351078c261844882c213042a0842881c7bd0df71ebc37d5101a0ce1aaa87fc7890d95080e101903ea1fb1e7438750fb907a032c4a650f9869633a22f6c5ed21ef18343cd87af0f5943ce37486c18f1e1b02877c8f321de43cc157860112f141168228156a1eb1e2434345ef8b820f0423385ee8ccf199c39e50f38c0a2422878c5d10bd943be86590eda056339a875c7bd0e871ebc3a150e9a0ce1b22873c5650b0d1e763cf879ca1cb1a2404a47378f5e1cda871c5c7048a0952870c2c30c0a438c87084b4a1c7180487182a7055e2e82871c60116860aa458550e185562bfa86fc1db0d921b1c3cb87a90d6e1b7486ed029055608da86dc24504a543666d183ad1b59435e1a7802b00c1198e331860ca1ab14647d650d384960abc14147b98f761ee480346f98b82091414186f90f761e642f650d199be14ec67650cf81fa019a7dfcfbf188d433630186011f6d42a61d783ab2151432e113901aa19305d40cf50a78b8e429a863c10300cd429e12290a6a093076404a90490d8d344e3d386c4990b344c6428c8aa18b0d6403750c386b2430601c806aa17f180c6b28fdb1ac5194e02880950d02194c36d86050c020b041618236a17b180c1bc8c9906fe009403f50bb82e213ec0da50b98f2e1ada85bc09f0136310285ac1b9037e313a689c1ed03ce344a0aec2d102b942ce35586718f2e19c2858c60318d63f6c634509980a206fc84c5021812a111c3408d4f0ca612643539020a15f013c07250ad8a763532855c603075a0ec4854cd4d1fb63522830c04f20c1429e1298ff9050542963dd86f8a14713bc27d8dcaa14312cc0b14c998c063f6c1bc83971931427e050809f189542762e38253200a17b2834c6c720d208ca84dc6110c1e161a642c1e519094266013805ca12f353427d8dc28cf71ea433d5025a04a08ca84ad077190d3ebe3018cdd19da13ec7ed8cea8cd716843068faf0f2118d63358634a12717043359006a06f13642d090370ebd42463d486c6a0c7418c35b508f80a241ea846c09500fe422e34087a70cf1422604d81ed0465421e45f88d9032a25a282fc3ad0762370a330c725012a1984345465f8d661aec329865f0cda1c8c82f50858d0a025232cc0950d021a1432986590cda1c7c82fd05f00c1420e3cb871ea1031aec3a78722a0ff1b84119507d80a2014c6a4507b82e206c283ccd7720eb13ec83a50778c0640d283ac2eb067d41ce30183ad076241c66bd8fdb1aed41be7ed8dc6a0db33ac7ed8cec81c7017400080e2a0d719ec834c7a90db941968328094a0cf1e5c34a50658d2a418e3cb8684a0c3025434286590d2a03a211ac0950d1208d4370c65f0dc1417e0028338a0bb01cc03a8cdea0b7159c51946918f4e1a4282cc039010d410e0279042a047017404a90230cd9415e3c486a2a0ab181430082cf0581414e3d386b2a0a31ea434f504f8c26184410f820ea09b1e9c38d504b812a1a7c824c7a90d05411e3538154a08b025481186a6a08702b4820c0950d0a196434a80e4a07f010c043503d816603b281dc6970f121ae281cc0e300ba1a443d3866c8d1b1ea434650378f761e4281ac39706f140ce32f86baa063043c817c03900cd40b63de87758f5e1dd2813c6bb012a197c34441a98c0a180c81341a18342005c0d4502b8c0a180c096502982e206ba813c0bb026108c61189025812a1b6c811c7a70d01408624d8156a03f180c1d783ab203b373c7ed8dd6a037184430790198432161a80bc3f701b540562e886331f4a17aa809c0192023007c0cf4fb9807e3ee2807c5d7201b18cc335c7b90cd61eae3d5860ca017181430181309f4f17447d346f78c8615cc31d46698cd21bda7fccff90df105fe0be817f0b7917be1f5873d0bde199e33387a2a013174c28f85eaa00f17447fe4fef9fde1be2802c79b0dcb1ebc37246658f3a199438782c6a00705ec01050018bb218d27ffc14f05911c2e38586ef8f761bba7fec5f90c691b9e37382c90cca1c3a7fdc7b91ff31eec3714ff784aa3f263068fc90dcd3fd62e085ee9fe7156c31447958f2a168239cc79f0e711a76333869c8e831eec3a04ff18e823fbe3dd87989fdb19943798266899313242de4feb8f3e1b9a264c01b003a13223abc49f0f3a1e7c3ab4fe98bb20aac1324fe7802a00741954fe582f205dc7ea4fe3852a3f8610f8fd49fbf104420680c49fbb0bd41ba4fdb85ea0df27ecc0d7003606927ebc2330d661e9c36d42998c0a0a7c14c4fd58c0a0a627e9c6010c8e0a843144fd18bce0d127e7c7211f9b1e2434b4fcb8c1a1d8c7e4c79f0f6105ee0bc817b0b793f1e08984349f8b04441b080689f87043c0334fc182223ed2084c109086912d6300860516f112be25a84af0c513efe635844718dd3ece1778fb29f7b0d4c7ddc2ed06893ee61ae806a9f6f12ac24c4fb586ba01a27d9c39306e93e5e30682c70f5a1ebc38646638f62199437387ad0cc61e6c7cb4fb18c1a1d047d7c7bb0f553eb62e085ed09b23eae3cd87618f5e1d827d4c4790c513e9e2f686331f4b1e647d1c7bb0f713e86061812a9f3f170429585f09f3b17042ea85ee9f370f441e980209f3317047cbc5ef0b26094a7cac5ff04960a9c1404f93835a07322f5c5c10bd5) (ReplayFast.packedGroup 6 0x453a344c217091913c609f8073042e13c4301837d003e085c80f804d012a30f4344862f0e9e1e2c2b884e9036d30f680f804d012a1a043d386791b0a180c8a389cf83ce4594329448d810609740f4848d139e025c8a7821909e1273e0f4825d01061234301837d05de0b8c80f813f00e6013404a86850f2e1c7c80d81e909d601348b58d4320723672246c60306fa0bbc17185ab1fb616cc28b901f027e01cc02686010c0a09fc2468095012e32648a3862f16ee13ec84a448d8b5616cc28b813f0c02181434387890e0a123431782b716ee273c0d68d4909da354a246c6850f2e1c7c80f804d22ae373a041c083091a08741118d5c891b07a404184eb04ba407c09f80730c06123410f821506fa45ac6a18d7105de13ec04f81bf22f23672275d01b1b5912360418d5d04ba180c10c837d05de13aa041c25d03d2407c09f8073009a184c301861106f20df41bf801f00320b8c1778083043a085c8b48d5f1ab200ac1a5809f22e2025403c8681041e1e9c33c871701020c3c64284cb0345020e12e860306fa007c302848d042a078404184f1a0ee13c2041c1e303d2180c12e8fdb06fa0bbc80f813f00e6013404a86810f4e19b4362862f20ee01cc02680950d021e9c33c860306f20dfc04190bd190e13ec5ac46c5809a35546e78d851b7e06fc015834b00c11236246809722e1194e0128080891b07a480f8073027e013404a86810f4e19e4301825d22e200948b2807e84bb111c0f4901f027e01cc12e8da304460864362865284bb111c6d88d6503d2375c61e843b088a407c09f8073009a17dc300860504fe18bc5bc85310a7236f410b8d7b013e025434387890e0a1d3415b82b505860b146828d9104ba45b407f8163093612326dec1e9088e375c3178db11aca09fc6a684b51b7a097c204916c9b7b18043028b029b6b111c6a686010c5e181413f8b790a7214c461e843b088a04fc2fb86870f121c148a082b69b6307a480f8073027e013422382151af6027c10e8d4d1bae087c6d1862f16b213bc6ea4b59812a1a243a7878b0ae11b1604f9176896b375c2d985ab0c02181425a46539a9a35ec0df8652896b145c84b8b7683d301cc0268603211607a425a8fdb04420df46e38d6705de36e4015834b20ee327c04b821b044a35fc6a781e702e206fc0eb80610ce21b2225ac1e9211601cc0268dd10436089411382211afe353c6d38d67013e05c40df813d0d8a371c5ac836721be12d25acc04d012a409c34084e90f4e3ef43368db921ae376a362c3a9204e13cc6ed41e980e604fc10d8225044e07a48b58d711a86456c6d541e988761114223813f211601cc30181e91fb60de41c983b9076e2d643628db1069e372a362c34d069636f2278c09f012e323a275c447027e01cc02691711ab242fc6998d5f012e00941d781bf22e907a61108225043601342fb8c3d1aca35ec6a6809f02e206fc2ba8dd522b6370c7de8db500560d3c030866d0f4e1acc362907b035e075c27884eb04b607a28adc09f075e13cc8ad5175869645d404a5179869619625acc6010c0a2d742408b58a2ef08646bd508d9936083c523c1e7148d422e845822722ee369a845c11b00e60134846821b044e08848a78d5d229635c404b802503ce422c03e517784fe08846b3508d84fe42341109168a11b09fc223811b00e6013430183af044235948b88379012e00941bf908ca2eb1a143388060a2e741dc64f514f9b4e324c223914ea2e3359c645844720ee35928b7ccd71b5a02b413f8124a2bb331c666915d22c5122e34387890e9a1a0c3d4872b1aba358c85f8d671ad60dac317837f0916126c1ab83bca25b18bc896468b8d1602528b6ccd1088e333280ecddd088e180c80e516b8c0636846d38fdb088e368a8b4d0bf088e359a247c62f091d459e31782b6a2cb0dfc1bc40e5809a03d407250d1a1de434467951638a760dc28b0c6030c0218bc223895ca2bf16ac2da8412a2bb09fc0078011024a0da40ed515b83960d3432cc04d0cb14566330833ca2af0cdc1a58dbea1f30b8c17790f9066d45560f28a4c84bb098c12e866aa2a73f6c6e841e983d219aa82fd05f1b9e0ea46eb51518d0202528a7d0771b45291e162827f148d453604a90250d021e9c36d912b1aba079468f506d8c060eac1d7906ca297180c1d583af1b4645267ed8da0a28f41dc651506fa0de37428a2c1e30465450e30186011aba35943178447182d40e627d9038a27b14ec89e514184c2096c335513f8a762daa813d027036144f61b8800f0241449e30183ad0762449a3c9c7af0f26168289dc6bb0e9e1a6407449ad855226b2894c2a911ed2e5630186010c0a44a415382ab16d92c1e30186010c0a2c1c5ca82af169544e60df8d838386360a89bc047021a035a89ac04d037600a402e513384fe0aca898c6710dbd44be2008da0a25b14ec6e850a98c0642a2895c2c5046d40e61a5833881c70134071874f0d7606bc00680032071038e02686750d32038a80fc3b3203d418e83181b2a253180c300860516620aa457b51279a0a3f6c68151258f121c12891c1c31b55448683386a0a23f1a240eb86cd8e9e1b320fcc17703f144760bb820ea237085469947258e121c92845d08b012907fe02181ff02ee067a88cc6830129445e6ac827f1ae1445687e82ca83f318140fc81e0a16742cc0a951138b02)) (q (ReplayFast.packedGroup 6 0x46d08d4309d63f6c0df8da320f6458c27482e71f7a3672000c0831aee01cc301860504fe2dac092800d03ae079c64c8001215a3552000cd7700e6020c13f81250002028c30286030c022db402681bf20f6017484a80ef01da45ba687c6c51aee01cc02680950d0e1e243a686830f521cac34087a70cda048c04186031a1e36846a18d5d1fb606fc6d18dcb1f7a367401582e700c20dac1a3837f077a100424d84891b4d372e30284e91b95425630186050ace2dac15482368d8b35dc039804d190e025434287970d6e1a0c3d486c70d3e1a043d3866d02460cd484a86c504fe350c27581bf09f641ea362c5ab0b66145c53a808300e6180c300860516d62db40928b69001a029c2b381d7196e1b140f181e70092435e0438ca2a12b321c6bb812300e601343028d0f1a86357427581bf09f6372e813816782ce07840f190249a1f020c6438d7700e6013404a86870f121d346878d551aa6123c6a74d0f810635dc039804d012a1a043d386db212a048a643cd77024629d4039804d1a1e445c04a86810f4e19b46438da11a8606fc0b88dcb1f7a367486b8daa990f01cc02680950d061ea4363869f0246020c30186010c0a09fc5b68125001a075c0f181e703ca321c86ec04d012a1a143cb86b70d021e9c36d81bf21b9445e88b82211ab9445e6bb8123010601cc02680950d021e9c36d82211a6642560df8b95046d35de09e8133212a42f2687cd770246020c039804d012a1a0c3d4869f0d8e445c6a1827f024a00340eb81e303ce0794643cc87207e343a88bc6850f2e1adc34087a70db601340df907b09e608dc5ca8daa9aef048c1108d5d027a44fc1a68d688247048c80d8227024729d4039804d1ae204f409180950d0e1e243a691171aee35c46c2813d010610042478d7ea22f29d46b8813d00e6013409180950d061ea439580830c06180488b821d1ab244f46948c3ca22f354c8a0412394ea35c409e808300e6013404a86830f521a7c11091170245405e0249016a29309fc12f8af6a0e3180c8385141866a16ac2d985170c0618046b88d371b0a35fc31784fb182d44fe039804d012a1a143cb86b70d061ea434f86810f4e1b6c33680831a6635740df80610002000c09281af054e08da89ecd71225a361253ac21714e944b630186010c0a09fc3178b6c9b8f180c3028dc71ace37747ed827f227e374261ec08300e637746b38c3d1ba243661759162a17b04f409f8da694eb086453a5063a0c6025253ac0830c0644b485e858121b229d48a450bda25a020c039804d227a369c84a81330b0229d404a8da10d0a10443cb8cc70d2a42f289ed12d010601cc0268603027e160427580950d061ea434f872b14ea36847ed8da3042a44f46ae4a7589d6350c30185b30b56181419a84fb0a2e30545b482151aba08ec0ea8a74a25b020c8968d530c06160480f8ddd07620eb48a99140a25b354c04186030c0218142c0912d1a9e35543178b6d04fe446a896c13d00e601342c080950d0e1e243a680830c06180430291571fb645948bb827f16d644b45b65177a2e604f4041848ea2af020c30185b30b56180430285172282455c27d8b69182e09fc8bac62f22e708546b351578d061ea434f813d010601cc8ab5165827a01cc02680950d061ea434f808322af36b48a7c27f0245451e38e91458f521caa8a0c6030c0218146e38dcf0c5e2db413f82151ac544e602680950d021e9c33680610006409a86fc2151ab942f605680e4a12b180c3008fb719fd422e301837ca073097c29d8afe9bb7180c3008fb719f5375630186011f6e085467b44f18d3e1b1c2784dcb809a13a489c90269b7f373c2088cd684bb04f4039825c89e309fc09e80730a7613c26afc60306fa0bbc300849906f20d8c15286130c1e42fc6af83b1069635ac7db83b5043633dc16f8d59058a243a6dec4011ac536e68a281e09b6303bc076448d85d6013404a86850f2e1c7c24640839aa6020a6d6c2151ad513d61d484f49aa7180c3008d298952126227ac2211ac9097605681e984be4182041c1e90106097469484f5187b354c039813d1879354e04b9172987b37743018fdb1b8e0ec402680950d021e9c33c8c3d1afe41dc4e78c9e987b180c7ed8c3d1bba371c1d8804d012a1a143cb871f042e37746e383b1009a353c27d833c9a5307a40418ddd0c0609747ed8dc7076201cc6b3821d1a9e13ec6a9821f1b4e04f46944d538106359c04f82151afd34a610e8d4f187a180c7ed8dc7042a19640df8d7e987b180c7ed8dc706963ecc6dc425d83d2020c6ee8dd104ba027c6bf82191b4e08546b3853b04fe085c6ee8d4f187a13bc6ed4c3d8b6616ac302850f16e91a266a78ddd0b6616ac3028dc70a2e13e627d8b7484bb07a40418dd104ba13d680d8da684bb07a40418ddd075a01cc026813d012a1a0c3d4869f0d8e097410e8d670a7609fc278c1db001a047a12ec1e9010637741d68073027a013404a86830f521b1c6a7825d1ace14ec13f817103b509760418d4f03d237741d68073027a01342208449042a35fc0df825c891b13ec19f425d812a1a143cb86b7187e17dc302902503c607840b38177204e06bc69484f909ea096c0f7866a810707a412e8083091a13c434480970446453a344c08303d2097424684f1203e04fc039804d0c06025434087a70cf21a2480d8d71139e) (ReplayFast.packedGroup 6 0x25404c8c8b007243041ac850f2146450c6b38499076a0222071cd6b075a34cc02886850f2e1c7c07184111ac60bac53a833e81c71a0c3d4869f1ad60eb46998d5d1ace111c09084f5001e122a000c0012036089c000c00121da07e400086030c02059c071821d044a096c09b808309321c5c0d484ab19b1096e3018fdb000218141e286030c0a0984000804d19c64174679809f0762025434287970e3e43e484540e38002038c04184050e2d038e0fc860302ce3f6c1b180010c0a096c8388ceb1a92027c0d48131037e02d4071425b83f2059c301860504b60986098801d06f9096e12d8363000201346798ce319ba3ebc1d8809f037e422c1778ce9069644e432f80090361096e3018fdb00020134110908b003a0bbc8058ce919c633ac66e8cdf00560d2c04f81bf00c219b43d386b305ce41ea0b3c25b0a7a096c0fc8261205600046798c8719c633b46758cdd00ee0eb40b381410106104465c4167837e027c000804d0c0a025434086850f4e1e5c33686db0d6e1aec65c825f02ce06ba35dc1bf013e181435d801b1b711aee000804d1b6244d402e8cdb004600ac0bb802105da33a2130c25b04c214f610e902b190d054e1628152891b305466b426183f2096c815833520be0004301860119e633b466e86bb00ee0004671809f0919096e112826103f240ac12d45359306260415489948873097c07440e39996038c658425b800233b46758cdd080200041108cdf02e243bc29a853d00ee338c0df809f186e013430185f70c0218140418cef20da409c04a90dd0d0a1e5c35b9025205207542ed825b16da110c21c866a84c340ac13040e384be03cc07147178002180c3008141026e020c7db8cba84c30004676822504c11aee09b80831f6e3362130c1f90002338c30186011a52000466e8077010633bc8ad8cf083f3000487786030c0a16040fc8ce709d604c400e82610a760df46d14261a1be07e610b80010c0618140fc82611fb60f161be8ceb003a04c2130c5812056085464341f98b020004026860303f20d8c1bc837d06fe007417182ef201633a46798cdd1f5e00ac1a583b1067e1c6c38e87230f4e1ea43a787170caa1aec187830d042a0004877854b097630dc02685f720ba337c0b8907b2176004c0e181bb04c2096c1e2903683f31604815833520be00040268cf319ba33b464384fb05d607e419f8cdb0e4605a40dd874f0d7606c2643c00121a1305e03a9060982b14ec65f4a759ad613ec69942e789e633c2091d04d0cd9020e0a0814519a206a46774001a196000404f809d0106048c1738a751bb644f46bf4a75842e0b9c0418001012e048c3018a75192613ac6a190771b4614ec8918a04960f350c27586030b6616ac28b8da109f6305253ac2e703a6020c0008123013a180c300860504fe2dac53a83351fb62c1c896853b1b8e3edc6824b078c06181404182e704fe048c6aa89c70246070c6ef4a758c0a180c04182e704fe048c2d985ab0a2e2da44e381230c06020c3028b6b0c022db42b38d55035a2bda173c0830002027c091809d0c06180453a8ddb1ae236146ac8d7f043a18bc69b82e7141129d686f82170002446c04e8dd5024636b404186030c0245cc31782151412070c6b444f58c0616cc2d58601066a13ec28b9175182d048e000809f0106180c3028581024635c413f82251a6e271c173c001013e360a000c0012036089c000c00114ea020c30986030c02183c30282e709ea407c1b78b0704fe2dac5b685691bba3edc16f8d0d187b0b145a54b07800213d480f8d531b4d13d61128001187a13d48a5912f1b4d13d653a80830c26180c300860f160e321c302860301060b9c13f84f51a9e06fc4e34c87800213d485481bf05ce09fc30280830c06271a61ec4f505ce00043018601075e30f46948da6987b00041d783a914ea020c13f8d5303a6184c30186110c0a374483b820f193e2e560f38a4889eb29d46b880010106184c30186010c1e13d483883ab1afe2c1e7db89d385be273e5ca8b0689eb000453a83af1aa635fa173c00114ea020c173901f06de13d41d883ad1aa61b12395c2c5160d1b16301906e89eb184c30186010c1e13ac6b58ddd043a3edc6aa82df1a1a06fc16289d286df41cc6c242e7800208846ae82e7217e0eac6a98d6685cf0ebc27a8d5f1acd048e1108d588003000480d82270003048c0418073009a180c6bb8001043a025434187a90d3e1b1c39582e70d8a273c61e84eb1b423f6c6d1853b22c60dbc008837f03b2078c0f3808d192530f66bb80730c06181413f8b6b024a003405380ad03ae078c0f381e5193230f48ae912d0a76371c2088dc2939f1b141738d7700e6013409180950d061ea439586810f4e19e40418603190e13ac86c8da320ee273c6494c878d8a0b9c6bb8073009a048c04a86850f2e1c7c34187a90d8e1a7c04186030c02181413f8b6b16da0494007800d014e075c0f181e703ca30f42b3833e987b32dc6518d2f008e021a362c2e71aee01cc0268001043a025434387890e9a35743628d6b010636f42478dc68d8b000410e8d5d05ce35ac6bb8073009a29d404a86870f121d3434187a90e56020c30986030c02183c5ca8b0705be3edc2478c3c85cf0894000cd770246020c039804d0c06321c04a86810d061a143d387a90f2e19b436d869f0d8e1cac35b86c51a1e))) (q (q (ReplayFast.packedGroup 6 0x782108c00100ce31620fccd551a5e01440dc823083af180c3028b4b16a6111c29d8ddc82af183c309807b05be059c09e81571a9a35ec6eb8d0500a20b140eb8dd11af6341405080730c061804490891d093215a424d904483af375c300862f1241055e307861300f60b7c0b386030c02075c0fc815704b612640008c4b0072084212dc13d00e600043018601058a028412e8d5518a642ac24c825b0d5a1e243438095009e41f42088cbc84bb0284162813d00e6180c300805106d20eb404a86810f4e1a9c12e825b0931097609e8073014201441d680950d0a1e5c38f800104ba3114208907518d10da602880a1058a04f403980010c06180463a849904b61aac35687970f121a543438095075236fc056843884b7126c01c815901de02241da806882af04f403986030c02126424d815719ea34348938c8100a2026c04a825d0d0a32ec3cb84110e3e41d46814157827a01cc16280a10fb6180c0ab41f980f6059c307861305be07e468691611a1107e630185f70c021814162825b096a30fc48a88f9124207e448e425b8c06122c6ee41d78c1e184c16f80010c06180462c8d3719f60dbc6c284b51afe075c01c825a83af014409e8073191e026404a86850f2e1c7c12e8cc3082241e20b3c22101c503f61ac806a81c701ec09e80730002038c6358d4d1aca01440b8827f01fa059c01c8fc31b21059e6b28d7b0c26180c30086110c0a083c64d81e7013629240eb8a4d0d8e1ea43418095090e3edc6e840fd9aca09fc0008c6b1af6184c30186010c1e0b7c68282c501fa00e40b3825b842212620b3c6030c0a2d2c3008b57000231ac6e8848104222d3207ecd651af6184c30886052119038e03d86030c02038c7db83c509d60da424686030c023edc03d813d00e6000462980fd1f7e31bc028817104b60eac0b380ff0f521a0c04a827f027a01cc301860501da028c09286a30f121b2c0eb822f138d0da613f807b027a01cc30986030c22181410784f106d2079c04d8a491002292c22383671a9e02540b8911e89e3000430186051f7e2e5462044eb84fe180c3008fb70002184c308860518b235fc223825b04c2082c68b8a4903d6323c246c0391f890f1630186011f6e04f40008c551ab234cc6b380510756111c12d90310002315408786030c023edc6b380731916026c04a86870f121d340af849b0911038e03d813d00e6184c30186010c1e181416f80e31a6634dc67a827f058a02844088b5316960d9c81040e39aa6038a0abc157123a2454356836721e90b9e343809481c70144307861300f60b7c09e80730c0a0f140718039091a09fc27584f1088e342416280a116a60d9c04a86870f121c1489982e7218e3652278c60f0c26274a275cd7f096b111c4e7448d80f2183c30982df1ab233dc8b8872a81c7184c3088605041e123413f80e3096a111c6848a47193d12d630186051696292416281e71901038e301860501c635fa246c6031ab233dc6b382c50917111c48a43c58002180c3028c5518b2312c7df827f18790da63098611041e180c3028c8f193e111c5248c8504b6098601e8fc284b7184c30782dd139d0846210841d00d1038e223890080f708542d985ab0c0a01ec10d90d1027a04ec85e8da31a8635742758cc7082214ec28b8da1160e13ec08d8b7480f7417400086130c22038c2c090d104b6098403d8c611b4613ac29d835900d600f401c82111a3e324c0f588c080f71804302827f00f635346668dd700a205c4056825f16062bfc2b3913b036901ee13f86030c0a01ec1b48b6b091a14ec12f8d5486d301ec20082e7888e45b412f8d4e80f709fc301860510162bdc57f8367091a14ec1b480ad1aaa05c412e80e90d2e1e2432d86cb0026075c011807b03c6435a130c25b0b0216ac2d9851705ce16ac2c085b30a2e096c86880e30c0a09fc1308d4d199a375c84b825f15f9098612d858121a209fc071915f04c2180c300849908421074037427d91c20aac47c4261800218146298c45207231d212dc58121a2038c00086030c0231546ae8d651a6632fc6b5825f075a096c19a826104ba3edc1ac8cf70132430464542618c0618046b391690c5e2cc212dcd6b1872180c2d985ab0bee18043028d630a2e29d457e8b2d167e2cec0fcc27d0892110431685370a5e19aa07ec0010c0618146298c4518c23efc8a440e381c61604868825b01fa038c2c090d104c2104419a825b0c0607e46d1916b09d614ec4ac41f988220cd4868905d03f20f146a68d050d8a014480f912d1b6a0d6404a90c10132326a1e2c27f0822180c30283ad0a76204c5b5844709e234243d48683012a02648618c9e83f309fc20883350c06181480e890081fb03f40fc42618b5616cc28b826105cf0b9c6d142618b5616cc28b860504fe09846a68dc31bae12d427d823d16a20aac57e4261880a09fc300860504c214ec5bc862f0d1109862d585b30a2e373c6ee844704c10b9e6a18da109d613ec29d897084c3180c302827f225a2da46aa84f31bbd096e00086030b6616ac3028c5318c231ac63a827f0a762dac7df84110a2e13e463441f981da005486741678d3e111c000914f18c1038e30186010b02038c7db800118aa03f466f8d67218a35ac2d985ab1ac6145c53a914281c735942c08d6b075a34cc028800118aa337c82e86030b6616ac3008cf701c6) (ReplayFast.packedGroup 6 0x204e1d1808885a70b4c314481185da0caa405c1a7003e0cb2400c7290d1619b43928061000a0cda3edd101215d1eee2778fd703611ede39490468f6b42bc89081208f6705ec0d347b18b9209c23d7c2270c711eb627982e506710da6044836902c1083609d80ad215d01f6016807c8413083431282088f530d640ab47a79f96136a3cfc01b034d022e1d0808a8f2f0bb41974795a0ce42ba3c8c16b20d20762179c60d0e260b22178c2f305e216f23c7c6450bca125431c46b18d621b223c6c6970e3e127a3c5c3890f131c5c34b47818d723f34074477fa0ce03a23bcd08106711dce05680e88d971b2c89282b28ee30144813476f80a2418a31ac5f90c691be62ea86f88cbf014c32f476b80ea443a3b2c07722c51d8e03b90d88eb717e484947598bf23e9a3a8c0471fb11d3e3028fe281cb04d4072465380e2194a3a6c5ff214d1d262ff90d28e7b00047df47358bf24052399c5f920010186026806080bb013402e4063809a018a02fc04d00bd019602680648a8f17ec2a345438bf6150a2a2c5fb0a8915062fd85408a7f17ec29f444f8bfa113a225c5fd0895136e2e184da823f01cc08f41af80a206ba040c0710101076603a81d8824301cc090412580e6049219dc05306750ce6029833880fb01c403e436d80ee0db219bc053066d0cfe029833e867b014c19e41b580a206d20d8c051036106ce02881b281d3013c07440e7809e039a1b5c07706d501fe038807e84af171c12b42558b8e095212cc5c704b10fb62e283ec87e317141f843ef8b8a0fba1f5c5c507d5094e2e3825283b701d40ed437180ee0dc2318c5f90c610a062ff828088a317f4228444d8bfa1132143c5ff050d0a162ff8284850717fc14145f18b8217c21f4c5c507d118ce2fc86328c6f17e431b44dd8b86137226bc5c309ad13662e184d88e631e7c3ca46f38f3e1bca35fc79f0d7d1cae3cf87628d2b1ebc34a46578f2e195a358c7970d611a3e3cb868e8e531e9c8a847278f4e1e0238ac7a70e511c4e38a87128e031c5438046ed8e2a1bb236cc7150db11b0e38a86c28e3f1d6c3ac471b8eb61d2238cc75b0e791c5e3ad87328e131e3c3bc47078f1e1dba382c78f0e611bde3c787268dab1e3c3b245a18f761682363c7bb0ee51b163dd876a8d771c243c646b78e121dc2359c7090ea11abe3a7878a87971e241e546ad8f121ab232ac7a90ca91a8e3d487188d3f1ea4357460d8f6e183234bc7b50c191a563d6860c8d131ecc306465d8f6218322d0c7910b41155e3bf855687971cd41e540138cba004a32dc65b0025195e32b80128cab19540094439813a013421c468784fe04f4159468580a240a21e2c13307891a0e2e390da8d03180437b44e38b96138a31fc6010c7d18ee300863a852b181414a46398c0218e231ec6010c791176301845c88bf180c22f445b8c06116a270c5cb09c1139e2e584e689cb172c27243f98b9a0fe22fac5c90be90a6e302829a852f181414b42938c0a0a4a230c60308c1043e1b1810e8c5b000485845f7807e3f0229ec00118d514de0008c648a6b000462c44f98002315227ac00118a513c60008c4e89d7000462544b580023112257c0011885123e0008c46891b0004630448b800231ca224c55f0c51110607f80ec887342cc02e43c580e6029c08f43b58dd20e963c786d486df027c84c4369874a12ba162c2a1041509762b1820a84b706e41194231a1fe1a8a0fcc74f0e0d043e10c807a81fb00f4033407ba05601ea071c00118b902560c88fac80f701ec04a82252135025610b807a8107025434387890e9a122203dc0fd219a03f40718ced00ee01ec6738cdd010633946718001188e184c30086110c0a09840878cdb19be082c0dc81e50a69020e673808319c60144677906d0002311c309860f05860b741308cdb037208c48188c7c81fb038c676807b19c6184c30782df19b2339c66e90ef01fa0d9c39540fd80ee028409b8051012a1a043d386db2256070467840e380f6180c30080e31b4603f47db8d431b4e111c0fc8d88842300fc7da41f99ae2000463082611a3e06e40878d711a3e184c30186111aba082c0f2898a81fb038c03d8da301fa426a0ebc5d90cd503f66a18d5301f9055e01e806a81fb33fc09980731b4e0eac110800118c235c40508051012a1a143cb86b71aba36ac0e0907b229a13cc01e80fd1b41038e301860102ae3edc07141678892110433540e382ae059c03d800101c631ac6eb8dd10c5e075c0878d9083af000463581f904c23642071c0e302ae00040eb84b518de3654087c605021e098412d806683af059c071821104ba359c13f853b21c2075a12ec0e30969084625a8ddc81c7055c0b3807b027a01cc00086130c1e0b0c16e80e318d635346bd8dd104c2014480f8d25037208c48188c9a83f334946bd86130c0218443028d65041609fc8aa40e38c1e01ec30982dd02ae059c00086030c02038c0fc821118a6353c223862f103e40c412e421183f20844028825d206200047df8c6f0c5e180c3008a0903fe42d212ec3ad042204f403986130c22181412e810f04c2084c0f0801700cd08c60f6809b046109760008fbf18de42dc04a86870f121d3424741f984220b0c09e8073000231d46ee810f04c2407c0fc902f194507e6697809b03da07e2108c0010c0a316408782610422096e00b8039220e)) (q (ReplayFast.packedGroup 6 0x1ace2f38412810307b4040469b8f4217c2244c4890d661a6a16dc2db167d43b60ea8f948ccf199c2f850e98dda0962870c5eb200a095236ec1710ee11a7e3dc90f083330664119869f0db9437e0dc8770a1bb043c29e4dbf88ce36fa6efcddf21c5436e25d854b09b138ae25f84e29c3f38ac70f50d98c9e411228ac6e504b1144628a85ad0a21435e7ac81e71ec50cce2e58332a1a712ec868d0470be1433e1e690cd88f63342863c5d10c61431608683f70869430e1549006a17f0bac1b550438276410a85ec79b21771b9412950b783221a0a347c1950aa61372067c07f0d1e033a621c0110006310a7d7c6491f5d42ce2ac84e0a16319b48268336a15b158431450ab81960fc24e3c243138d42a66eb82529d6f44c41194dfd81e237f2686cd0d01ea03dc7434d0d9d1e03cc75b47818f0206d23a9cd0d0ea5429e2f08fe2a1470aac39982c70e261f0a715c1b91c55426e0e08e0ea133380c0e08e049de7070c0e58ef2894b1c7c2524ead9d5a37bc0e18ea2a12f36c4871509580b6381a849c1bf03763c62846c011067d420625f85128cbf197c0d8507f853e0a5277ecefd037e3bda83ec447024941ee0a291668ee704ec3b9507987ae0bec2de4dd1828203a2056c13b015a03c43da46cf80a613ec117c0770a7605c411781b11ba21af2117c22f03b21b3c6e8c6bb0ad908be1178dd10ad941d6193804709c941ce64385f0a0e316f4837c2fb06ed41b634490698e1214fa831c7090e8d417e36386e2a0bb235c41c80cb1291411e3cd876109ad4116302829d0c5141062b985e30c7140862e985ea99ef1544810473f807601b21f6c3090e7e0fb42cd859f09b6375c12a473f8e761cfc36a86ed19ed40e62ce8256a06f0c24818c4bb09ad40a62c885931b71409e1ea845b19f6104a810c3070a4a135a1f2c59b07ca136a80fc4bf09c133be27184e1009633ba80ec4650902112a189c313063e008280dc2ab0591372e2e38dcaa02b38647a0834b1e85403e79a8f450a763d2a805c1ad1e91400625f83410a253fb62ef8fe38c9617d27ecc0c704ad3f5e7f582529f871a542cb83ea8d03178c3404fc1854a18ea7dfc51b09ad3ed623585c504960abc6b54faf8bc217d27d3c71907d13e8612a8ddf8dda1e947fa4ddd8a4e3eb26edc4d91baf1b543744dd5848609525acc3ad16b1374635790e48eb3170415787589b9f056c1394dcb9f921a0a6e3c79b0dca1a0a6e1c4bb09b136fe1e083ea9b7b016c6f44db987d636d612a8db18dda1cfa6d6c02500b936ae38486fe9b4f1c242a04da398ea15026b5c5ff1ad536562ea8d949b433fb43df4d9d8baa092c6ca4d778dda35da6cac2671b233fd46c4c6690f491136240844c9b0b0f5422f4d83854208fc1704d7f996219726bdcce707d135de3d285ea93bf27e44f5830713bd35c62fc854f0ace403a6b5c54f03aa1eac85282809ad306040c185bc9acf01d4872437187520bac19f914706e135961d682eb09f60cfa6b1c4fb0679357e1bb837d1abb11d46474d5980ee0eac3944d55828a42126a9c5d70c650fd67d9845d07ea12b421a4d4f85921c3438786e50f3a3e62034c03d00d11ee63dc87989a9b3eac2f54d498976136a6a1c5c11a6f43dc7ce40db808e036a699c71f0d2d34be29d856e9a53013c8204795814a04ec3ca86a1023d349608880689a3f05ac0f281d889db0ec427683389a2f3fac3874d0f8112083a686cfa30c61342625c84d88f831c7c3e04d058c9618a2681c4770c51037e32485f481b3037c00a80d899ff0bfc1f44cfb85ea0d1267bc25719eb167426d43338ab218a2194c32900320cca678c6490c5133be177832a99d3090c376825299cf1c6434b4ce5890211942504ce38a9631aa66dc7370ec2135c66cc59b07d1335e1e783f8850b0aa41424cd186420fe22a1c7ab0d8e150a666c2430556099a665c6890e121512368c6c70da1331e19084e499871bf47f590e2997f11f422e472f8d8e1cba65ec4c3004132ee240844e99731c643d18ff4996f1d14658c73907d5328e2e88ff4993f1e6c7fa4c9b8c9e18a264cc4c309820082649c3cf08b5323e1ea845c99170a7c3144c5388ce314a643d0fd0591321636c81f499030a2c3144c7d8bca18f263ac7090d1131ce306858d1fe90a1e3d58245214a0a1a637c245050d31ae03b807518a931a63ce877698cb43dc7fa4c6198b21d1262ec2870dfa31663ce8ff498ab12ec2a24c538782114231fc5e50c7d1c8e0288723210640cc84280090361313e03b83ad0e51312e00a819e988f11d422f4c45808a0222621c33902460182620c5cb034930fe015809f03960d3c03040398072022261ec3d508b530e605d8128986f158c1d3445788ae3e8260ac5e50c752e562de817b004213040d34b7587aa11c4248845a96db02d40944b6ba0fe1a623c8c1e50f2115ee2bd862896d300a40304505804a01fa27fc4ff0a0a16f25abc36100dd2d46178832a969b43a40ed4b4b8782112a59fc2d50c5119162f28645092a18f259dd11100fd1c2e38582c6965b119432e40fd820603f2583c5850b0618a257fc4ab02c12bf623d86288d6305ac0ec86b103312bde0aa86ad0cb529d617283369493055403f867b0d51291e178832e93a713bc2b6468f8d1e19f24e7c2450501271e12986e50e1a0b1a4c0cfcd0cb5207e10382050c51) (ReplayFast.packedGroup 6 0x162a7f8c5e70a2d201e2fd84bd0ba61e4c5a947318b8e074c1b191951fe244ac4a49195100e3fc41b181d30b8e44ac4aa8221043a3f6c1e0896f120a0914398851112d11cc62fd84bd0bae1cc27f8c94d232a201c4ac8221043a3f6c1b1906312d625dc4bc8ff10a3214444b84ff18772258c7f8901ca0c719248ab500ba1c6401487848078442087c31f458b83ba1be48ca900a8b13201c2c4858b0a8a418c22848078f562e843a08806a32b0df48c9c2fb05de13828abc21522e9402e0e983631692455a630c5d118c240723dfd00b0f7d464618d901ea31f3fd43cd86e50e6e411a8c6c71f094d462e85e85f099632e8432e859b196146262fd85c722561a545d0896d0f36163c7fa5187897e46028c2c42701b1460e7d8901ca303177c286517f8eee45f67f58258a2f7032c4205179897a2e828b7c0ed0825145628a879aa03b0f0480e4ff19fe243c28b6c021049e45ae1ec85bca2d344ac55a5167819620b28b2cfa318e9025629380949ac7358c48d511392ee22944798d6312e133c62e48cf0a1ef00640d24ff98c8618f42d186289a0b17246824c6f98de3fe434146f988ea1be464747318e62151a3dcc7b91fe9151e25e85670a8d41f66438f9ca0830674272500b8f3a43c2665cfeb04a91cc6398877698d317042e28ad296fb12fc1c984e08e9b032c41b46f9872e1be40ee8c3916fa1d325d0c5fb19952df61c98475076e13842d6916e8e9b077430d811903a60d8c32785850c86084c0c2904106c617145a48b7d225645e4482874d12dd2df62e29179121225e43a6c2a90e992d9e2fc86950f3643c25b2cc6920412d4e3cd85ea9693171446d912b11ad2c2e1f88db104b12b465668ad11537170c89546f9872e046423a860303a60d8c0ee821f07261be41db91130b4616b431482a103fa13942f088d115362d242e385e7161644ac5fd8bf516ca2c845fc8b5317652d262e38681161644ac5fa8b6516422fe45d9851f22d92c2e5b38bf718022ed4592852522d92a6e2e38b8b171e45945a446f983ba0e4c1cb811908ea180c0e983b72226168c2d68629054207f42728a9b0bc2173c2e285e70bca2c2c37c8b7d050e2424714890a8df324ac482896d12de23bc4b482a90a3e1be25bec54b12ee24bc4bc890911e614948b54b0b96fa2c2c143900b1c522d525becb7d17322e6c5a78b9d172e2c245a9c51f20f92c2e2a58ba1173e2e045858b530a4a43da54dc5c50bc22a6c2e788db11ae459c46e51139872180c88985cb0c5207f48b784e4a22745cc61c81fb0c0618a42d2821d204e444c8b45179923223e48b2891ca2ef053c41341fb83f645d61108586a2e7005409451718bba18f28b7c4bf204d45b615386f8a2d70aa437c5169842605dc0d251678a9631928b2c54b050d41068ab85c7129a17ec8208948a2af2b345688a9b0b864102895c5fb2083152c82050f7855e1be283ec5670eb1411e1f5859f04a90a1e2ff8286a08312ec6654c5d848a317281bcefd12f1402e5d08b9f1dfb17e4779c5d118c939be87b85f0952717442ea8a92953717fc2fd8a9a8a8717ec2a14e6b8bf217ec5774e298bf6319237cc5ff0df1384e28c9046805b02640164d839de63bf26b1c521201535560288d548f7707043dd40818a96455a017c02f0101352609f907c99e7152c81b4ced8762358a65dc465197533ae050912a8ecb0eb43b2476387521d8a0bec17d036d337e3278d8299bb152c6a44c7585561cca329c0970ca52086039860300ee33b47ed8ceb00ea337c10e8cdd044233cc2d985ab18e92016321904090071f442a4855d0ab21fe603880750fe61f3440187ee8da32014368807100ee15742ac87d10ff2068473747f98ab215743fc481d86f20ddc1e7881985de0fe2368c6d1100a01c403a87d10aba15640d087f91cd51b5e00c83768da31f4410e86d70da20dfc110837705ea17ec2a4807700ea14443f88819097a151240ac4fb0cbd201640287d0900f166c22848058da20dfc2ae808c8ff31fe40c8818b10091b5e368854900ee01c403a88070ab220840ca81f50dae1c5c1c7830b060e207420b88148fff01cc03a8c6e8ff31ffc0ca87f8990b321470981bf1e3532160dc81bb1c5131d627d85170fe1201e2ae880698d706540fa48198b8e31d2368c5590da2156c40b46d18ab61b42401cc6b032a32143be46d18aba152403880751006065440c81f50da231aa8b1c51d031a154c6845161803600540d24c4382ea06da32fcc430cbd457e0b881b4a2bb125c647515b808e03728aac46722a9455e1858d48a2ab11bc49b51539f32237a4eec30b06122772073d03b01cd4546082902ea29f22d445e830b116d45361e7845ca297131c010514988b212628a3c0bb01d9450e8a191471156064445e51478316063446b5143911a22840ca888ea283006406b513f8bce143289ec55109ad411e2e984b9208e17aa89dc2430cd544e62a88faca26713ec0d8512f88f60fe2524c46707820fa2016c02d1491437e0b490de9a6734cc253512d88b204aa258c5a70b46104a256c4ad0961448609a9120a24f067c27244b1896218a23edc155026a02943ed5123888e02b2890c0a11a51447e3218628a23704d488bc0a5215d443e09c8154a20f0d3c6d75101805a026403f50ff8966057a87cc02d0132033a87ac5b707f12cfe23d83cd07f1)))) (q (q (q (ReplayFast.packedGroup 6 0x14948e8512788de233c7fc893908de250c49f9127083e2502893c46f1276174481bc46f116a065425d89390c163eb429283bb1245075e14781d712a2234445b90371ff2252281bc363129a153c2fc85c70d121c24674894b0cba1cac8dc84bb032a41b426c856523aa40dc4a741d7851e44ac0eb893f12f223048938ff912d5449e2fc8555032a336618584558b8a1a5c32e87190e56336426d41d7851e3fe40eb43e5928225ec4b9854d23a50e162e289750ba631920fac94319d224f20ebc28f03ea44ac8eb85fb225618141b18385229e0a740eb838f12da341422a82b9052d075e2e285fb19621974395893b1286449c47384bb032a0f9412181d6a29f17ec2e28cb10d121c2434a87bd23720d8c8a7838f12de24644b68ce912d20ddc2ef82fb0a1a23bc2b286f8a29f17ec65886890e1246e41b189411276250c8368ce906ee159449e82fb23010e1665885c506c622d48a78384a3bb24ec47391db832a47661218252a3af17ec6588ce6a25722ac7fc88db1cd60d8c46788d7071f0c2c2a685c50d2e197489587170e560e3c0f58080a1d343a430651d38d121c2467451af853a3412893c5c50bf62d24823c6970e3218343769046a0c717143c55037a0de46025a4c54b169133de00f801919ed33a625e85670a7d2bbe2a7854d14591e2e18583858bf61e2a0fac28f06c6074c7fc8aef19d223444a6860b116e24d44a4819514461ddc3be872b0db233741c281f499d32bbc831846f128224fc1b181d3051e3fe4577846f1276288c3bb846f119e1e747f5846f116a06547cc4aef851e3fe4577894d03a60d8c54d8948950333a43064a619502154c2a88a6095032a042aa8bd69693153c2a68a5e95df0a3c8318ff903a60d8c5a48aef206e25aa577c36303a61714895906315dd2d261b18b489ff31b5c1bb801f19ef0bec1779126851f0a3c14f81dd235d0a3e1478463053e18147fc8cf6a39f24e449a846d128d24e6237846b127133de302829f051e118c6788cf72386474c4a78913053e24d44a8846d128e2b442d485cb0526252415291cf21e24756293889aa3a7181414f846319e211bc2358939128625044888ad10ba216a414982a51fea473e3d28713058e08ac8e04cf7851e0d8c0e98605053e118c67891cf129a253c49a846d128e2b442e589490976288c3bb872b19ee47461dd8924a39f181414f846319e211bc2358939127e250c4a08ad10ba2172c49d8a2318b331643bb428f853e162c14791c6a39b174c8bc4c01848630028e5c19113b146263b387690dda1c648c4825693b706444ed51c98456082a810c5192041463e2a6854b170940a6814918ea38f08ec1bb820f238b006404451c3847e470610591bf841e46ee0218088a36f175447b51898b3e0fba8b4c54d0a962f52838c54d0a962f627d5d13d1f5643c2673c5c50c1a1a5c34a8c650dda1c643cd85910ba217c47cc83e909a625ba658c54d0a9624ea657c56720d9300e18984e109ce0bec0ce802098030614129428f851e2ff62c58aeda3260dda575c4bf09c22b96177837695a319342388c8a8a870f74093845c88a70644684428f83a6162c14f83630a860a3c2294ab98616384a229c80508a62ae454d8ad118022f3c5fe84b90ba6146489c819113f92b4654d893f061615444bb88051536384c4b84ab9900a4624229cad115da171455c8a9b158a2bac18585511c250a3e32186050b9217748b88cf1051e114c8384ab995862b948b48ae28a87074c2c591b906c62ae42e38caf0a862a6c5e78c030aa217e434b871717ee30042118bb5060e0e225fbc5f9174317448bc45438b8e2f345fd8bf722d217e42a68bf51742150c25b858f0aca46048bc8bf8995f2ae40e9858b06c632c454d85c7206e108c194842701b243ec49f830b0aa232bc67350379536171c49f8551206e25da658cab903a6162c1b185c72312109c82e893b12d617ec658518995de25aa8bcc5c718c945a62a69178996315346584ce799ce0fc2577c93b0a9a462255cc1d30b160d8c7358ad10b8a2bbc2118ab9084e2b4446d85c522d244ac34b8ac320ba1c6418283f095df0d8c2c581d315da2b442e28e6b237246dc5728aef158a17442a88c64a36f46ec8db912b0aca12dc25e913f15c546f6293888ea37745a42a151b985ea0dda8dbcba122d3153454d8ac2957345a455c4aed95ce2a6c57651b592320c2448751b38782201a1cdc29f0c0a193c11f820b041e0e6c40f837d0b52007414cc12b053146c614f86052361469e11d91a70336082a8d8c397160e083a2c5c58b053e46be11d8397041d46b62fd84bb0a9646ae7e584d8a17b090c85e51a98a962d9a8d3c23b004202141074ff9857e3fe2836c5fb0976152c8364809953620228d2c4bf2347179c2de4c8b8c0a322a509c52b0a3e284a8d0c5151fe9206601080d71031467e00c837ca2e7106c06b4c5d8dfa174462c41fb854234120bbc3cf08f611740bb80b507260fe20bbc47b0c0617341e7845d03ba45cc08c837303a60d8c010818302ee35a466385cf03f6192462e8363233d07ee23d85cd0c0607ec3144c5da3422a6c4b68c5d120946864bb8c5d1211467e46d8a9b11ad46763218c7ca3370a9c83e5199855641f28cbc0c704a94456065825498ab44547fa4a238a963152398c52714451be62ec82ab0c65162e37c81dd0e62) (ReplayFast.packedGroup 6 0x28c65198a3687cf185c63e42918c0a17748b8837720de0be422e82910b790e3e011855b0ab215742a4838f12f225ac46d88c1127e17e40ca846f19b10e3e1b185fb1b7a0f9c237838f146141a66da83f09463008c2ac855d07ce11bc51885fb0b8a152432e8feb11de418e12183eda286094a1f3cdbd1462008c2ac855b127606542fd85c50a920f9c12c83ed0dda248c30683bb12710f9e065883107ce109c4a043e7927606544a185fb0ba20f9a6decdbd20d2008c2a4836320c541a65ca80229b7b008c6bdc55d0ab222f265ec19113292e562ad855d116928c651885fb00460d8c5ca81d7197933d623785fb071d32f62ad88ce972b156446b4a318046157445541d788de0e3a011c1d7004611d43bec57703dd1afe35f86288db311ac47646bf8bca4574145863c851f090c2ed85a083ef41a46ea41ef8c86181431f86390b5e168c640845c819f152c2a78a308153458c4d4402383ae11d42a1828f0c0a07bc65e85cb076e4364492891312a2253445b854f11a2172c1b9837f06c632bc0c2839309c2407c2db85b90b5a252c5ca8ce900461ddc3be889b1fd61afc38986d9045a148c0fb825904a6074416580a9013a016c0674cbd83ae0ee40f781d708ea0a3c4688cbd116e25240ca83b7124a172486c8913128e05842138833029e252444d81a10a523bc265ec1ef129a0a3c0f781d711a222dc2a789511292253c0ca84bb0ba23eb429283b7124932be27384e3064a32f25d8c19113112df65338caf14d111565f68525176107be0eb83b9051e075c22a84750a86172c86c85c506e618141b181ef122e247449088b108d617ec2a786890e1233a41ea8d7b123507be5be828f03ae115423a85430b960dcc302836303de33c467a8dbd0c1611ac4b183d50bc2323c213828d0e9a16f426184bf004245f44b04dbd8bf218140eb847519e20a3c2a183b70b9643642e2837306c60f542f08c8f051a109c2de80d902ca130c25f8021064a139c0c2803d1b7a22ec4b1874d0a9e43a26dec5f90b8a36f48a991af21f620f44b888a5029e449a8d7c5f90a9e1a246998709029e33a441d5153925e20bc2a783849b7b22cc412888d0196053c6de4cf58b8a23144b389790a9e11ac2fd842710820e160a78d3283df2df4147845506c60e140f7860b08d625944b185d11fea1e6c372877519d22584715818523b223b20f7c1ef0bf217141b189771186153c30686890dda1c2467489731c5606148ec88f483df17447fa87a50e261e6c37285f922f233d42a788f3055647640f782c699eb17447fa87a50e261e643778fa30f361b9446087cd117622b412182ab19ea46621c2c5c5118a259c4bd897908d617ec2a7860d0cba0e14376879d1c5606148a94b7d83ae115473588df07720a3c0eb88ab11b6153c2e2836311aa11ac344870919d22df446c517d864a33a42738777030a45f2893c5231d2935ee25f8e2b0bce13840bd8325004111560eb83b908a91e2e88588a68dd317146bd44558f16075c23a828f0dd2449c22a8475224e152c2fd85c523c246bc0ca91e50b92436448b846b0d121b541db91b519b947962e28363123e2594327846b23c741b42b2823d0b0d46be30288c3235e22c28f0c60511ba46bc4655127923243544b646e983ae0a3c374896b08ab236c4b18979118211ac2fc81950aa6115418483b7125d1ba60eb828f224e475c679819523be11ac4b388ed097617ec2e282430bb2476437486e30daa16841f08cdca3bf06542a585fb0b8a183434486ed0daa476466e8309076e23928eec0cb105d47561db893099e7152c2fd85c5117611ac34486d523aa33cc294888ca3af152c2fd85c511aa11ac34486d5076e23346798529111d449e2fd85c511ae257c4b787ef117a11ac2a7860d0f561c4c37686691f4623bc12185d90556406c67ac6f904ce0954163814f19cf15a405291208f17075c14791270f160ee48eb43e799ce3fd43cd87610dca096412983e719e9475e8eb896aa17b42f47ce51d792c625e4460846b0bf2154c67351d5876e22ca3c5d12703ae0a3c1dc878aa3a71e6c3b091d28f171e2c2a585fb19ce11ac4b388bb0ba206547fa879b0ec21b9466e83e704b11e2e2fd85c512be25bc45e846b0f15449e89388daa3a7450c26c512783ae0a3c89351d18cba1e747ce88c6a24f235c1dc88ab224e44ae23588d4a24f1714893818d111d449e8d68525076e23321f7c54b0cba3fac3ce873904b209542cf859307de134c2f550d58b92436282dd05b14711e2e2e8854f18c9075e147836303ae190c4028ff90f1624d445b894d129623a44a488d10a9a065425e91d90dd21b5438484d90a7e14642b2894f0bba18e281bc5db21a91e2e14781d7100a1e2c81b893f118225c44798a6112d60c2c0ca84b9048642a426d503786c6201481b8b49100a190c8959063097622d44738941032a090c2ee912704a544ae2fd85c5127625a44b6846f2255418e2379062a06f2d248a791d108de40dc2e9893ca3a32d242fd85c50cba418c7f591dd1169453e2fd893b12d223bc23785db22f11e2e2e28363119e236c46b846f0a9a1e2a834d0690dd1449e89386e8a25712f434485dd224f1c2431c85650a7d28ce5188a2d157228ca0ebc28f1ff20a3c0eb9127116e23444a48195126a11b44a38951129a182c895841f129d44ae25d85d11f5a)) (q (ReplayFast.packedGroup 6 0x31c1fc4095812a008c335c55d08e617340ee91b0812b157401184730b9a322c3218ad1079e17ec38d85c7012a41c44ed866b173619747f5872b2396337417f8b0d07f2090c7ec49db928211b44b2466ba0e2171c14f85fb06c619743d586951fd61bcc7d1870d13b625ec47a896d0fea31d424282430556176425d84830cd6095413382c9015603c40a88d2893b7171c2fd8c2918422cd454d83950556074c0c291c91f2d0dee6148ce91845025638d80230b9a157456880951466008c2fd855d08e617346458095231e190c5d085c70bf62e74587865d04863fac4ed8252812b157401184730b9a322c3218ad106f6182c3c185d114e612ec04a8ac9113d2c8605090de959311b44738a8185563e748cc8799093a3e8c3994a7392be11b449d437b86f632c45fb437b8aba008c23985cd1916190c2fd837b0b8e34dc47b4a679f3a2ce2519c91708da24423c3c4bb012a22623c1c96708da250a38dc0230b9a1574568858911ae0a7c2ae83631536074c8e3458991aa11b4467411f88e60f3c025804707f1008e08f80231299145e2ac8cf6872b171c540429785563e5a011c02314e6156c28b8a3314e6156c14b86050b120a741ca8d048b13318428b8a73052e047c0118fdb06fa0bec2c48575230116263248ab90cca171c1b185890aca1c6c8b882a50b8e17ec8368b8b14ce27e42a7822d1f2d1c6e8368bfb17162fd45908a67055635c22c4cc0b0b8e17ec1b18951077219945be854f0f561b1c674894a8a2f29cc2ad82970c9217246018c8a88a3159c674902d1aa50e6e2a6854b17990a5e011845508a2193c08f802306c629cc2ad87870b8e0ee414b8be917f22fc423291e2852f008c1cd837d003a0a7415c822102560a5a1cdc0230ab60e6c1dc8c0d053a17ec08f8fdb06c60e541be90d905f616a42d182b905260a540e9821d0232145c3c1871b0a9e16242328bf317da2d945f7439b8ab607741cd478794e61144606811f00462b246348ad315aa2b341dc8acb08ca0edc558852523511e0e5338a6f16ca29a238dcbe717c9114660384508ccb1c6c4a2458b8cca17aa228c02308a211562ac919488a3008c55c811f18c2008c2c5845117262e445c485d108a91d6e3ab90f088ab047c0118b8708ca152c2e38e2888a3152c1bc85c70bf611445f48c0517e2120423287ab1f4631d459344518976152c13c83630eb625141db845117e611542e88fad032227da228c54b0b8e17ec232906d1de6114238dc465128d11462e386970e361a54386865d1fd613a4632859108a2112c23f857088a31e1c892878320a216442c985d50896114412a907b078a0b225f5c54b1a9a40c23adc54b0b8e2f9c63e8bff17de1204232875b05562c8a5f3cbeb16ca2f9a2c5c023023e31841bc855b17ca2fec5fc8b8b17da1204232858b0ba2171c31a82ab1641162e2a7858b14cd31f62a585fb0ba614642f5879b0eea1a54674846517e5318608f88d096cb152c674851916c9306e1838faa982733a48168a309823154c34a47679f4e1d9a4c1c1950322260a606c643057631f208fcc07023d302e15f863e980f190c2f282bf0c7929ce011837894e33f2c818411f8046047c2ad8378823f008c55c811f0046301c5398a71146529ce011811f06c629cc4bc85f9180e17144b18959118225ac80e85531f61302606583ea94e7008c08f895908ce29ca603c46708d630221f7c30907d1047e011811f14662ae41b1837907de475c6798dbd23bd0fbe2fd85c512be25bc4aa88bd08d60fba08fc11f0c9217240118c8b06f2300e231858a823f008c55c811e871f230c1c7896c97fb25bc1c788c494f3012c1974a73804629c62c5837886f715342a58bda823f008c08f8a3306f6047a518c5670bae18c21bdc02306f635ec5fe437b804611ac2c5837b003e007417d8c0319dd1d061218793193d198e1858cda852306347d6411f99b2008c1b1811f052229c423385fb0b8a198c518854b0f561d0480e89648cc7119c6308a790cc629ea538ca730c1611ac6058a71180e17440ca84bb19e929ce4ad8a7314f3152c5fb4a7394e6198e2a78bf68523304414880cf0bf61714331918315bd198e63088d48523304406785fb0b8a3bcc56c411f86c6237c331897b078230342fd85c504f225bc2a5906d052219743d580c90f3a1d042258c53076604fc08f86a50d5e40842b84663981a17ec2e28c1b182629e42a581950cc536f6233846b12a533660118379004633642c58d7b88ce254a67acddd14053366235858a9823119c2358ad6981b119c2358c0c972b032c8144ab987720de2519ccf706f928c62fd85c518422a0c60883ef8a9e460a1c7c19523590a462fd85c507dd075e2d885b90a19008e0eb894d0522008c0eb85591292157445b81950a9212ec2ad8935146211b44a383bb124a0c1c26d87690dda0e3a518c5591292157445b81950bf6171c2a4865d1fd60e3e8ec88e8852323440ebc0230ab61564311861d0c2e15241c788050522075c4b5893f12ee2ae44b841d78046156c1c786230c2e187414881d71462156c2ac8363146625b467a8940946720142ad854906c628cc25d819519ea24f481b88e6946720142ad85590a92453a518c55d118635ec402855d0a922e541858e13117d075e31186170c3a156c14888050ab215742a48363146217ec46b81d7119d) (ReplayFast.packedGroup 6 0x173435f86430efa1e1c3c5c55d19151e1e4bb880512d6230449f8971032a12e428c85d322711df62ac8c8b1ff11afe04a8023049211cc2a186bf12ee258c4bc896b127e17e42e885510ef91afe57286be8efb11b48bc471b8ab2139a35fc3cf08e60fe48b98559023e139a34ecdd71a110f462a983d08cd72fdc2f6c96b0aa62302124c02308e6156c3be802308e60f3c04a866b07260fe406385ed085e25e446d896b118209244bb45ed804611cc04a8543079e11cc1c983f90512106c06b801704e206dc889453f8832008a17cc47b06fa007c00e801905f210c440c40958046106404a44db832a06444c6437b842e161a04ac09506f60de21f6cfeb20710f460ca839486f7008c04a837b07a20df21f3c1950322264a1f2c96508ca256a1e9cac108d22b5a1c7c527134d0dee23d8fb306fa0fe400e801922e50a6646a846511a50a262e6855b08f6436212bc5c118c909262e88195234107de2dd83d3053107d648a8465122d065e2e085ec81f304ac14d40cf86fa18f41449078812b033c46e80cf00460f3c23980950b9a43642ad85590aba15242fd85c7118625b40ca84bb082a276c32e80f9048623d207ccfeb0e56095c38d84da819f008c23980950b9a436407c85590b82033c0cb88d711be46f48d44197812a033c01185cd08e643642a481970ba21704714419788e6173486c80f90ab215744b785c117fa149c45440cf804611cc2e690d901f2156c2ac80cf11ae162425d83bb032e233446f85251835065e01184730b9a43642ad80cf0b1215641dd88d7097603e42ae8549158e28b455785d10a4a17ac3cd876109b206344ce40cf804611cc2e690d901f2156c2ac88030aba152413c8363019e0eec0fa85d103ee065c64f41f791de090c7fa879b0dca0fb20fac96f1286231449988f70976065429285d52271033e01184730b9a436407c855b0ab215742a48a730f0617443c3846d117606540674177818e375207cc2bb07cd033e5be8c9e812b008c1e784730a86025407c8177071e23742ac85fb0b9a0d8c2e381ef1916033c32183e483df15647fc417781f22374011847306e603e404a85430d3a05dc2e38321085e11cc2ac85fb06c6230c4b9854f097a1eac3638ce90a7e07d44bd417788e60dcc2a1869d123e0f3c239832107f2031c1b18177085e25cc25e860b0ab209240f7856503ee23d2124c42f12e6230c305897b0d7e304c386849d0f1505de239855906420f3c1fc83b90c16031c217836314fa05dc8bf8c23097a14fc0fa837a82ef062c50840f9812a008c239854306c603e40bb837304921a74239855906420f3c1fc80c7085e182c22e85cd15922b4435f879b1fea11462e884508d7f10bc372877504b21afc67488bf0316228a35fc8c5031622a2124c473064210bc1db860b0ab217341b188cd11b240243cd877519d21afc46f41f58aca07ba0bbc023079e11cc2a18a9b0ab23fe42ac84730b9a0d8c64580cf0c861e0c2e88c590f06182c0fa8ce908da258207cc0950bf6092407c81768d3b156414f81dd234d05de01183cf08e60c841fc80c70b8205dc8bc865d0b26332a0bbc023064210bc1db85c10cba1e74466900911b103e604a82490a9e03e40bb88b081f3153c01183cf08e609241db8095064210bc67d83f9018e15643e5817707722b2445f88b3117640243d1869d0836104c41280e1029e03e2568c6050c86320431e4ac98b5a173c6638ff5030a14523e5c54f02ee22aa217c559203d05de011847306e615642a1829f02ee469a124c0950ab210bc7fc802308e609242ac85cd06c6322c0678643123624842e98c5919d110be0118473049215642178ff90bf6156423985cd1916033c3218bf722f211462e98974885f15647fc802308e609242ac85cd06c6322c067864311b2237c22882ab118d09262ac85cd0a9a153c48888b51916033c321893d0492250c7fa85670f323e8c37c88e6849317442e98bde819f1564575409580460f3c2398543012a033c46e82490c1625b41c7836308e60f3c1dc88c3032a12ec217853f0f961dda217c4730ab615940f7897b12ca230c0ca891f16fa1c3420d883f029e406c47a438f9536276a124c095019e23742e38249085e0edc498838f0a52229a3e5cfeb0e562d92217c2490a96008c04a83cf08e6150c06788dd0b8e17ec54d894112ca247c46181950cba1cac66e8307126210bc6998303829e20fa124c96d019f02540678ac90c16008c3fc84730a862b441db827906c62e2c0cb879b204217c47fa85250ba224b44028932832f11cc1e787610dca1dd45be8a23031206540cb87cb1166443429286c920620bfc18183f90cae031c124825497170edc4958b8b1fea40242e88969100a25ba5c5c79b22861b948ec88ee96fb11cc1e78b7c964f062c5054ad1879e11cc54d8a730976182c20b8b2708da22ec49481950a4a2b4489c4b27916a248c0ca8b2696fb1d843728b6599ba1c6c12c4b278a4a3eb4568c59323152b2601183cf08e6150c56485cd08e6156c1db88cd11ae1afc46f852511ae12ec30591d321e12b2654d8588819f02540678b0f0b8217ec32e8feb0f3a2b445644b0f8a96153c45e46bf8c0a190c35f4ad1a0422fdc7cc8195210e20144624ac997ee45e47cc896f0ba6201484340cf812a033c2e085fb23a12a6e1bb801f003210b440c471b85fe))) (q (q (ReplayFast.packedGroup 6 0x36862ec8da10e652f86617855117c105fe0bf81b6a323050c88b518f87520bac19b512d817644b28c1c0ff02bd46060a180e8a2ff0d8425483bc9d0b03dc07a8e84a297452c386514d88e645328bec55d1fa52e6e1528b9aa2e7027c0305171832233728b5c2a7227545967fa9153a31a1e8a8a7c46d0d29452e37d913a815f02bc05283eaa2770914141512784960992892c1190e91447e18e90b2a23703cc0788e08a22b17fc12285a0a2271b942ff82450b421a54231877ca197092c15382649a13152c3b087751a1242ee613818503a6082a84ec55d0c9e08fc2c34dbd81e2446a6bdc6431af5309e2a58c269573180455c46659b7a1992818c54b2061331e2af8cc6805f026c017407d813201f26f8c4711be13f2e2b08fcaa12717e45bc50438b8e44ea5acc07716b10fd61ad83f48ef313ec3bc913280071ae4339805d000606c27fec073208530462e18c108f83127c3e08ffc8bc711a432e45798bc615e431d50198ae640643404cf599ea1a02643cc870bd5302e6058fc2a11712043995087807e01b255fc2250b0d16be2d785b101890f4e55f83d2a0f7130418b84e09703139c27184c106552dfe5bf8567170137ee07b80f11bf5141e28385bc90c70aa44314fcb8986066c2714ba39f962e8a6fec4c315dd0e0e1c1854483e707540f94df18922323a686cd0d1c0e37f46f8505f83aa3ec482f8540a0df091481b4efd884209da5bcc5ff0bf62de25b1c5550a9e2d8a2c9c5931ff91e262f3916a8e770aa477e438988d61cec1c485970f1134ce2aa846d1a6540e630d8586a06f0aa4141502d94922a92810d0cb00f5406e02584e097ff16e40bc8bfe9897006c625501185de00825b3c5c116cd3fee11f82129ff3193c11f820b1fef087c16f4ff3a11601ea373c6e704a52cf67fe87331679111637d8793088a0a0a634c5c718d13f662ec8ccc9f972dec1538b449f870aa41644efd96fa345c3414b559dfa2d524e0cabb217a2c624d7c2a915e10e162368384935b27044d689ae9c47388c70890931e2107360c581cc9f63062c3414a09940229245044fab880605ea7b3c5c1236531962e0845118c9022e022808a9e4f102c1ff85bc900f17044034e239e4e388a7a6cf671c6a06fc7a649c185560abc4e04bfd8ba22ff27d3c14f1f3311b42534b5596aa0abc5864f27838a06e470c4f239c5e3d940df8f489e2b147c4cd42878b8e0a1a59ec5d7167921ce15388729c473cdc8498e2284a309441784efd85560aa458040b9816e02e42de4e299c523cdc0e18e2297cb17145f242fd87ae0bf2779cdc721e1318663086f89cdf06b47f449c7854e271a714c1c1039638623dfc7bf218d384e2f3850e85f3065417c4ddd9e2a3c9c29d8f229b870aac1634da78616369a6dac26d0be92ec60ca8bb09b4f0c245d64d7b857e15dc31d4d718c9e0b7a6a6c0c715a107de0fb84d89a6f179c2de84c522950a462ea82909017012c40542918976152c14847b98ba21ee234dc69b09b133de0ca90bc99bb42a466e42918a4e0a42544c5530a962a2267ac6430ae64062679c6430c751a6e36a869a941b14642938a0c99df17f422a47418baa1d0266cc6431fe5332e1219114993f065464f4cbd849e1d3a64fccbd14713206065904698fb11ac06590e88ea71d4c2504c7398ea31867fd91d898b3156c6784c2789761502610c191184129c62fd8a70908b06344224c21a3b2375c6e14a778bfa17ec53b4c1b832a30668548dc2981b1a2425d8da69817345c12a4b49835a13f2530cb4914c1301e2e191ac97e7090c5f94c03819641a25ffc4e10096067a5fecff51f4a18ca5fdc5c11df92fd62cf87ca97e7032c6da8dbe97e340441954bef88da11ac55e4be98d2a1ef43184be78bf217ec61a4be588d6127c3aa87371f852f8e0658dbe97bf089489f4bcf84862b425d0c341227d2e6e23e863c973315647154aef8ab2138a39dc30507d20e24382c7050e7529ae2ea8a6a958b11f44024a6b997229223abc7571fe9297652e85550a9a29aa52ecbcf0a9e297251acaef158a28d229fc5fb0a7d2b2656486ed04a616642c98c64889b0f042264b918baa174c5914b8b848617541324b7d845a0b1a5b2cad705252cde2e08e6e958b15545624abf88da119455f4aeb852a2b5e126824f00412b462e38ff695931e946394ab98b96156488f4a9b86422b9253ec5d11f41298e2e58605049a130c2de4a11942215342a78a6494232a2c2aa8be2903320642a6854f14c52066544855517c11df61df859f0ef9200e2ac8cf08f97062c12947878abe46423bed19707f119ae0c2909c8a8705ec0cf453f8bf217f460c45158316476222ac5d522f10be687882499f5a1e6c2ce90ba83ef164c854402384922ae4124802306f1033e28a85f08047025446d8023049211ec2ad85cd0c0a07dc32186290c8618142f280ce83ef0254011824905f225dc01182490a86467c0fb809508aa19ac7d98979051211ec1fc80c70ba214fc8d086bf83222292335c09512c5150e2e38455012a008c12482f90a8630646138c310d7e2a2c2fe84650cba06547f591d91685150e4bb89630cd611944ac453f8ba2303c5cc84811fea2cdc8b2879888ab092422a41f783ee077c7cd4249804611cc12483cf0a860ee454d42498a7e092235fca8b0aa630c2124c09511b6008c04a824908e6) (ReplayFast.packedGroup 6 0x31e42808e5b076213a40398e59069a057432c45018a02141a8b9c1bf22e506ce08090a081cf097c07381b2a2b340cc8af47ad838639621afc34706be39643d68e50a25b387c72649d3881238fa3d4c39323711e061ab8cfa8d77028404f8e43243637820dac09f2369040e08180668013087c11182191c92391c7258171001206c404f86bd0d76274c29d87a91ca900361a3834f068a0bb4728400989de089c72d40078282013c12f8007210a418485c800d0369001e00380090f013f1627483470682394c02991589d7b085c10c8e471c9e05c412f81b520761dca692d2211cb508be1d6822e9a2f0794119433d867a0d3472c4ced826e1ca23c2c07521091de607f8e4c8dbb13cc72c4571802a349212dc1e504b50ce6082821084c301d436e403d807a0d1c0ab403d807a028472182611c9900f61d884fb0d9e0ce43c285710dbe08ac8d48237055a393c75e877905d6087c01e8e548d9f070472c433989f60ec484190b9067200448994115822a393201ece4b007a378404f881506963944114c39315c900f67258e490aca06ac01e8e5904520ec43678e5719da3f147214ced814204e490e46cf8d9e3f1468b8e428d9f05c427981c103621af4392807507621b3c8968e550142390c2558ced068e0d24911c3bd07263942910c3b10766394c90fc4011cad487627781c1225a01d43dd512d8ee23af60b887bb843e39223d4c4ef0382087c7248171211e1eec82981e50cda39148dc83931ca230fc3d48de09cc338fc2088e569a2f04d40998e41225a38fa0aece4d1a2e390c22080ff0176390409e815d1c9d345e0998e41173b041c8a340fd9cb206f472280fd1c99040e0818e4c96fb13ec17283b1067d2d3e5be8d170f952c262a9855114c92bee59c8b9d054e2dca43bc87716120abc5a7487785560aa457d4407880e0ff42de487390c621cc43b486390c621aa5d1cb551745397672e81eb03ca398272ece5d03ce3af2443d211110d209641288b7019622aa90dc11116ad13b617284eca4331a4488b521792564856293889681bb012406e5213876e0cba8f6c34f1b2d3c8e02291ec839307247928f49037638ba0e4c1c9038606f470841c99e22072470c4e299076252c06588d890cb38a4791486390c6219284cc6491b69360e6c190991c1148468bd88de9ddb2ffc0d04ead9c3e382a701cead104538067018eed03863802701c1c9037a380a65bc3c1196e112a57cc2a905562be2907c46b11353ab644f814f11293a9e32485e11d4717d4710c42704d9387e08a8b5682c712a408982d702c537b67568ded1bee06fc7534e17818204a26f6cea3038237b2705ce1f1c2e388470549af855626ba906c9991306275270bce1f038e07240de8e16a3a3154452851a3822a01ba86bc03f00d5069e197801f034d426e1e691a2a0db17047cb4fef9f3a3fbc7ca4ea38386072c7514f0f83d6079c74d46b78b8641b2296c0250a5a474435b86769cfb3bfc07a8ed4981709146054e218386072c0e48f0e9c1f420c8c74de78dca47626f2d0d71cf9378e6f28e0f1bc607946f34e0f83ce07ac7074e0ba136382a706c10701d9037e2ef80de9bcb379470681ed1c4132be2af8caea417157c2704cf18aba33c287ac47b064243d46634c218a963082904c90308d623fa903c94f08d62592902c60b23c3149c8f0520388d62522900c90108ce23fa8ffc90108ca240a575c021024e2baa820c561064e41028fec4c30336331a8a5c2a922963f0a888d1110ca547ee2a881f69aef17546bb91d8964f268c56d818d145d136e26d8b2714f547e62ce8252a3ef048c8c751e58aa647928fac12300c547ce1d08c44a3e3050488b51ef8046116a538c54b14e1321e2ea8c86a3db172c2e68796a3d7253c06588dc8a1f15d428751e98aea161a879c1911de52d262ed8b4886f708941bd41cda1e607328e4c2a71f2a0b1c0e991c8a3cf2db46234fc18aca3f028f2c19503ed336e66d8b52a3c7100428851e1832207da893c56109c5406632185592031362615785d50a423c4c6c490f09e7b11d422d4f13835a449a70fcf131c3e3852789cf13037e06ec78e4f139e26071479e42f98ba2154c17c51df8b9a180c23986289fe71204863407b9fe60bbc03d51d7855e092c14051d38abe139a7b8cf7109e63cfa40ac3b11029474604b8060a197176c0d690ca9ecb47447928f6503723d228e8d1d1038e06f479b51d19e32070478851cb942e26a40ca8992a38f062c0c68ae6a37b46f4548818b148546f60c8818d144d150e01e8542a36b00a48da4003837e000a8dac1c500b946ce012805ea3630d8c22d4e85802a46c26fdc24b050537be7428dfb1bdd0c5e0258021062e069a8d8c01d0659094600f801d04a146be2b084e0a35b258441d814f123546a639183390017002c0088770a34f07246f650c99242259c0a78840a15f0ecc24f4981809e014413442c58aba0b12365c2690d96013c4c0424988e645720fbc2490b1e07da124c2490bd53b3e04f8eb700c11d062e38740834f012c0d3431f8682179c25f842f17320c7c86485129ccf13141a185128c63174c2b386308d9709941348141215d129e39b8755094d09ee76781eb1ccd05ce13d81730d96443285dc4bb0daa1c2485d84d89ae30a8411f8d70a33f012c8084c0d8b8630328cbc55d21b1465627d84ef1ef9)) (q (ReplayFast.packedGroup 6 0x360d7800d09de040a006d12d1bc2030c10d8e5b225a003410b8e470a22085472480bf043201d48478e4f217210049108d551cad00360d7821b1cb644b46f082151c9202fc84790530cda003472983b1018900368968de1001a44b46f080610056039e7de8e50818b0d3432f40c3838606ba05fcde1013a390c05f8779000603b205fc09d1c861aec7258e3f1c9a0b6405f80ef214102fe35d8e4b042e391c10c8e4f0386086c72d84ef0122039a01ec21d1c9219d4370866d0e4e013410b82250446392c72d8e4f0d76072c1d68c4f046e0ab4697400b82723562001c01d0006394c01e8e4100160ebc1d48e571caa016622c837c8017030c72380031ca6016471f800b018a02fc72d84fb000e393c10c821f1c963924367908f0d7a1c946b28b7d1caa3ecc72840c58186391c0018e5300b238fc05180910d76392c07f821b042a03a472d8e490d3213ec8ac40bf8186391c02c8e3f0146089c1108e4f1c92050412f8c168017030c723800b1cae00f472080591c7e028c22c8e5500ee02fc0628e5b044e393c0a081e8818b02fc01e8e410016395c22c8e55086e030c72380031ca6016471f84fb000e0dc4727853b0f7502fe0058e5700b238fc05180910d76392c07f821b042a03a472d8e490d26451405f40c38186390c90d8de102ba13a402c8e3f009e085c72586bb043a392403a82231c9e0504842908300060cf472940c382ba08747248075042e392c35d80591c7e013c1118e4f0282421483380a3002a34a407280ef1bc23f1403640bf807a39040018e53086e11643b18e548017002c7238059000611f401e8e410186006c35981b68017002c72580031ca602fc72d84fb00b238fc051821504323924727825f024a460205fc00b0436392a005c0591c7e050c0018e53009e028c00a86bb017e37840058e5b018a34a434580ef0e4a0d7c03640c580ea0884724400b8d76016471f81430006394c27d86cf001502fe35d80591c7e050c0018e53037e1b74005c72300160cfa01ec0bf007a040a05fce4b0d7600f472d80c51c8e016471f813b0006394c051801d044e08847278e4904be09fc05f865901f900f60628e4700b238fc09d80730006394c27d83b10362392c35d803d022a378412f83551c9d06c60018e53018a391c27d80591c7e085475e8e48822b000c08a8e52818b03140ae4115876203f602c8e3f00e604ec0519060818b01640018119044a16bc0eb850d0b6e0312001c0591c7e0adc07e8e4700b238fc001825f1c9e06c427482b3022a37841aac219043e392c72486bb037e098207ec1151bc20acc00180591c7e013c10b821d1cb2392c72482230d76072c727814101fa359c15386e1046d04560d88341002a045403642b38006016471f92211cb60894723825f044e393a07fc05901fe38fa0d8c01d06ae0d1207fc2191c9e085c12f8e468007005407f800300d63782001c1b11c96007407f83d9068a016471f80a30802395c0a180e91f9a000c07780f521fe390a001c6bb09d2016471f8c7918ee000c72385010a12030472d8e4107663ff207fc2b31f9a19cc1ac8de10362392c1aa80ff1ca10ace02c8e3f05660ade0a1921e8567016471f80a301d106c602c8e3f0146007410b8219042a391c7278e4906ae0d142748dd1024b40ec8af40fd81fa392c09281af842e391a092c0591c7e097c0b880fd1c96050403a804f01461dfc3648703210a076c15b85690207086c72d40fd81fa390406180c118f231dc0818e470a020572081c0591c7e0504051817104be1dfc3648703221a0acc11686850d723f346e840fd80b238fc0a080a301fa049421b85030146016471f814101fa049403a84370206391c12f817120c21dcc1b38b4c8207016471f8141009e040c6b386af044a396c0ae84e91fb6395429d856c82bb006c0db4103844a396c1d6850281fb016471f814100ea013c82b82e7017e03f472340ff987e396207ec2251a4902fe35281f90d9a1a8485c817104be1dac0d7822d0d0d0166051801d0176390403991a900b2396c10d8227044208947258e4f1c92391c35d827f00a202fc72984111cae357c72a8d490756412a05fc0591cb6089472380bf044239240b880150436392c07e86dd036103f60df81031bc102fe02c8e5b044a391c02880bb1c82089c72782211c9209fc10d8e4b0d7646a403980a3003a1ad485c90510cb2421202cc0bf1c96085410b8e491c8e057435a805909d2423c07e87ad1bc101660ae86b5017e392c10b8e4700a202ec72082191c9e0854724827f02e202f414d91a900e6141c88c850b1ca613ec89980fd1c9a378404e80591c8603fc438450b817e392c10b8e470176390410c8e4f042a392413f80bd053615947ef863f1cae396431784ef16ed057605d8e41017e392c10c8e4f042a392413f82171c8e05c48d480a3003a424482881db024a14ec28540bf817e02f400d8c7918ee40cc723815d1ca614040db415da066391c35d908d1bc2439405d8e41017a02fc00d815d036d43960e58e58a11b005408150338d9e1aec2028e57076640ca01ec6bb09f6437c01e8e44a06746a402880bb1c8201cc842908321ca40cc2048e5309f6423489951a98176390409f84051cad196609283a90a1710dc1be8e548a0f02f405d83b30762395c7ef8e528a073f6c72a45018a06142c2de415d98ee) (q (ReplayFast.packedGroup 6 0x19ec03e91f31cf52e0e0368d0c96b30b041388eff001208446864ae5905e243c0a78928870f2d342a6829f15ca109c06c88db21f60e1c5ac86eb21c624225acc54d0c161c641f8894c870f189c31086130c36189417f838716b2139a572cb83169a15341bf83d5053e189c3128ae517663034273818509c213041bb856d08b6125c4bc4c0d8a9a2422572cc0d06fe0f5414f86271fce2b945644c0d97062ecc5a6854d06b61c6c0c290bd11e5300635e8586976715344bb4b838a9a236a5bec2a90f712dde59e902696b3207c0014b4d8aa215344b54b478542178430d8ea2967b101461c8c8e95f7430c4b7487790ee2bea598c119197d2cae1ea8497049217944318c392372104a54ecfa115392b26094845e955f03040974a13855e1cca331c5510cc513f62eb84fc93cb053c3b542fb85f6357a1f7c46b07dd277e2338cb693bb173484d41f38a9e07ca4e9c52721e5273e1d490be92af0d5c35c433d8c9e0cf20f4c5e703d121c604b91b2858b08fc162486d8bce399a3bfc55d0efd218e2398c9285630d8415844458bfe11121c4c5c5071120562ae8ff89003401c59e47bb8aba44123d7c54b18311eb62e38ac88f23153c60d47818aa631aa117c051045d1dfe1508ffa889b119c22647798a4a284a244c489222d1dce023900289db0d24276476f88da0c2c66d476b9f8643f465147658f361bec6fd47638bb63c4a3adc4810f8114362ae823f0a1a3fea3a9c5df230e089484041cf8a4206b40e7472783be3f52331c46f0cc51c8e2b18c8a8e2b12e45a447038b9642b2130c5cd04c11b76190842e8daf047c3d9413b8542193c09d41a78096069a34fce7d1c5913f625e856709f904de09c81370d3d1b3e2e185c517651af611082088d7701d482446b989660ef2280c5011cba397a35ac41914a51ace77a8ec501ea3862357cf3504fe3cfa352c5c51afd1a1e2ea81968d0b064431f465f8bfe092c3c9449d8d3e127483940fd939e40dc07e8d1e8c7f171c344860d0daa1bb431f46598aa606543b086e50c7f47e426c45af85522fec65187b90f4a12742d74619855216543dc45af8e263f0a2bdcda10f7a1f0c37286fb0e2615ec871459588fa12746478119229515fe2ec82ab0486171c2fc86950c1a18d456886f10e1a1c042408ccd0af73f0c05690368adf171c63e456d9b8e328a2a0c46b22f114ee23585c7190114360d081a50aba4472285ce2104dd127e236849e8a1315fc2bd45078196244a281c68304b2032c47f44c589061d6a18dc31b23a512ae25584c513e1140603c8e5d1d7607b476444fb955e0c2c55844c593be12ac18289e0895727744ef43718f5e18f2030c0610cda414c342835f86be2d741558b4686bf0a9c1578b82817f0d2c05f43598a8236ac14043558442089c14943538a4a17c219ec2a10aba477a19dcb6d1b090c8e0208088856f179467942b389021d4a158c10b0e7d0ab62ad864d1f5109863268d0284bf152c60642338b8e3e5a118c30b22e107c6191912e83b716547d641b18baa2cac0ed81b10f1d07a626283430a1906c60d881db8ba2175459841b18ba615cc4ab41af803a45020aec945027b032c4694007800e39e473881e51ced04ee11f82dc824b07c41da8252822b158427241039f92145207fc0a1204903f6118812081d307548eb40e798022e62062c6190c2e021c1d3403d81de0364686400d81424212004c86310e60aac157886c800f001c7ab81eb1e39001e0f681e71e2d00161cb86d7011d000e01e80051ca600340018e47225a37840df86bb009a001c72c82211c9201d4004908504c219c42748c3f01cd002600380051ca6089c06240079cb2001c72a80771cb60014729803d001a000c723912d1bc206fc35d804d09de002472780c516b2313c3b782ab0db608da062ce4f028205147304007800a394c3c084e900060014729800d1cb60314727803d1c8e1aec00389d2818b0014729803d225a378400680031c8e06fc0048e58807b001472992211cb600f472b83ab1caa030e1ab857519f500f600284011ca50016002912d1bc2003435d80031c8e06fc36e80c51cb100161d483af1caa395c8968de1000a0d1c1a584a92445001600680031c8e44b46f081bf0d76205472d8e59044213cc724908f0d7a414c392866d067600148b94011809a2002001c00d225a378401e90e5044a396c10e8e490446393c00183470d7644b46f080c3002219b436d806519d608dc0778e4305864282008c0750d7644b46f0804d1a261c54393872919da15bc0a2813d1c8618ac1588e571c8212ac24c81db229210dc00887651ca9030e1128e5b0446393c8968de10d760ec41d98e531cae0d4c72c8e51187e19d43708ceb046e390c1618afe800744b46f086bb068e01d402680030a7639541148e510056018433686750dc233ac7268e43088238fc0a087290762394c1db91b8807b087472482251cb6003435d912d1bc239640e5803d1c8a1e4468b853b0dbe39543388229187e394201ec00d1cb244b46f081cb0446393c10e8e490d76000c0ba803d233e39441a78c3f0cea030c370823719d608cc1618e4303aa270c57f8022818744b46f081cb045239441a789e4807b05d4006912d1bc2072c10e8e49044a396c0018e550a7600f461f8e51009600841768e53069a2792006ce4b001a396205fd1f700c1) (ReplayFast.packedGroup 6 0x232c15485c509120bcc7cb86970de21ef40a78719118e092c63a85d904ce120c057912081fb106421b84270b8e17fc07e89351226251c1c2883281fb09142e385ff1272372c3d5860d15a2129c7d190a50e26032471480cb22f6175c41682a90c6a18cc8848fc30272159c07e403180120f5414f82a10c4e186c3128419084e107c8498031040a082422f84a707d611ac4b3874d0ea2438c37186e51f464294386906f22120464115845d08fa439c31b44a7848a17146e5860d15a2061438980cb22f638ac416905d1f860644701445f89121c3441388df11aa117c46544898b8a44ac34a420991a2171c104860d0e26254448989471066117e1548ffe84130fac1228951128e20cc3a8814f0dce0614715889b03222522102c8ff241223242e280a3208d00c630d8419084e0a8414f8009084617843138b3d083e1894813847d006236141b1823b0b0e0e5c2b2822104120614849845f040a132222fd0930a76132422f84890a06372c0658be50dc61d4425389608ea30fac15492088a77236c60988d8894f3e8c6a9420591be254429d896680631784313829f167a108c81383d50c42184c2538e170b7a00c410283a123a51a7e74a8de903963a32018c4590c4e30dc26f861b0c4a00c22bdce9522363ae2264c83b107a304c42044a79c2e13240944491848a06443d74489929a304c4a5445f9212304c48343eb922611ac48b43879266243c4988ae50ed623ea100c23b0b0d026e5c68567171d024e6118c25146230a2016cc5d20dd002630d81fd00120a7c150809b040200b403ec2a7225100b60f182a1053e01f4004809b070e091410082c10c4e2cf421b83eb028e117c24d8df116ea124420f8421023209c406c913b035e3b547ba8eaf0dfa221c09a8489005a1e740498e7b1946129c1cb8b1e88bf002422f8947001208041f5845f12a20a8414f809b029e20cc4748427065a253a22fc3eb070e0a8414f80090136182c21b845f2192109c122897b11ee40a46ca8f9d015a1d9222fc3eb070e0804150829f0012026c1ea84370c4e117c0a78151029615ec89d811908ba11f40308829084e1ee447a457b83c60a8414f800901360e1c12282010dfa1e742538829084e328c47a44a78df61c3437e86f31fd647647ec8fe904aa0b1c88b81b916d5117e122843711da018423e8139191e04648b586fd0e023fac37987c304aa3f6437c80f1076612221f5c2a1053e002404d83870402182c1ea84370c4e0b2438687110df61c7c89d81191be2117423e84a112ce01844764387918e0a8414f800901360e1c19688de870f0e1c1ccc42711b90e1e1c3841f11b90e1e15081650012036410082a1053e026c1608627167a0a9c413826d035d0cb62ec82af0c4e1ee47fa847d0f36323c37d912484030a8414f800901360f5431382010542238c196841f070d0cb63138009065a0a8414f809b05822cf40b2892105420abc06c826d035e20b2196c427065a0e1e150891e865b0a8414f80090136189c1ea820191c617547fa879b0f32248437d8fa3055e1d2459887328137189c59e88f90c160804464860b065a109c47f809b20520e1c5bd409b91c2026c4844387870e090c2ec8fa112150e1e57a902916010cb616080d902ca028c1968b0316de43246ea83870dd50cb6051882b0c160cb474882ab15f22bd41c386eb04aa167c25383ea870f182c8c6432d829e240a100c2c1083e10841388201151a2bd45808263814640a2100c8c901b2090c0518e871d5e098c1558a9d16f5028e47f80cb1055026e121890d0fb2240c48587d7055636545fe87b92332050c6de856902a24192030c2a7049615ec63a400988320022018c23b18010026150826f053e0a8430d81fd058200c420b8627001201840778415167a059434f873f035d018643b854b11b6026c4bc88a513a62422004c06100fa00c420d800881372d5461a40098c4e0a8414f861b03fa0804160800901361d4478f832d1dfe028c81e8ed4865b05945b68df08147105c39f8e2d03c60274196866d0cde1a4433d80e50ca6028c73d808501ad0cb60da91351ec2085c79f409b87be0f548978415167a0e640b2809a84030f7c1ea91e708be2dd4897841b187205941088d0d0742026a0fec4970bca0dc20d7ceaf1dfe03c476a409b858200247578eff1daa39ec05290f880c3105c20c803100fa0f5414f82a10c4e2cac20a841b02ca01841fc80c71282026c0d790c9175e2b1c2928f0b09aa033a0d7cca30f361b9447e90e315422b044f2885c813722045c28b6117b627945ea4061854200c4313829f00c2105420d816500fa106459e8b2b07ee0bbc196803f04ee343442e8881110a220c43789d3109101861ea833b15923a141fc4031854201f40188321053e1064595806108fa250c4a087b912220aa41558af280c3218c54d80318c4e105c14f841907aa0fe420a841b167a06bc1508165053e189c31086130c36189427384e1103e08040fe85ad097e09dc39f9027068a125c1608c4310ca380c7808e691df63be47818e071dfe3bd4018834b0136018203ec3d5053e189c312837f169a0e1c83d841b00fa0fe41bb833a80fb2d341c38627053e10641bf8b2b054201f41fb8415167a05945ac407d87ee0c9c313829f0832105c5958b3d028e0a7c15081e3058209c40368d0d00123b547578dbd0d26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc40688009079a247406385d503ea17fc12b854b0a9a244c48c8cd11221034612585d503c60a9c0d88f9d20fa36543cd87990f4a03c405281351b7a1bec3a186ef0e261a4c34c90671f2a37ec13282c721221a3437086ab00ea02b40b880a1224207640aa836708ca112c1e0825b217a03420d8c2a704963e7483e8d950f361e940788139014a36f437d871320ce3e546fd82c70d5601d405680a1224211fc0aa414d8d2236f209ec5211e2904a68f986bc823b0b2487e90f08147028c270411ba4222542057c3bb02ad028e64c819d09cd020e03e827c80631084018407d80fa248415788e280c3025c6d640318936002414f81e3083e107420a8c69006201843158083023617447fa80af0f361e9441a883310561f1c3e2882f02521bec39b8713029229240668245055215b43b59109023a0c0405080a28237256c07e894f0292242a057c5d11fea1e6c3728503015e480413188fe815f17447fa879b0df61b9412282a921c600b43b58b7d0502032c0ae811b029a121c21d816b0fc611145fb85330d75020e46988dd11a223342e88ff50f361cdc52483050772233a030c031082a107420f8009053e186c03088d311be237446888c9119a179424a863d010617bc2e9880511b1020e4138083054a1e9438982c901e236744634061883e1074018841500120a7c30d80af12a223fc4a788330bca125431e8245054a04f40308ff50f4a1c4c16480f11b2a23a2030c5d300c104f66ef85d3100a252a057c49b015e256c41a8901036204f46ef40af88ce02bc131890a815f052405780fc8293425c6df40af848a119c24d902922f6033406580c90bca125431e87c70f8a20bc15280830f361e9437287370e26094c52482c9058e0c0405086fb01470a0c140811b02d62bda041d00900c320147144031882a107c00482a1122a244c48f88cb105a119c5ca4009853e0a8401880af0012105403080831242247c47c88cb105a09142838a7c8107108400440618012108414f84151be2046424d80af086e01840a481290106028c065802d12a10526030800908420a7c6f88119093602bc21b812903fa020e46f88c90fa21f3c1548b7d0ed62ff41d98149029a020a0fec29f015e00246f8811900c2129c53e802d035f090c47041299082209c016882a80c300c414f8009082a108420e8df1054202bc030897a81fb47ac41f406181b20b041388b55107e3abc61c8ed5035e03cc09485711c590026150829f0062002407e85e703fa018411985f9065a0c0c10285af11c2241c1558455093a147c20b88fa860708cc150829f001200c4030830311f10cb611982a1053e0024018806112060cb44764233815e259c15080af12420a8414f8437001200c405780fd0b9e0184119807d121908ce46f8921121a23dc2ff824508aa377c119907d015a3652030c0af12f6259431388dd123e10dc030890b072a23d20fec0fd0bce173c01882a1053e00241c280af03fa189c22f8387240e247c485857f11e90e1e2fc838708d631921c3c8ff122618645fb4385853e240c07e829f0062002405785cf0bce07f44b2896111da362444f41fd92ce25ec5bc88df0a82254207ec03105420a7c057800907aa189c07e845d08fa07f41c2897b18d202bc31288df12ce243449089510bfe11ac2a086951b962cdc8e685910f7a06144ba86e91c5612221c2c1fd0c4e0f5407e845d08fa00c4150829f015e00241c3841b082e43242e083d512ce237c4868921108224cc2ff8385128625e425280c707f2433c17f896f0a4a434a252d0e3094a1baa253c90d11ee121612285d51f410e1e057897a83fb03f401882a103fa0e1c48f406180c2242a1c3c62707aa0a7c018845d08fa242c21b806191ba018447a41fd83fa0a8414f88f903fa0a84181c32d11c507f631383d501fa117423e829f03fa0c0c5be8a98860707f414f80090b5e23220fec627053e07f4181861915022382181c62707aa03f422e847d16fa0a7c48141fd80122fda07ec29f001204640fe847d16da0c0c2e084850bf20e1c34a87bd218e159407e438780620a8414f80af0c4e0e1c46a8903122e430c881906e870f17441ea846d094e24441f5841b082e0fe4867838705fe24642928beb1239129e23584a7119223444f2841b104d129e23685d107aa186490488fd0836105c1fc90cf070e0bfc482852517d62422242c3030c42184c1ea829f1c2e16f425b8b6d015e002431384850f06259c2358951082e0fe4867893305fe25bc29290d0890b0a7c057890d054202bc49080af090a237a244c4d315f512162ff8009015e0c0c2e087ab214a046403e913a860700c4057897b053e07f423e811900620a8400484850836242c48f88dd22960c0c4b244858bf231a490386950f561ef4852890b123e0aa42c9903688bf237410288de872b16542bf4233846617547fa879b0df60e54486916b12410e563a48a8111f108ce47088f7005a238a104c2a71bf5081646485af119507f61ea8627053e30e420986210c26385c1ab902709fe03f630d8625040102be30d81fc8063186c2f0841f0062125c1b84031853e00c400482a1015e2324150829f001200c405784190b8e482448688f90fb2240c2fc87ab1f461bbc470824318ea0e541558fe91126120c242823305e606b459040af8c4a17fc20c80fd0b12237c46a87d111a2) (ReplayFast.packedGroup 6 0x285c28d8a1c8877174c2ea89b883af16e42d88513044a075a1fac51d1f250fce2e5860514c645b21f7c5cd01720fcc3b943dd898605d427143db8aee0af415b4399a406257a170c4db164d04c630a862105c103e607c8130872b0a7c149438f8b8617145fc438780ea01c403b8e74870b3e6c1fc437186e23b641d58eda86e30ebc1d48ede86a70f741ed8020865b010c0d2431388da227a181c5f90bfe2dea041c09f03963adc61f407d810601f448642a98b9a2bf214cc29d05250a0e7ce8fa50df10a06011886284e309c44538519114509c628e852712e5098e64f89ab04b706340c88a38846711bc4924205929e11bc4a041fd9e1e000a0b8c2c102bb2b5c3a74151804e027407b805c82930d2c53a802b23e9028e2b080a31f960c4a068ca891506153c6174031832242dc28e869c80130a7c31381e3001200c4016815d02e203445a383e512ca242c4b985ff048a05244a781fd040a031c87186e30dca1bbc852870d0466053c0a888f50bb60a9c104826721960b1c5b5820c8467031c87186e50e1a1bac38f896507ca186c60582c912f60a942f2863d08fa128a102c20512da152c4bb4205883620fc0a7890b219e25047cc88f50eba0a9c3898ffe83fb25942e386970e3e07f44b68ad1018e106c867883f1f4e25020fec5c70cba1cac4b98d4d09720f3420b83f912620bfc7df4149968e0a7c016890b0bfe00c40ae897300120f940b8814903fa25b4453851d0d0907f60a48b47053e00b448585ff006200241f2817103fa06146e54149968e00b40b8829f121603440ae8973040a061445386830dc61bbc0a44205968e00b4102896d03fb07f438c802d168e00244ad862514920bfc273420583fa1c640048b47005a256c1e0803112ca15441f791d5128107f637a8b47053e00b448580d102ba25cc4538149a19623d2068c00905422454150802d0292034448f4149805a0a8448f82a1053e05c447c842722ce05220facdb11b7d071e153870b219505c65a38170835f170c5384171805a23720aec00902e200b44ad815d084e20d20aec00902e22274016895b0846249c15089150062254c469829f12020914077814f00b605940ae895503221b9c15388ea82bb03bc21186251c56106406c806902ba37a20b8c2a1053e00c401681af038e11940b8816503ea242c47a883f04e20a9c0a78fff1dfe1c44160871f158a12820fac61b054206bc2f38db4838f240c46a8965106e10644a380cb029106be018802d035e109c4b241af805a0e64150829f005a05c43128427114e09bc67a890b11ea0a9c160897b1eee120463981c7214505c648f842711c6232c4168bf301a31064489402d81a200b40b890e30dda1e940d784851f3e22420d7c0d102e200b424281af082e23920ecc8e70aa223ba0d7c02d01a200240188665205205c424288e8805f00bc835908882e30a7c068802d02e21e6c37281af04a905c67ce88e0827b26bc5ae40d18012234c01888d5053e232415088cb053200b42f4825b11be17940b88165104e09dc0a7813d01a105c600488d3005a231c7ce879b0e6e36fc20d88d0827b3a3c20b80d881a3081431280d1203204f455b852b134d034667a80d10a3214844d240d1871e2b8a016c02d01a2231a016c0d1054200b447141158ba614842f5402d805a105c068811511d105be3aa870d029e07f47ff4115805a03440658425105100b60b88245001207d411980c902de04543b58b7d090600b412d814b02a201cc09087e720950456499895d078207644b781150a5622a208ac3c10be2462c3cd81850e6e292417f8115097e25e4403897483b3149433383ee82df002406888eb0466033406480090062076420d866502e209142ff80d10782098c2f8918b166e1e6c0c286fb0e6e1ffc52482ff09aa0a04180830502de23c447784bf022905be2f881850f3617040f185d3100e1e4c25b816f022a1fb432b8556850324ac08a892f097e201c49642638c4a098c67a827d925a148444b42638a3e14ac3128cf51145096e2408b7c8467076420d80d111d108162f887a30e3e186c83981fd973612820fac1d9083600c44a3803103b2106c49480090cca05c412285ff12a60f040fa85f1166e1e6c39b8a4923160bfc0c284d512be04544b184bf100e25820fac52b113d07660b885ff0b82002431381d903ea27940a781fd040a119411982c91a9e41cc179870f0e2213443ce871f125625bc250900908fa20144b4423393ca0a9411985f11fea174c12d852512661a04496425b92de1a044b44233829e454a102c0c702ba249c4aa8353079a0fe4292879b05fe1d84818895883fb07d40ec80c7006200240fe82050cca119423690cf126d08160a785d322c907f60a780d1018e17a40188009086a23c44758627079a0fe4150803102ca002414f8613097e09dc84389dd1a1a2abc2028ee71e0e111c1fa8f0483eb034441441d9806203444764171853e2384068c17101a2002414f803123fe24044648a6b0bfa0f0485e845505fe13543a08185120a12dc08a417185420a7c06888f9001200c48ff861b120623fc20d882b1f3a053c3d191990e3e243425085e502e106c625e8b4882e311f41b840d18062002415080d103ea17fc2ea8171122a232c1e090bd08aa1d047fa8185099a12dc3cd89190e6e33fc08a41718542034448986270542)) (q (ReplayFast.packedGroup 6 0x153447946c3941a1b0a439ca6508da29fa437cbef159611bc560485d838207ca36cc6d911d120b6539852706270c4c44c47e7929211bc49d45ed961e17b23dcc8e708da23b218fc5f9063d1d5e2fc85fb16850c7e2fd8978857709f418f82ba8e6723a423788e68e6320b444d43d18bce400215dc2bb07a209f43988527076e0eec53947319122228467b888e8adb221490789f685770aec398856d0eae263a398c54f0aa625aa1e8c56d11190aee15d83d10adb149c45e43d1911a0aee2f482bb04de06842e0873107a2149c2b688db0e6617ec116906d054a0aac3408ae88adb14540c586ed1a3618321e8c8a1057617a413787310342223c1e881951a350aee39885c10576149c2b6865d1fd6145446b456d8bfe17ec3dc856c8577350c2ff85fb0ada0aec4e547b996e20aee15d86808eab1754293885c8e63224429388ee8e23224429391bd0f5a2a422f7c3b704f915b62fc85fb0e6215b228fc5550a9a2a1a193c4bd07821d0213ec51f064e09f228fc3270a3d0fbe17f8540864f0c9c1f785ef097e449c0c288e5217a2332193c7e7082a17bc80c83ef0fce1b743aa8b99030a10bc193855920f61aec38888e48eab1d54528854d14b11d562a7855517551c4625f84c90b821eac30690a50dda476446d8a2b157603a42f383cd07e62a5a2f7c3ef242d03fe15580ff0f710aa62b182a88a5736445c543ef8fce1054437855d0fce1d5425f8fcb20f641041f78ad70e210fbe43787550bd223f413785ef1f961f9c25f90410aba41ec0108f9b0a560b0483d8b99085e12fc2e685e700f60fbc2de80bd08361f1470181651dfe34344d6887291fb214c43748f9883609ca437c7550fce10bc19385751732156425f8e1307ba067a431c95508d224ea42ec2570bf625aa2a0c8f90a811f9e2929019173206143f3890f11fa328c295879b0dca21ba3f3c5251732061421782ff20322174431852b0aae27042e88ca30fce1e6c2cf86e504a62332431c915122d21765cc842f0096156432683b910ba218a48bc9bf217a26aa48ac8850ba2328c3f3879b0b3e1b94129888e921f2b5485e8b2891fb267c85e89b291f3165c1f447118c0a2e64217804b097e172c2f38710910b11ac44f488188d6259a43cc3d51a6d21be58991d91561218e436832a90bb085c8f448538aea4272388c2f122d903fe7ce87a50e260a0c1d991991b8604e407f45258e22149490a47118e2224aa3f6c21d0fd9213e89588d0909b0c849054849892e30f241dc35308b520de674847d236120b62378898903f13bc42947ed842e082a169c2cd05a51f3e454852112e91c2e00a83270f9e41ec2e584e10b6e16cc2d6870a825304a427347e799720fa23f1c8bf0aaa24f23e7c4e709c60c9c64c47af8b721eba3e2c069210e139a3e1c31521651ebe5ff84e28f074274113813a8a3f14ac28f88a28ef311bc49e477388e218a23b7cb970a4227523b5c01f0032068a3b3c7670ed51b0e3618a0a8ed728642908c2c8ecf14642938a1e8d87148460e44d58ef213543bc86c313c11d962ad8586867711cc19d475d8c9e08f48f447578a962642286c2a10a191d56295852511411d4642682b3109d1d2631290388e6726642938aa88e33082c196820e8e2314ac450470f890e25122c7c58f12551c362e8846509021d5a385c77307f11b5e1e785cd0c061b5a37ac46d08d62f32375c5f9201915b62fc85fb18610f5e1eb8d368aaf155c49242338ada08cc5d2466b848619aa371cbbd08da2eaa367c18518c11b1e3778b8a8cc7422c6728635854a051c6b846278a9642ea1afc2af1f464294399847d1bf604648a6413d827a0d7c582413d827a0a9c4d78b188c27083c0bd832c8b2335a40f044ff8c6a1064498892b0c4e13fc2c88663125618d426486c711ca233445983d123ca1aec2ad86128d8f0cf449345918b22198c49584c911ca22cc49488cd08ca0f422c8c4ff125618d42e6855d22fa118c26488e50c261a1a27fc9310b221b8c363829f09fe164437186c7053e29542a78bc08d8f152432186350c020aa42c786430c6a152430082a9174e15345e045918c8618d4300892b0dc6152436386cf0b211b1e30086430aa2152436389228dc724ac46691e1112d1b3e15182a88d8f002415446c38a422efa35ec75f0d8e309a35dc92908da248a2bfc4970afd1a76110820e8ccf199c4cd469785fe1a363be87408ccf06544c24663882a18d231ed2050d0918d631a892487eb06348b1822d0ed21b0c1fa46358b9e18d231bc3d523dd18d6367892b0c4e155c264865d1fd6233444b819123b22392313c54b125d18662b282a5056d184e28c8cf5125917be2ae8cf48bc71db45a445cf8aee1e3a2d7c30b10f116561a284128b270c2c49145918aa647422c7c5510a962eaa2bfc5e516ed15b623789228aaf11ac49445418dd2164412b453b8ac607ea241c46f0616120c2c785910ece44f2281c66316a513fe2a988b289b7088410f863a89ab149c28c89e289a30c9c83a83f8899b2edc6d38bc2899317ec49744a78bca323c252d147204d128e172830c8943156c154449d8196377a24ac47319ad06ee7008ef11c1206ec77b4489874618a2243c5fd0bc512162b182128123024402f44838aa21dba23fc09d013e315222fc54d166d112e225845f185614a45e2445f8a4614745e1444b93ce) (ReplayFast.packedGroup 6 0x17542fd8196833306644798199005a17542f582e90f361b9421488db23b2062c460442983322292174c1990bd209d42838009005a17542f587a30e3e1e6c37288db23b2375445281850322031c87d896b21ea158421482e88a0f066448e447f93e6121c50241d1832247620ccc199105200b423f81990a0e224445688c70be21e9438987a10d8208b4885818b03a203dc0674507833200b428382cb118e0664290860b172a23a2290c02d033217ec59b84630db21484326860300121c0a283c5e904ea14ac2ae85068a5705942f48275033216340168f088a07152c47742cb918e23bc165889088ff066447142cb8976152c0c8869a84af061406390f4839f17548ec858b03722e2a0ccc503005a095c165847f0332209c01685d50bd6223c3d287130f421b0445588cd045a016c6e181cf11be406446c4199859606642ea85eb0f361b946ea852b0a2a1054412447f88fe0b2e0cc85e904ea0b2c30c88270c32223c2ac88cd00b61f1471746198baa17ac3d087070f361b948ec8dd5030a2e6429584151c5212f45a482830aca18643c788868c33332c3c789508a571b9420a88231996226a165c5d50bd61e6c37288cb0ab20b2c283c00908510b2e6ea91670a0e21d20ccc5d50bd61e6c2f4827502ca066423f86190cb605942ea85eb0f4a1c4c3cd86e50bd209d48ec8185173214ac16581b9038a3bd470381b7002e01b230cc5e90b82380c21a888f0dca17ec8ec8dd5030a031c87a889f113234cc446447f8baa17ac3cd86e5112a232c28a88b0833305942f482750332061423f8d770cb511fe0cc81850baa17ac3cd86e523b2232a0ccc5e9086a2e640b28559099617542f587a50e2617a413a883d033218643e78009059611fc777461982ca17542f587a50e261e6c37285e904ea47642958009122114ae2ea85eb0f421c1c8d684bd050606b45a490c90c3214aa488c2cb08ff08ac0dc820b043a3bd20ccc1650baa17ac3d287130f361b942f482751c0600244478eef03c617546ea82cb006608ac1058213043a40bc77a8e0702d211fc0cc483d919617542f5879b0dca375406390f50deb28cc2fd845f1221095e20e802d0a0617a413a81651e12380c2da818504ae1bd46bb87ce8deb17a413a8c431ac516d61ad871a88ef06fc767442988ee09842da84288a0717542f48275005a17ac3cd86e50a061bd482e8dd511ad1bd620a8165103e3c22366c6f517d916d610880e28a0710fc01685e904ea20f42f485d50bd61e6c3b090db0a061b342a585fb0b6a1a1a366c2750d9920f601685d50bd61e6c3b090310a961b942fd8415099e1b360b2865b8f9e3c222dac3b904f9140e0c88037806e226a009c5d50bd61e6c3b090db20621dd42a587990dde1bec37285fb22f2476c01b8012887f00b42ea85eb0f361d8448c90db1196064444a443d930648340c68a28885309842da80e307f210a439f43e1815a099a1e5c50312d50ba641e89631f4e24fa0c4c5890d0d00de2a58f9d0f3217ec2ea824307c245e2009c03719c612ec2fd85d5048637540c4874113020ba405580130cb61b341e5843d087e288c104910c92930d2c71743e387c6201a3f1d1dd11991a362368686899f1a1c23184ce8b1b1f8c47144cfa17a0bfc267868c89ab171c88a444b89aa112a0edc58d03b524e665787c389821f0a1c7c5c1071d24de2e39112925317ec6d14917809a408a487c60522d90ace23282b290ff11ac0cb4389860a0e2240ac2a110291fe62f687f8817f00ac05f425f8bf6097a0edc60703b521e60508cec90733ab47b2428f8b8e0a3a416c5ff1b95207e48c8839029e257a3f1c8ed029e20a23e7d17711a91e1e12187908d2f17c43cd86e50ec217ec25d869720611de6326878a8ecf157c2714503805a24fc281894c8eab157413047519f0e38d41a58f848e170c24183887e87c3170425d8beb07c216822bcc60310f115de23289548a4323a423388ea889b36fc67283c50899146615f8578898f185c30d820a8507159c14144c3818e12521a0c94b08d6258218ec779129509f6468846f119d09c64a6846f127d095e1a084bf17be0f42016c27d082e00b2051c31d0e3502268b48c1e80cf0a842ae91bf058900b612b802d0c86157401ec23b0aee161a016c257005a157413e85e904e2028c7e58015098611440db83bb098e09cc033878302ca0224127823b0e9e21948a381271c0600f43e786650ea2207c77a40898bd209cc3c1855d005a028c00a84c300ce3f2c0db83b704760224432820f1122074c4498fef1129130e1e88787043a085c687427184ae09f42f484c704e61e0c138802d0682130a263c42504f909c622887670e163fd43cc8fa30dde09c42908519122e26da138c5e904e225a2261c55d047615d489f8511098e087438c425784fa105c12b84c30e231564361c643057617be10c8527844e161a15dc577056d095e13e83bb057617bc53086c30a4e1c442ea875504ae17ec50d85191429149e9018527241d1dbe2a78bdc898709f41dd84c305761f3a385c76f0a32149c4eb44c3905a09f4487831d0e36447c26182bb076e1c2c23187e28e171564385819e905b09f415d83b7105a1f8a388ca610e21245e15586f90ace13bc5c588da921f0aec48787ce922b049c65e490f857617bc8e787e397f61f8c29088fd91321534452488591ce))) (q (q (ReplayFast.packedGroup 6 0x1b9447490290fa61f5406680c9084a239403e83e905fe0c0421788f1097a201c12386570d421b2439680950ba6135204ac02d0be21e8c38f879b0eea1d0c39b81e311c20254475844d05d223da04ac37f086e025447b84c506d644342a3407d877e167c1e0825311d6061423a8b99157223c447b856714621cd423e852100f9061e00985fb005a140c59b416980261ee401680130bf6221459b409b929a11ac4b140138026026c46d85d5005a17ac3cd86e5023b230428a88a481ff4794460409b81fe078c009802d11b605a426585cb023a026c23c81870ef224220c3c5d50bd61e64377879b0df61b946bb824321c200cc1538f95039e1ac204dc5d5002600b408e85eb0f321bbc3cd86fb11b635dc0c2824321c203fc0b481870ac625340c489090bfe0a9c104919b01360f820c4c013033203fc46d8169030e25344b1846b048600b42ea811d21c203243f985eb0f4a1c4c3d1871f0f321bbc7d180ef05d225e437c8dc31fb246648579120830f090c2ea802d21c2095c85e4169802625ac2ea802d0bd61e6c37288db0297074445240ff81fe004c08e85d5005a17ac3cd86e511b60e6c303814b0ac237546bb8033030a090c3cc86ef033203bc3f9894d013603245cc8959114a25c40c381ad1cde10941ea82690d9625e407082e30bca125c2ca40ff80260e6c138893f002603fc4a6414b802606642ea841b07950476009891c81ff175401685eb0f361cdc009819911b611542a08305084a1322058d0f5064247f40ce838481370f04535874105fe12dc2724013813600b40c4819901de106c08e8013077203fc45b88bb0baa17ac3cc86ef0f3617ec43f80b1115d03fe2ea85eb0f361bec2fd854f21da482434340b18df60a9c104919b026602c2009c1990312026c0168013023a063c0f481e301de03fc004855b077217542f587a50e261e6c37d88d502d2240a07fc5d50bf621fc2f587990dde1e6c372807d190e052c05888c90fb21f5c48681cf01fd02c637d85d504960824295826701620f043da41e98012156c2ea85fb20322ae42318475032e17542f587a50e261e6c37d81e9239214ac0c283c11aee234a0f4c8c9120e24041218f6682d314cc6bb411d8026062404d819902d207a41dc802d05060ab42a7811d11550ab620d85fb0d0e04744274283883617542fd90190506065c2a780950bf622fc45583271171025623a809483d3106c1dc85d5005a03bc0f4802d0bf60a0c0cb854f116d0a0e2318665012b212424b809482d306640c480130c0a172c2ea809b005a17ac3cc8fa300120ab40c7816905d2047457086f90ace2b742f3842f173212fc18a83250336243a0b4c02d0332062404d8013031e17542f587991f460ba408e88df055631d4845847d11a604de01183d51e7904762ea85eb0f361b946bb8dd5030a03240668b99056e35dc12185d50bd61e9438987990dde3e8c3cd86e50556370c08e86f91fd20a0c09b81cf014215a40b487f10ee10ade0c28b990baa17ac12187990dde03bc3fb8975100e0f0c4548187035a1b2a0c7c41b01de063c0f4428fa18238620f4c5d50bd61e9438987990dde3e8c3cd86e50fca23444a88dd50556370c08e86f919ce3f620c7c009083603bc80c8ab908ea17542f587990dde1f94468894b113625141218d77100e061c0c781ad07920a3a009c09b031206640f483b90baa00b42fd841b00262c3c0cb41e983120ee40f4802d0332062404d855b001217542f587a50e261e6c37d85fb0836004c0cb854b120a0adc8e441e983120ee401681990136078c2ea85eb0f321bbc3cd86e503d2152c17488d707e6141c4b743f38baa090c4c087ef01fe25ba174c5e51af50ade0c28d7711ad07a620d82e90027213c0098398813706240cc802d0136106c1dc83eb0bf622c4073c54f166d026e0c483b9087e066420d85fb0baa00b41f581e9056e24842f581970f361e6437287370e863e8c04d853107e613a421780e705fe40b2298c5670a5e039c553901d1549026e5c38b8901363fca15bc41b0baa00b480c82b70bd60fce3d0870707e62aac0d8899887e71e84383879b0dca039c0d88894856f190c2f283eb0aca0adc31c82a508fa0fcc2fd85d50bd6065c3cd852f0e8614c45a58aa48a631e64377879b0dca039c30c8b8a87e717545518b8d13a217ac0d686c70f3107a621f8009031211d455c802d0332175420d83eb0bf617ac0cb879b0f321b9437d8fa3124207a41f9807d0c650fce298856723ae039c54a41e988ea0f540f4858b218d07a62b2856701ce2aac2f3842f097e07a419283f281cf47640c28b991235026e5518b9301ce026a2c5c47d0a43025422d44cf897a159c5a44189833210840c443c78a9a1c3a147c3c70d9506262ea81890bf60664077802d0736473c0cb854d119e3e743cc86ef0f361b942fd85d5048635dc6ea818500662e6449a80c90fc2226449e8187097a0a3c0d683c30d950e6e20d81988313162c2ea802d031217ec8e78cb1032d06261cd893b1f3a1e6c37285fb0baa152c5f584cf03110e6e2fd854d0a421a1c1cd84630b121a5c53945218bf614821cdc5fb07361a1c43780130d9918660d688948b1b11b40cb458b805a1bd2299c185239114ae2ea85c11fde14cc32f45218a9a11bc34345078556073a234c8cf08d2234a214c3b90fcd08e6370823885d3) (ReplayFast.packedGroup 6 0x32c44b541db80fa056c162842103ba07a412d826103b62262130c5d110620984065849d234206444e2426196be274c4f5425b83d2056c03e877f00721574878879d054217042a8825b04c20cf40ed837908fe14f41b2889c84b715440fbd1e10e622d9a0f4c15b00fa0b1421081dd014607a40ed88a083d34174805890480fb01f446f41db8542157411f82c50efe098410e803903d214d20dcca0f13e6120c4fe407d805a056c0ed81b90b1201f20dcc2a10aba08fc162877f007207dc130821d0a6a13c427a81b9111d07de13e807d80fa233a0edc0a311ad056e01683bf014617041f781db07c613342fc90f10f36056c2fc898d130e1a344bf41db81460efc1f781f7078e096c26a81db10e618fc51c41f781460efc0fb83ef21e21e6c17c85f90b1230420fbc0a3077e0fbc878879b0dca0fa42fc81f70c7a28b20fbc0a3077e0fbc878879b0dca0fa42e885f90b1a0b840fb8a2e87df0fbc24384cc87df135c878879b0dca0fbc21d8a5e87df43c43cd86e50ba217e41f785550b1a0b8456d91d916650fbe53d846d148617e45308686877f0efc05183ef099914066eb868e877f0efc28088c509ab135432c88de89ab1e6c26a4501877e028c26bcae91672141c54244d58bd6479454943bf882a028c878879b0dca0efc45e83e909aa2d9a1dfd0f10f3617e41df84d518210efe3f383bf16cd1356902827c82b70be40ad89a2899b265450c91e51355121e50589f108da13521e9cb6723c20f4a21dcac30a2a2c6a21cc0a312dd0fbe878879b07de223432c888e87df43c43cd86e511de418c46b43e98aa614042a881d114590f8e26b84cc86a32d9c4b7431da02220ea138c18b1de5056e8a7899c8147028c0ad8dfd002609c43bf80391732004c44d823f036e17a418e4271805a2e64051815b172217ac3cd86e50a42226a0adc15b173237f40db80130bd209c411f877f0072224418ece2304e6044c40a427184e2028c0ad8733173200b418e82ff0e350c7618e879b0bd6174c478431d8dca1cdc1f4889117ea22b2138c8c702b72e646fe81b70026056c1388a3511b608fc3bf854d0072382c4ce427182b600b4051827d0af5056e5cc8dfd036e004c0ad802d0baa17ac3cd86e511fa14541a8823f0efe00e4705415b8146056c8e7802d0baa17ac3cd873707de1c6a0adc2430baa2e64051802d02b609c418e83e321c1056e5cc80a3002600b41dd8bfb0b9e17542f5879b0f321bbc39b8933115225d44a18305035a141c2988b8b118a056c1528d7083270af432240a3814610e400981930bd21dfc162823f2182087447c8e22887322440c98013067a10e420a831311fa10ec67789ec887723f40168b99087617ac3ce819300260cf42e08487113910e620a81930026268c162864f067a268438689ab0bca136a0c9c193115a064c21c8569116a00b42ea85eb0f461c7c236849f08fa00b42c586868873064c1a8c5771169064e01685930326141c20a85410aaa153c58e4193911a224400984150b2600b45cc843b0bd61e6c2ca86e51baa031c8ec81930f461c7c3d086f70c9e156418982c3166e14ac2fe85ff0bf614cc17f85af06a227b42cd89c486a33e6424f8351027203dc21c45af8bfe17f450189c90b370a748ef45958aaa22622c9c02d082a162451a857a8b1717ec2ff8a4b050229da2a0c5f1200a15022bdc5c10be21e6c34a85fb11b515de2a688c08ad3105445d4541831614543dc87ac8a67125450245319082237c855895080c34444030452b89921aec59b452191a222dc28a88e88a0f062c6bb43018c9a0c02281c651060114062a88553147d135e2a88553130d13562e885f921e2065c3cd84cd182215444c344cd931e15544f844c59b1228fa261c88906ca220a209c107082512de3008cd8896b07546b58fc11251125e8388be0891f063416e44678a3a12ec68485e288ab3bc476080f51c2911362bb895e887f0c9c26643f38b861e9a1f0cdef1d1a38140798eb4819f17040cb85eb04e245543ce80ce87af07f474c43c796120f1a1e5c88112a10f262a8860c829f247c0a78964878f2f6c2aa8a8487872f1c5d6836517750f065cf82ab1681099e28080f31bc5082613382091bed0efe2aa893a870b0e143a8439b924a164c4954385870a38c41a68f82870b0d3c1a48e3286d721ec2d7887c85c7381c1718f00868717e45f44327864e2fe4182830917b10c9e183830917a10c06301877285c70d2c78142dd8b8646aa165c83308ce20d215bc5ff16e50ab622885ea854f0d0c0eb42838a9e065a0d4c133026a123c0d484b484d320ac157884082d305a451042678af603dc07a8e8a84af1e241eb8020848f0074197422f844e0b72104d11b1bfd07a685a84f4839f11ec1d3419980920cba0c7c86910ce215c435854f16cd062609a822e830f027c0df823722620172012c027004a000a0acc09d02b105a64fa8365140d03567bf8f4b09e63e02069c5c50d121b5418484d70b361ba2067c3c71269032627f8aba812b071448b407d8aa22d9a009c07d002623ca03ec1990842025403e816900261b64016801303320c84064818511da119446388eb0986033a064d0f5198e034c06a8c98812b004c01682ca80fb004c47685fb005a01f459b80130a9e22b203ec013118e00b400981690736061c00481990be21e647d1879b0e6e)) (q (ReplayFast.packedGroup 6 0xc36186853b882e0ef2251c1ed00c10c361bf83df07ee106c0af8f41056238641868ef486830bac1d490b110e10c361f5809d0056035c02f866d0cde1a4435184a3061a3d0c007840901ca3b1206bc0d71dea03bc87f42b7882a03620a3c4091e85035e07780d716ae386206bc0d71ce601540a382b71e8e04e407b8ea50d6602cc04e80ef08123d0c24183410a7601c4026866114e9035e02a814701ee3a9402086b3016603bc06b453ba02e3d02291cf4107d70d3c7a443cb9c323d0c1ccc34d1e910d0680b9014856f1014359427188023d1a115c139026a3d1c2028ec4839b32d46598628838f062c39d409b8c5e3cc2018c84f0ada00c41cc91cf076e155c36c85291842026a018c1c7239e157c2e58463039a481c325904524121994301884f0a760adc01883cb0db2026c07486fd1fd614542b641cd838e118c33286030c9e0ccc15082b7239e157c42785cb21b2482401883cb0ada00b413841c7838e004c90341c780620f2c36c83eb0556213c12181cd0ada2d3c15b829f2412071c11587490aca1b3c09441cda39e118c332860318b1071e8e7855f0db2271c0e381851c560d02018c56d0c86118c332860300620e6419990190682213c8e783b70aae1b640d685230ade0a7c14e82b7039a0faa2b7c031073240642318665239e0edc2bf4031909e473c2ad8037240e33d41a086650c06118c62c860b0ade0adc14f9209006215b22b7c6d90486473c2ad8cf50682026c3c8851d0ad915a6231860b106e18c22a8c7e312491506079806089d716cc2b084e1072640820d4c1a909d514ce0ee820e88cb11943ad42978bf20a5a27cc5db0bae2d12252c45906e90f5e23a84a51ab9099e13381fd83fa0f5a246cc9924150f9e24691ca827b0f9c09e448d827a471c1f38a36835709141258996827b285c8e38a82821f00dc453406b803201ac08790210032007400f8363202218b429b83490915043e00c806b01c6006403586050aa213d408781ab0a65043e00c806b0a82154427a86030b6616ac30086050ad2415410a90dd021e123427c8fdb0c5a04f413f851309e608fc87781d514ad15a62a0801900d6180430786110b0e14d40e089b113d20abc113848c8aa3183c308837a835706ac4364541803201ac245453395e2270c0d68b5a854f0a9c12b446b88021d4a0e6c515045a073212ac46b019605bc372873704a914c62a7905e8a570abc3b14359855e0d6212ac2550b3e30220f9c22d03e50ed63b380a283e7062c0f983b51f6114862e185c71569141e47a8973035a229a0cdc19d03360082151c2a31dda0a6a278c4f10a0e38e40e08e1c8a0f072c0df8f5089e33db471381c31e7509a6134882889af3d3426b81cb03863ce226bce250382386a1f6c05300ee0ea4842429185224834554818b149d0e46211806e81030fb433340798aa20c2c0408185213a0b143bf856503a601e4613872f072113562e390e8881b103c206817a899b41e41bb4247802a091a24fc12b0e9d12761f082091bda360c0e581c101e237e2247c0a3090f0c848e944839e860ebc7a3447f9f9600840ce8938887b180c23a853a8877021c00a8043127110e68c484dc87f30ca479543ef832a15ba1f6c191031a28aa1f4c191180d0ade15b88ba83fb000c0fe81ed1d510efe1df8843032221521e9c30915790b762a9819505b90f1e04381ce877f0654422436b96ce21820fbc19503ed0ade23588b683ef170c0fb4291899610f20fbc65d07da0b720a5c01f21ed01f60d0807c81ff154c2474037806e004a044c009055100de01680ff03ee00dc2e6847b0112158c7e991b703ee02242b1803708f617347e980ff06d6052c25d85fb17d60bfc2f5879b0dca07dc23d85c30efa1e4c12188f6829707dc0448563006e11ec2e68fd30295022601b81f705120a448f280890baa22b2044c36b0522479401b88af0976152c04485ea85230dac46388ab0522223a01bc36b077e0adc6108036856f0adc1b5854b0bf61b6459b43bf856e0dac2a585fb109e1a1c463436b91b623cc35f8d768297237c07fd0f1029603fc15081f70ac61e8411f86270aca427217cc13b1b9e35c20a5c8f311b643c43cd86e5029503fe878879b0ec2132c8a190db01fe236a170c8ed08ca23aa15bc3b903ef00b40fb427d8baa19ac0ec41f784fa07dc0ec81851aee239a13ec1f7119d0986161801284b70fe4023879f01ad07de01681f703b206148fd41f7805a231c2ea81d9030a236c25d913883d317e415b41db89fe2eba0ecc07d002506e6385836a82b7147438a41298ac204a2033c23f00cd01f61ed802d00f902265f5879b0f320bfc49b407d8112056c03e8943115215448f0415b887202260ad81db00fa06e404481f7067a2d9c1e98312811306e404490f10f361b942a888990aa201f44e981d115e506e604481db21e21e6c37d80a314e62d9c051815b058a074c48291d703b102260ad81db21e21e6c37285d10bf201f40dc85cd232e118c04481970a96154412d89f28113056c03e81db0efe00e40dc85cd232e118c19e90f10f461c7c3cc8fa30ba217e40cb823f06f20b1410e80a3011207a44f88bd717a62c6c7f98481211614bc1528c851ae23edc7aa41e98a9a303c240849e837343c43cd86e50ba217e48e781e9032e152c2a881b904b7074458e41e9a39e17442fc80a3032e) (ReplayFast.packedGroup 6 0xe2027c5c70205012642c885f0316214201cc54f03aa092c1ac403392e62e8c0194035a32a0352019cf711eed003e5d18efe8017002c70c80351e820fac01c8f47001e3a940058e19004e00cc0598fcd0ce6018a01cc401006500d60058e19006600347a280351d8a47cc739809708023d1c1d58120806b1024019400b8016486c77a403380163bd4259800b1dea00cc080815e806700e401a8ec5001a3d147a1804f231e01243499145139e10dc0198f47088e3ba40058ef5068e15c409540339e8600347a28ec5006a01243499145139e10dc01982211e6a02441138f3f00be3ba4095812d002a007414e8b6480bf003c75280d704fe1e52019cf43001a3d1417583a91d8a00d4027833f00921a4c8a2836d097a273c34c81f9231e0d1c01c800f1d4a029402980771a7234f47a5900f09ee14bc2b381571e2200cc32a816d00be059c774409180162bfc77a405f801a3d140058ef5228a273c21b821f1e7e050457f82c3056a09e40964049801a3d147a18ec5006a013c8c7834705d60ea401c800f1d4a0294029807701ae47c479f81571e2200cc024836d0e5a195c0b5821f1e690126113800d0091013e0078ea5001a3d1417583a901ae1c7439091451f9a0db48f88f3f044e012610f900e80733b147a1800d1e8a003c75280d71c32009c1e5804f231d00d60078ea51d8a00347a28f430752035c1bf80491e820e0473980391c32405401a8a75009f1c843928fcd0cee024488b40499e86002c77a91f31ce601242fb8e18809300347a280d707320d02005c049027200347a2800f1d4a035c0058f41006a013c1a3836106ae38647a1809d00be19c41f6404f80163d04024800d1e8a003c752804f1ce60e04880867d0cf6419c06e80b31e85013e0058049027200347a2800f1d4a013c7a1809907da042483380b92029013e0068f4500920eac09c8077081202cc7628fcd009e029c1734109809204e40068f450132383c1f640dd801a3d1402483ab027201dc0298099223102e68a88108814f0274147400b8092029c762800f1d4a02940058347001a3d141d5813900ee035c694809d21ae3862053c00b1f7238647a4834d028d002e053800b06723862005c00d1e8a01240078ea501ae0134013809d00be002c33640a7801e3a9406b8ec5014e3864013809d00be053433640a7801a3d1408580dc80ff33ac43c86da809301247a384011e8601fc7a083491e9101fe7a3807f09520ef4024800d1e8a10047a183a11ce6029c10881050215029e1cc8e18809301247a34099813202741478e72809310047a1800d1e8a003c0248ea480ff10047a1800d1e8a003c7528347009310148c780b91d890036006807f04e100360248ef5014e003203fc0491dea04e403f8e73001e3a9404c80d706ae10240598ec50d261f6c33d849b04060ef203fc39700fd02e67e78dbc80ff012477a81331e82003c75280d7001a0d5c7ee8cfb077a1254217842103724172024c0491ce60e5c8e283768093486c70c8097001e3a940998f41006a035c259807f202a012405c842502bd01fe0078ea502663d0401a895708020dfc7a3807f0cfa419c059c00f1d4a035c20480b282670d6c3d48393001a1ae477a412180e2003c75280d7014a050c694410b9d8a04d40078ea50132035c6de87db0d26126c33d910106fe0e047a0835d0779029e0078ea5072e080c739867d0cf601c404c9067014e102408440a7801e3a940538405021336f476240a79e86014c7a3848302724462006cf43001a38641b0917f077a3d1c084810a801b00347a1809d014e19b4339904d0d5a04847a08f4909da3d2c11581488243035c177835b094a0ef47a3849b221d029e04e800f1d4a009c7a180d70732017a006cf43001e3a9406b8ee9014e04cc09f8e19004e027400686ab0d5219c4828805f0242054c80a400d9e8604fc70c809d001e3a940138ee90266035c0aa849b077a0d1c02f8671001904fe774836122fe0ef47a3813f0215080e0078ea506fe0e5c8808e72801b003c75286a1078a003479b821504321aba006c00f1d4a029c09986a1024210dc0a48f4b001a3f6c7a1400d826601cc02983b10019052606b821b044e3cdc0a48f3e82a710dc7d941498142054a084c49b021212cc77a410980e20ebc02980d70272042209fc071075e014c24d80d7027e12cc77a810981321eda059d1911d89003e0078421056d012643880971675003e024800f072e0c8a007c00f05623862007ce73021202d4774800f068e035c438866d0d2202cc2ab410980aa0c34084915b039104260848f41001e0c348ad8f49068e39cc78884d3076e076429640499e8a04247a0800f068e035c15883571c323d0c1d4834100920522085c0391ce5018e70c80d700c621c4024410986b6003a06ed1f31ce50126739886504060722007c00f061a4612007c0491e820c3421a8109021603ec77a8e191d8a037400780e5806e24c206ec30d086a042c70c80490a45003e015809d01ae017c336866f0d221a8c072800f061e02e61bf83bc8093012418680dc809302cc76280b51dd2035c10686930cf60c347f3837f048e01247a180b9086a04240858ef51c3202741d085051ce502e606b8d3b1a7e109c2f0873f0172386426f8f4903920d34423404980920c3469d8d3f0f2e037405b8fbb097e1e222abc20d1d89)))) (q (q (q (ReplayFast.packedGroup 6 0x312c89b410f83ea3752052c0a506ed042e0828390812b104c21a402980520252084c03b1255040e160829f06aa080207bc64f0542158484e80d7077a13ac3e1847f01ee1c0a06bc3b701ad03de00a823f0542204c34e40dda13a1e0c11f82a10ac213ac13981fb07461a7206bd09d0442019a044c6430c02022206ac29f047614ca058c47b0161034e24988050842124c238841d094d033e6e4834b1b75031642d8a37019629b2059c98904ce212a057c02d12e5029e5e78b34814b00341be409388f21c8a01dc3b90b96156401d830116ea00240f7409181220eac1d98f8c81233e2c1d68f8e8077107c01d403f8aa237b201dc03b077201a42ac83b915da00ec210803f0122105406c80fd1be902462ac83b915da00ec21084b30122105406c80fd1d2502461dc83bb084200ec048855915da20fc07b80f512620d3420a80d91d6210247444091896615641dc8aed01223c3401f8e3b0076108441f80f7056e3aca048c3b9007601a64bb895b06ca2502031c4c3111500ee01d84b30842004c1398cde8077004c0c9806308a20ee40488415014614fc0c2802d0bd61e6c37280690075024603184510772028c0c28421082a0b2c01685eb031e1e6c37291d9146a0daa031c415012100ee016803b00c502462ac84bf00b210bc1dc80a307762fc2034c0cf14ba032c51a406384b2237a02cd01b09c500fe1dd83b90ab2172c02c80af09c61c6c2d985b90b5a00fc2168b5080b30eec03482110e3500ee878879b0dca09642348a3516cd007e00f90130689008e59189fb159e14545344021897a14c200fc3451f7a0bdc272401b8aaa1972006c0630c92006c327801f08ea190c2ad8013007600341d3857d0b0a416421d80430042382c087896c8043087411180b2801b018c3268643003e00ec00c86490c9e004c5f3801b0c3600846348031004611f402c874f048216e400680d10cba1a547f587bd07ce094c06a897b18ea2ab2006c55b085e0034272403b803e006c03180d701890086010806308ea007c1e784950c36156c14080910032134402085b9039e01643a7402180c6007c24a801b0c9e1924048803b023e0082048c01f0036156c06b83c6803f018c00f801b06420c6432786490342435c010c58501b9007e048801f009600fc11480630c9e192400d84750c86186c30a8603160e15f40108013016609bc1118865114d008610e8e0b01a5007e0488021003e484a010c01b00c6186c48a8091014e0cd423a864f0c92008418e81a30622024c0eb80a48127018c30d801b122a1934321864f0c92185423e838f0af2004c06880928123029c19a8063064a0c5456b864f0c92186c2ad874f024e00841ee857d0a22004c137809081af018c30d80d6814f3ee405340d781ae008a053c0a7064a012c00d806308ea193c324861b0c2a180c58380dd84de034c8a18f191e4a072c70840a78ab6006c03186490c9e185430180a70b72093456b8eed04de0a9c0db81c901a5029e03181370c2a180c053840305e1029e23a80630c361924327813707aa185406b8c47024e008430180dd081e029c58384f101a503760318c47024e008430a860314c60edc52340d786e601640ae40a78ab6007c1ee921280c711d431b8063003611d42ad80d7014e012c0cf81a10b960f543018faa81af11d430180630036156c0d083330b964364809805901ad00360098c4301a609bc4b980d5035a003206bd1570bde0a8a05cc5cb2349029e81f83a680c7018c05380b881ab004c47a40d38026229a05cc0630ab62bbc27385b70452311a053c1271271018e03182170ab62afa04cd1bd132e25fc0ca89b680c7006c8a18062810b098c50c8a8503162ba2031c55b08ea018c04c802306e6016404290d9076e17bc14d85b10b72142c79285f50a1e112a04cc063003611d405380990a320a746c2828b0aea02cc2ef8ea28167004c13783e71e3e37741e0897a8133018c30184750ab6006c62c862901320ae4137801307ce3462053c60308ea156c6c280a70b520a343144049877e0122053c063014e0ae414c40a78ab611d400d83b7014e004c0598ea3089502ce059850b1e4902ce75183e6814f168c86c85e1014b09bc225801307ce3c9204cc6290b520a4a049cbe700621eac7d1878d0125021631085a91fa9018e10a82210ec9006e2ad829f0476006c01ac1dd0415006e00d855b08ea0a7c30180350c520ccc250813718b206140ee823b0b4a16a423e8395054a089c1dc83b705720afc0b08223014a13a47f8826f082233146b6800b19fa363c6ad81891b3100d614f801b0c2a018c0428099024e077411d825d006a1f0c0cd4035853e077430a801b00c604dc11d825d010a026422b855b0c0600d42f38612814b00c4009897309f22f9c0528c33186a30145e5851b0a96034a052c8010f821ef456f8de7166900d63018475053e316432781dd0c2a018c09b801312e608ec12e808504de0694621800b02f210341aa803481330a7c62385bb0e4e0d4a00dc137053e156c23a860308b2026400d862881330a7c2d48fe120fd006e11d801a8123002c01a89728037006c1b9813708b20a7c2ad80911fca066c0ee871881230a7c10984c7010a077c010401b826e0dcc22c829f003600541278fe115d5018e23a829f0ab6180c583853280bf407c71587530096204201cc4bd0ace) (ReplayFast.packedGroup 6 0xb248ec8fe9014204e408b408b8062022a0aac5fd1659022e0ca808a826f14741f4412b95a2167c3524129883200ec1ed80130bca18041e685cb203205fc20b812908362d5c0b2814f0376229a094d01907b600ec00983cd0bca18042e5817b1896150c8098317068a106c20c816504ea0572092cabb055e2a5a075c191151d01fe495803701d6154420c893080bf017c03f402980be00a2008c05f0021045e02f90de822b017c89040f780be1a2a06ec05f0e51034e02f90848187017c11a40b99a1a045c41f40b19ef625247be40a587aa02e2048c29d1dda0a4a047c4fb060e0f4a045c5530c7d021e4ae8043124e108c4ad40738a9e091425a403d8c8600f2021c3db0025007601b8954802b14a41f44005800a07ac0f68d56800b34440f38d14800301cc00e858100020ebc1d580150812010c0f18221000a021c06983af08fa0eac00a840901ba010a043cc971ac2079c6ba404384423d8c0f18f591bca07940478f20802b10247b58043002a078c1108f5b03ce021c73f404388123dac045800108123dac6e083ff081608847ad81e703ca39fc79680432005022e000840907fe102c04582211eb5022e00c8dc103c6079c0f28e7f1e5a022c0aa87b2803b01cc2048073003a078c23e83b3075e02440028e811eba079c0f58f6f07660ebc79782291f12160c7c8834f014a464c3b540a586ee0edc0588896803b11f41d983af0002024406181e308123dfc00e837d06ee003405281e0803b007470640c388123732039c00107560ebc1d981e301863b8c76e835705ea01cc7e883fd000a08a47ed91b919aa078c217800d0b2209ec0d08ec28187030c0f1847d06e20eac2c08ed31dc2072c08a40c3875e030c07b85811da102462048090822b0454732808b1dae0d5c770834f112d04560f382211d9903de07b82211d9503de0f181e703ca398c75f808f8086023a06ecb9d05f5034e79380bd1c1902c61d783b30162070c10b8ec708123d4a058cee508123e42052c18303023c9a03bc475089101ce1d583af1dc633ec76e40718a3a114a02fc05f04c201c402f8077014a17542e88072814b01c47fa805e80ef017c7ce87fc80e701c402f8037101e203480c81150fe101c63ee80710fde00dc02f407180e601c203ac03b077901ce01d80f70ab2193c039915700be00b403b80751ebd01ce28b80a480e31f643cd86fb01a5017e3ea87d101ba1f7402f87cd0f92090c0388075045a062c092405f8fea10643e880b100be01cc03b87e90fca314c3a587010ffe0ba43ec40d38ffe1f42058c0b10fd6034c3a387090fe6338c01d87ee81a71fd402f87e900e601dc62981288163017c06e87dd0fee1fa40b687d480bf1f44058805f0fea1fdc3ec80d30c820a7c3f5812b02d6477c15481370da104ae06e87dd00be1fdc06987eb0fea19042ee87e504aa1f1c21387f481631fd43e8816901621f94065812a8163017c0bc87f70fa205a406387ff0dfa3fac37d80d30fd61fd432085dd08621f1c0b7813701621fbc85b87c882eb170c1e4405f80be01cc03b80750fb21fcc0ba855d0dfe1c2467185470fde1fc4715818518de1f420bac0dd00e601d43ec82850fb9017e0ba87f3053e017c3fa816b19e211c43f5405f8fea192414f805f0a9a1f8202fc7f5026e01dc03a817d19c6151c3f884230da2477c02f881712560e2440d417d826e01dc038877b0e2e0e343f0417981ba1f720bac29f0fea05ac23a8c5882db0aac0398077197643ac845408f872e023a0b5d02b1041037606e841f0fe9037606e87f5084e1fa409487d100ee01cc62987450e722f8c3e3416999861ffa06ec7f501ba04aa0b3c427104d037606e812907be00c436890d508ea108c03b80710fa21f7c3f080cb060a0fc4382838a825310643f240dd8fd61f64301812901ba059c23181330ff21f420b3c07700ea059c40488da82cf01cc03a828681bb04a406e813700e601d414387d0826f11b43f040dd8ab204a4325860300e601d423a8c59084e429c16a82d716ae0dec06e803101b20a1c59e8827093a1fea094c1290c0604dc21e85ec826f1524530909d044208fc15082c5026e083a094c5490c06059c21e823f213a2bb40948221026e0e1a0b3c7cd0a9e1fca095c4270f8d029e2e684348113029c46a406d882a0ef2034c4150a75018e13a81651e12053c01b881e808310642f286010012010400986470552018a020c41b0c020024020864705521794031c4db0aba470a020c415082e002413a81650082451c03680890aba190c03491df016a0de45c1806280db0054034c0090aba190c8ef812a808310540a7816504ea0f34124806d00d2002402380410f7501a60f8837900d23c12036c5cd0492105420b800900da11ec25b406d829e059413a837900c63c141e1806d212a05a20b0d11d0425003e160800e80c709d40b2801300c6053c782415d92620b8c0a7c14f107d00fe01f889682ab130417e40ff8972147407f404980924174412818d023d054e6538ca90c5105360ba832c829306f48d341478a02476a0a1c243061641a2022c329065e01142424137840e04da09fc21d02fa088c14c4137808646ec04383a303f504d641488e90196231a06dd16101b504ce1508cf0825b1f0c0a5412789720b72090c4b903a2064428e8dda823f226c065888e81bb429c24390cf01ba)) (q (ReplayFast.packedGroup 6 0x6e4968007014a132400d808d03c601c42eb807f05860a8449784bd0ace02b4033843d1566020449585210a96097c35b87ab06861bac22188970b42051411f846702e5019e052800f125e01fc0388567011a006c495825f03a6019a056c92f0036225c0408137125501fe056807f11b502b6052800f125602b444b851d0eda01c400d8c07099e03aa056c0a5001e24ac2e1807f0036132434a854b11b501fe44b807109d20294472824300fe1bc43b68e6f16fe056c011407f91ca029437281d1004501c6052802300fe2aec2e38bc9003613242a586890daa01c444b40ab85421724256409b8b86183437686950f7a1bc42eb84b920861be46ea82ab1fb20bcc14b80ab0ad603c408a408d912e0204495808d1456006c26480fe811b225c052800f00361324495851d024e22ca040c00f0149006e00d893300ff029400784fe8037233400d88fb014a003c4958245112e182c03881912151006e00d8463014a1724324878b1165006e4728897014a006c011c00f1255006e231860b000e02948b1812107ea1d7c377852b153e435454b4007919a18943118611014a02cc00386230c2202943128c591245001e00d8897016a020426581a10b8e1524264865d0d0a13547f5851d018e094c2ce824107e60c2c00385830045001e18580b5000e225c052841914a608b4489402386fe02940118f1b0702023473640238c4618442e484cd103a177c011401b86fe02b2003c625014a18443118cf1112e156c0038a590036001c2a480a509922c5c20f86e3009d006e46d80078c4a188c3088549014a001c13c800f18b204cc27f892b0102225c25d801b157628ac54781250bb203a412586fd0dfe1cac37983a509b22174132401b925612ec29084c9048a33747eb86d30dfa1ddc03f8a3d162207543c08383003501fe49584bb00fe075407487810a8a0e040ed407f848a029452882310d69001e00386250c461844052889700fe026c2ad8cf114ae2c5455b85151fd62ea452b85c7099202b400d409b8c4a188c30880a50a3a02ca03fc0a50c46184400781331256068404080a5001e188c308862518b23fb413584190652154406c839b1d3d001e05286250c4618440078c59026624ac05b88970342020405d8fed04d620bc04d806f05b23854705821d000e3a840798ec100fe1102003c323000e22ca04dc26b0c461844099800f0342189430b85c91de2026c16f80bd0e7e042c75080f11d8102f61118e0a813718943118611013502ee052800f1256188c308813301020684792826b014a189444b86230c2204cc00781a11256020479290db0ebe1b1405b85c9105e02ec05e809b859e468c2848f2908aa3ccc202809a817b189430b82df044620e205dc89700de0b6470a8f1d1c1606fc09f84fd16b502de052800f125613fc0648b190f0e296a05ac625014a18443118cf08167200c49540ad814a08cc21586ba814b24c4052803702110296072892b014a24c401688e50baa17ac3cd86e50062233435d8177219d02960528931005a132447285d5032e17ac3cd86e51166153c46d8515112d02960728009125501ee0188b3680ef00dc46b4045823e208a01fc8db0a9e25f401688db11b206c451340398a9e1f2c46d403394f20112017c647057a18ea00fc02d03b206146bb88ee801f108c2f0800f0e2200bc00f803b093100be00f803b1f5e09ac20c83fb006219242ac8033007a11ac1a2837b0f8a10142f987af0e22172c30185bd01b2455c03a837f00ee00340b182cd05aa10ec01f802f070a01ec01c402f81b20bfc26f8e0b1046047c05983e104ce000c0178b0b12f9007e753823d003d00e645488a51122224c446889b1f6a227a00fc423007600e400f839d0779007e21380330ab2139c21784e11896007c2db85ad22dd00e603a8faf0ab219242c382250be600cc3d785cb0072407c25f85130726408420340398ab2192401d84271f5e09b486a84190b0e08942f9803316ae1c4411083d701b210ec113815f007203b46258e0b1046047c0fe898b131225fc5f9897c807300e426b807b893a09a201cc8a9114a223444988a30072224201ec019202641ec3e18b8080670574753400f8c923a8a004c15d001e00d47e585610066002436182c0801309bc0db800b002625cc004919d17463ddc2778f79044208ec1058f61030a07040b7403382ba09bc009800f006a3f2c2b085cb097e10bc5cc88050bce01640c282c1174601ec7ba82510336095c1ec80c1016e02f41208d5f08c23bac7578ed51ee6111c48f8ad9015a1b9a007c03d001e00ec01984990c060292019c15d1d4e02d489384c1007a002401a815d0ac2004c16085b50fda09bc1a28032816b0574753815d02d9003e01e815d001e109c137800f084e00d47e5815d00260b0420081d7036e00ca007c0b502ba09dc01a803b02ca004c0a7800e816b16c40ae9098806b158405a823b053e00d205ac56103ba035405a84c1025a31148d740b5833a0574009803d053e18142b085cb15ae066c5b28171020602ec05a864906d246ec13783b702ae02e20b7c9bd135227646308a24807b158401e416d988609bc0098507001505a611091c082bb05a40ae416ba1821dfa0aec0d70ac20a8411f820f0c9e00ec2e5815d077905a6110909c82bb13ac24441178df231d41d982ab04861c4c3768669058e) (ReplayFast.packedGroup 6 0x5c22c8363000a0d1c23e85c90b9a107421291490c56010c043801114da03144ef40118b9a001420e8031002e0d8c000847d023211641a391490c56021c22787450e5617242128043107e00442d285a3009a144c4b985cb129e277c06580a915cd005e00b80230c2a18748ba4017802216942d1804d0a26187c2e585a90c4217242d380530aca089c149802b18ce314402e8055000211f401186210c3a31341058016805700ac1ad800480ab458456480f8805718842d480110b4a168c026851300a6089c149802b0046172402a8d751b0234d402ec4f3015d0156008804d013e01546a38d451aa2352c0e580be8057009c0158b6d195901560df809f000a0eec0008425080a0edc1a3847d0b9611dc8b981e30cea2984370823705861ec400990a10111014e01186150c3a161a026c0230c2a187455f40298b96172403840178b9617241f38043002d00961378d86802f1efc0424005800a0202008c401000100160008401000a001c2e585cd06520152002c00700aa0dfc00080230b9617242e680051aea12a41d08435192e03bc008806103c607b40d38d228023008c6ba81c5014a348a002c3b90b92173430e8007069a10d40778001080a008c30a83930742025c2c38d8119a6374c11383a91b52050401480a51a550006008800100be008c30f85cb0b4616a431085c90b9a169c059804d0652091c1c983b908b602548628409093e04bc0028cf91af23294660912319c1001600085cd0b96013402f85a70b46172419483b9012a0bb453c83a107261e5c00b80230c4200cc123861f08b616a405990c5093e07840028053004a10d40778409012e0dfc008807f0272020c02e80610cda31ec90c80028107072c0e28d2a80ff31fc68581cb00c1013602f80010022014c03f804d0b9a172c00383b9069e008c30a861d0106161c25581bf044a3542041c0231b010136000800700a6017c008807f069e02cc68583bd00be00042e485cd086a04340038053002201fc1a7861f0c42185430e81cd002204e400085c90b9a10d4077805f0b4e168c04a8409000e014c03f834f009a05443368691222e334a026c05f0002169c2d185c90b9a0254204800700a6004403f834f19a60dfc000805f000e014c008807f069e36f434990670cf644046508023072e3604008813900a6027402681bf038a34ac2e581ff029a34c46a583ab0f0901fe05980230b96168c2e485cd0b4e35cc680807f06fe0ee404a8435081203bc0868cc9195a36f43498fcd0cf619cc88081b506de3254690814d1a8901fe1de807f01060eac8dc8db2810702cc680807f0812332407a849b0272008c6b9809f009a172406e86a7016a0b0c77e407f80aa001a008c001000e017c02985cb0b4617242e685a70022333c204809501423712008cdd9004635f400385cb0b9a0d341a781cb1b8a36dc0598f2305da0ca46838c9d14f20dfc07a80ac8003017c02980230c2a18741ab835b0b0e00046be8db71bb2027c61f81cb0cea1b8425880231afa089c6d28ceb046e341c16181b28003008c30e86150b0e0d6c1ab83bb068e12c40708227000235cc6ba8d6f05ca0ebc19b9083002202748c18cf88023013405b4001809a027c00083af002236ec6d48a75028a01fa008c3af039600446cd8a75024630fa008c3af013e05140084001813e01346d78dc91b3e30fc0a2867101060004069405f80a6364c05e8cfd011a008c6b6804d0c2a18741ab85871b2e36340e583af044e017c6c3408d817a33f46c980bb00a6172c2e68007011a0ee41948d8b069610246c6408d800e04e40118d6d013e013430f85cb0c4218542e485cd0c3a029c07d840902a636341a58d8b06520e4c1bf808d1b1e44046ac8678817b02ec0d98023026202f408083bb0046057c09840bd804604c42e480bd0966029a05ec023020204c205dc4b106ae001c02991ed09620d5c02980230c3e172c31086150b9a18746628d6d1b163c8c176832914f232440cc837f1a32054c0e281ed0a8102b62518d2681430d2c1dc83291b6d014e02984b106ae020601186150c3a161c2ba8c710b961724225405398da008c62b86150b92173430e80bb0812319c02983af010210d41a3835b0b0e31c46318a75044e1c9462f814501ee028462481b30eba089401680ad18a102062e585cd07760ee40038329010231c205dc10718b502e60118d41037e35ba05bc14501a502d609c8158800b008c0028c8d1906079464440898b9a00c42e485bf187602e43c680c7011102ce2e485cd09663f1a04bc023013e025c64640ad89e625ca052c04b0046172c31085cd0c3a06840a58c4106620e840b040998046188430a822e811b362c1d08c9080ab015406780818102441c633408186920d34631407f8e4a03da011c23d004501c65d1803710ed008e11d85c904de172c0d08d1907ce0a4404c8043043202141558d86800f001c20f80a48037154c1f74007814a109c05280230036001c052808121aa1064466882f0aa200c426584c900e201fc23a8b110b1e2f3a040c0a50036106444b88cd0322132c41780070b92154406c8071124601fc3018475167a10f4682806f034237ac74e8e8305b60b5c07a869e80ff00c444b8191099213542a58b17176a2fcc5dc4071912e064412c86ed006213240ba401b814a006c71080de80cf1a5430687bd022d))) (q (q (ReplayFast.packedGroup 6 0xde015808d02421c44009403380661a0c02a403398421a0c02f402b8ae61a04402822323c500662fc8052802b15741508015047e42741dc8168802b035c1de80190029008e150864f0aba0e5c1d1802b0046180c815801109321cf200cc04101ae0a8411f815d006600648f9850c802b010406b806b0062001c0ae801300a20c240328037002a0072035c15702d50146150864f0aba14dc01183a3047e0a842ae820f0c9e0144035821f027501ae0898ff680a3010406b843480830cf415080410eaa007406b82f900d6004411f82c303c6413c11190c106fa038c29a84f50a7a0b440288367213e06a40614041847e035c150864f067a0254020801109320ef4154902b209e41dc860873c812b04ec6b8811304e5004e009896c8127004c2834091802604f2046c01312e5022600983e6810f004c21f408580260342041c01306050206009820480ff004c07e407d8026206203dc01307c901de00989da80e3004c45340678026230a032c01315a501860098b0c80bf004c580405d8026247a02cc0131215015600989cc80a7004c4bd404d8026264a021c01311b900f600988f4806f004c4ff40358026253a016c01302ba125a00ec9770027013401b8013097e00745d0822507a1004e0298043006a424c02a8031002600dc016803d02ba016402e80e70062424c228802d00be2d8c59b405f805a065c50885551b122c7202ed093005a01745458a451b12292a02ec2ad0f421c1c018805d08be1314532405d949a133c51d4059917e424c018802d166e147c3b74035806e00d400980370ab2014c32780a322ae0ae40484055807600da026c417003900de01b804d008625bc4b5802d0bda2d9c02a805910c60ee42264059879a43c43cc8fa30f361dd401b856912d2179c36b81d9001a241446b91431de501560168043006e01541a8804300aa016401b842880b300b4018803706a101560268037117a153c4b5404d8086013401b896e809b013401b896a809b00b487887a10e0e00f401b801311de133c4298968807b017402a803d006a016201ec05900be00f4386804c80bf013424d8313111a22642aa8bfa80b300dc45080590039017602188a880b3223c449802d0be21e6c3728683030a0c6c051404d809a015601b88a080a70edc00e404d8076227a00fc01f1055012e1828006807f156c3278022807b0034008403988320fe2000c00105a500ae000917c804f000416d4023800218a200fc8ff0196232200ec01d0bd200ec00f8043006200b400485f10f421c1c01184bf0056236c7358b370a9e009a015c02d0be21e84383879b0dca00c40168043063e2cdc015811d11e500ae2a7802b111900a623a8010804700742f48009005a007c01d855900522e642178c4b00963bb417f8039004617c201cc0010af100a600e85e9001200b400f80430076156422885eb0f421c1c01484e5030a00e446d88d9111e237c26788c6807300b402184510bd61e6c372803923b2224201cc02d008611442f587a10e0e00e4016804308a217ac3cd86e5006214543ab8b370a9e23ca01cc8c10057231445f84cf1159009e2f4800911b6416c01f40238f361cdc372879d0b820044524894702aa008c013854f0072236c1218b2480530bfc00e803b003e00b402184510bd61e6c39b86e50bd200242ac83b500b200f40c28c4b065600ac0088a49128e1c34014402b801a11d41ea8393159100a60218ad523b22ca2013c0430e1a29ba011c01100861c34504401f803a007c36e8074803f00742ac907b0bd2001c247802d068a007c0ab84df11f202c200fc01d007621341de401d802601dc00f801d006e0f6c014879b0dca41746ea88ee803b105401b801d0022257c1ed80370e1a25ba00ec01f003a008c00680268053328c5334027806e0f6c4b780270f32328a013c90511de0d7c4b74023879e11cc0ec880b04b5007e20d8023003a007c29285ed07b600dc00681e9077201ea011c3db006e009c4b780230e1a0042013c3b9003f01f400ec077003a00dc00f4023806e257a00ec01d006e257c1ed803712de328c3d1871f0f323e8c2b182a111de008c33180108047000430184751935007601b83db12de01dc016803711de25ac12190f10f361e647d1827d00021bec2e88651054217042b1801d0a062414008875914260abc8eb85390889005e2fc85c70045004600b801112b5009618480068047026c0334017802e004a00ec0010125005e008895b003a00444ad83db12ba17442fc88d302ba00ec0168017005a0b845208283165d005e6bb88b903162272008c41f084e1064018883511a6108c00388eb128a090c6018309001e2552002c9470e9a2352000c0051c3e0002002c00106c200142e480a70002187c31086150c3a0ac4088810502a633f466283bd1b7a0dfc349867b2202430464840058b9617242e683bb0772001c6cb83291b1600b419340018002008c30a861d0a4d000600085c9004a008c0008d6f009a350462f809f017200141a385cb0b9a0b0c11b86df0ce245cc5b48065004e347407780db195500062d480110c420a5400280230c3e18542e4861d0b0e00048ae8425005209cc04c4001804618542d480110c420a5400082bb1f6e0b7c01440118022000400b845920690046000801708b2001401185cb0c421874008821302960edc1ba40118002) (ReplayFast.packedGroup 5 0x109c02380d9001a37dc71b80150236023c24080288043002420f842702be008200fc0090846007a010c00902ce0064213804701b2108c70f8209003f00244478055001e235a006c0090846107c023800d073e0e740004019a14e002200bc14900410056004804704d60054211801c802b00242118009000218941358013008e003c2ae803f20ba0684024802f00710006004826b0026011c00090d503f6005c00c8015026a007c00e80090016003c08d81a100920abc794401d80120154007905c802b002400c8013004e09ac02380d90c9600542c34019801209ac02390d5002e00c402288930356226c4479069004a003c45040178846002200ac2251bd9004e0048423001216ac7f1826b00de002402380d9001e011c03084ae801b002400783288013011c021807100120054006818b00cd00360068009002a0064018801d105a0162006c0710076017c01a8043003a00ec009800900ca0eec0068055004a10e2004c05d0012010c033800b00a6006400b40098016002200ec02b0026152c00e402b8056015a00bc059038e01c2004c009002600742a58043007a003402e801700a500660348063005a010c005803d0032013a034c04300c600f402b829d0c0a00fc01485fd009f0034033804f00e1018e01e800b0086090c033805d00a60aac5a7807080af00742a78066808f10640238013082e015c20c806b00d2011c1dc841b00c501ae034806b167e031c20c8047001a004c00580150512019c041855303ee010a035c0470832003400982ff035e0072023c417008e433c0364047882e01d4190806b008e12340158c4a80d70fdc38d406587761054032843300e200ec00a80130112019c2a980550772021c26e87690dda00f48ec8042809b1574026402f804a00bc49a4065882a107c03f4061808a417402a848a80bf004c0c8804280af0154038400780ae001a02dc05b000d0156294800680a30d3c003401188ba0042026c0ab002901060998014806f11bc03c402d805a01f2006c037082a003201bc08107720036020807b00ee00c400e83cf219a031c01b860b001a1b7402c833b011a0d8c67487771fd6438c021404180ee01ec0068013006201640388043082e001c2948491003900de00580528067108c213806e805f0c1c003400b85d2002a015c00f0011002e00585dd0c860f6c75140219bd6070c74b400b8c86002c11282231829002e010801504de00ac049800a8043010c015808d003a12f401084170252112c0098091010a376c01940218b8e00ac04684bd0b9e190c01885e500420154039804c80431794033802b011a153c01b805f03e600840308565005d)) (q (ReplayFast.packedGroup 4 0x400e80170396085c74d400580120064135804701b2000474f801d1e55000e004801904d6011c06c80011bd6007470a40018012107c004801f0032003c13588230022011c00089f9136e00144f840018012011c00c826b008a000c00a801b000100165f9855b00520012000c009003209ac02380450006005400f89ef0ab6000200dc009003209ac4118011008e0114013801b1119005600480470062003c005801114022ec400a85f909a9000e023889b003e22640048019047e00cc009804103c609ac023804501b2007c16183b700460e7401280031d5637cc329809f047219fa00fc37f004200ac00f82a1213a157411f91c10aca074c01a86bd006d00d6004802b0a9a0084008801904d6208c065802708de003c5e789b6805b004c026401f80120084008801904d6208c065802708de0dfc007801e80570024010846f0022006413588230196003c4dd814314290086023889a800b002400c826b004100060048047003209ac0028011136a043c014842300de0002013c6090b32165c6dc801080432d5c000401f87c604aa00ac9890aa627e2008c88f0012003c00581670846016c00f8021080a0ffc20f88d5084e011c08591471c7a00545668ae90902004401483291586012c71b4015801600242f08fe302ce108c02d841f11aa) (q (ReplayFast.packedGroup 3 0x40098003000a002c007802d213a0104019823f128e15941128ded026a417408d85d9000e00bc01482b30c6a1192003c009008e000400c826b000608fc01980d9213a08946f6801d001a0b0c71b8f4f1ed2016c0038186800b0024001801904d6011c06c800100220b0c007909d006608fc00682251bda4174066801d019600947a78f69030e38da001c009001e450c004800300320684135804701b20004002801d00a2387c6f54005801200640d0826b008e03640088d2d1d42019482e808b1049000e0048019034209ac02380d90022450c002821100063a8409a905d028e2092001c00900060064135804701b2) (ReplayFast.packedGroup 1 0x4003800500050006000850a800f178400440058c920022001c5f500110006004842300120064135804701b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30261 : (runProg 6 (evenMask 217) (s30261,get4 s30261 0) p30261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h78 h84 h87 h90 h91 h104 h107 h108 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s30261 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4197,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1113,(R Z5156 u84 84),Z1113,Z1113⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5784 u117 117),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6779,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z270,Z4853,Z270,Z270⟩,⟨(R Z1469 u30 30),(R Z5299 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2404,Z6044,Z2404,Z2404⟩,⟨Z3382,Z7021,Z3382,Z3382⟩⟩,⟨⟨(R u108 Z579 108),(R (R Z4971 u14 14) u78 78),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1714,(R Z5429 u91 91),Z1714,Z1714⟩,⟨Z2652,Z6318,Z2652,Z2652⟩,⟨Z3596,(R Z7445 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z854 65),(R Z5059 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,(R Z5594 u117 117),Z1931,Z1931⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6526 u116 116),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3818,(R (R Z7768 u28 28) u116 116),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4679 u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R Z5188 u84 84) u117 117),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z5841,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R u126 Z3206 126),Z6818,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u126 Z1541 126),(R Z5341 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6094 u116 116),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3445,(R Z7093 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4990 u14 14) u78 78),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1755,(R Z5467 u91 91),Z1755,Z1755⟩,⟨Z2675,Z6370,Z2675,Z2675⟩,⟨Z3647,(R Z7524 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5080 u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z1963 104),(R Z5649 u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2948 57),Z6576,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4750 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1235,(R Z5214 u91 91),Z1235,Z1235⟩,⟨Z2304,Z5956,Z2304,Z2304⟩,⟨(R u126 Z3291 126),Z6885,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4933 u14 14) u78 78) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1602 u79 79) u91 91),(R Z5366 u90 90),(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨(R u121 Z2541 121),Z6190,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3512,(R Z7213 u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5010 u14 14) u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 Z1799 107),(R (R Z5504 u91 91) u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2741,Z6414,Z2741,Z2741⟩,⟨Z3733,(R Z7589 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z977,(R Z5102 u84 84),Z977,Z977⟩,⟨(R u57 Z2089 57),(R Z5694 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6630,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z3885⟩⟩,⟨⟨⟨Z164,(R Z4798 u90 90),Z164,Z164⟩,⟨Z1359,(R Z5264 u117 117),Z1359,Z1359⟩,⟨Z2347,Z5996,Z2347,Z2347⟩,⟨Z3328,Z6906,Z3328,Z3328⟩⟩,⟨⟨Z493,(R (R (R Z4952 u14 14) u78 78) u91 91),Z493,Z493⟩,⟨Z1658,(R Z5402 u90 90),Z1658,Z1658⟩,⟨(R Z2607 u116 116),Z6250,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3550,(R Z7281 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z808 u72 72) u78 78) u79 79),(R (R Z5037 u14 14) u78 78),(R (R (R Z808 u72 72) u78 78) u79 79),(R (R (R Z808 u72 72) u78 78) u79 79)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5536,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u126 Z2816 126),Z6466,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3776,(R Z7688 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z5132 u84 84),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2141,(R Z5748 u117 117),Z2141,Z2141⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6713,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R (R Z4079 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4291 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1123,(R Z5171 u84 84),Z1123,Z1123⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z5819 u117 117),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u62 Z3182 62),(R Z6791 u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),Z4881,(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨Z1474,(R Z5308 u117 117),Z1474,Z1474⟩,⟨(R Z2423 u43 43),Z6054,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3388,Z7047,Z3388,Z3388⟩⟩,⟨⟨(R u108 Z585 108),(R (R (R Z4975 u14 14) u78 78) u117 117),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1726,(R Z5437 u91 91),Z1726,Z1726⟩,⟨Z2658,Z6340,Z2658,Z2658⟩,⟨Z3613,(R (R Z7451 u28 28) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z873,(R Z5063 u84 84),Z873,Z873⟩,⟨(R Z1945 u40 40),Z5610,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u57 Z2935 57),(R Z6536 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3823,Z7802,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4736 u14 14) u78 78) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1177 87),(R Z5195 u90 90),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u108 Z2279 108),Z5852,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 Z3210 126),Z6833,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4920 u14 14) u78 78) u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1557,(R Z5346 u90 90),Z1557,Z1557⟩,⟨(R u108 (R u104 Z2485 104) 108),(R Z6132 u28 28),(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,⟨Z3470,Z7107,Z3470,Z3470⟩⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u79 79),(R (R Z4995 u14 14) u78 78),(R (R (R Z646 u69 69) u78 78) u79 79),(R (R (R Z646 u69 69) u78 78) u79 79)⟩,⟨Z1759,(R Z5472 u91 91),Z1759,Z1759⟩,⟨Z2682,Z6392,Z2682,Z2682⟩,⟨Z3661,(R Z7537 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5086 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z5658,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),(R Z6594 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4757 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1245 57),Z5227,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2313,Z5970,Z2313,Z2313⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6889,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z450,(R (R (R Z4938 u14 14) u78 78) u90 90),Z450,Z450⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5374 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2556 u117 117),Z6202,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3521,Z7227,Z3521,Z3521⟩⟩,⟨⟨Z764,(R (R Z5015 u14 14) u78 78),Z764,Z764⟩,⟨Z1821,Z5511,Z1821,Z1821⟩,⟨Z2772,Z6424,Z2772,Z2772⟩,⟨Z3739,(R (R Z7595 u28 28) u116 116),Z3739,Z3739⟩⟩,⟨⟨Z986,(R Z5108 u84 84),Z986,Z986⟩,⟨(R u57 Z2102 57),(R Z5704 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6646 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R (R Z4051 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z4811 u91 91),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R Z1365 u28 28),Z5272,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2356 62),Z6004,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3339,(R Z6936 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z519 u43 43),(R (R (R Z4956 u14 14) u78 78) u91 91),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u1 Z1668 1),(R Z5407 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2613,Z6264,Z2613,Z2613⟩,⟨Z3568,(R Z7322 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5042 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1888,Z5561,Z1888,Z1888⟩,⟨Z2839,(R Z6488 u116 116),Z2839,Z2839⟩,⟨Z3783,(R Z7710 u116 116),Z3783,Z3783⟩⟩,⟨⟨Z1080,(R Z5137 u84 84),Z1080,Z1080⟩,⟨(R Z2157 u44 44),Z5766,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3071,Z6733,Z3071,Z3071⟩,(R (R Z4091 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4369,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1127,(R Z5176 u84 84),Z1127,Z1127⟩,⟨(R u107 Z2233 107),Z5826,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3197 126),(R Z6796 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R (R Z4906 u14 14) u78 78) u84 84) u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1485,(R (R Z5321 u90 90) u91 91),Z1485,Z1485⟩,⟨(R u107 Z2428 107),(R Z6062 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3422,Z7073,Z3422,Z3422⟩⟩,⟨⟨(R u108 Z590 108),(R (R Z4980 u14 14) u78 78),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1739,(R Z5443 u91 91),Z1739,Z1739⟩,⟨(R Z2662 u116 116),Z6354,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3618,(R Z7491 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z879,(R (R Z5069 u84 84) u117 117),Z879,Z879⟩,⟨(R Z1950 u40 40),Z5615,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u57 Z2940 57),(R Z6548 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3833,(R Z7832 u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4740 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1203 u23 23),(R Z5202 u90 90),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u108 Z2284 108),(R Z5859 u117 117),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R Z3232 u64 64),Z6848,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4924 u14 14) u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1569,(R Z5353 u90 90),Z1569,Z1569⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6144,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3491,Z7152,Z3491,Z3491⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z5000 u14 14) u78 78),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1763,(R Z5487 u91 91),Z1763,Z1763⟩,⟨Z2723,Z6402,Z2723,Z2723⟩,⟨Z3675,(R Z7564 u116 116),Z3675,Z3675⟩⟩,⟨⟨(R Z940 u23 23),(R (R Z5090 u84 84) u91 91),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u7 Z1996 7),Z5665,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z6604,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4762 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5247,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2320,Z5978,Z2320,Z2320⟩,⟨(R u126 Z3306 126),Z6893,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z463 u14 14),(R (R (R Z4942 u14 14) u78 78) u90 90),(R Z463 u14 14),(R Z463 u14 14)⟩,⟨Z1638,(R (R Z5378 u90 90) u117 117),Z1638,Z1638⟩,⟨Z2573,Z6224,Z2573,Z2573⟩,⟨Z3527,Z7241,Z3527,Z3527⟩⟩,⟨⟨Z778,(R (R Z5020 u14 14) u78 78),Z778,Z778⟩,⟨(R (R Z1844 u40 40) u44 44),Z5516,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u62 Z2789 62),(R Z6442 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3757,(R Z7616 u116 116),Z3757,Z3757⟩⟩,⟨⟨(R Z996 u28 28),(R Z5117 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u121 Z2117 121),Z5715,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),Z6664,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R (R Z4059 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4821,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1443 u90 90) u91 91),Z5285,(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u126 Z2377 126),(R Z6022 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3353,(R Z6957 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z547,(R (R (R Z4961 u14 14) u78 78) u91 91),Z547,Z547⟩,⟨(R u65 Z1694 65),(R Z5419 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2622,(R Z6288 u116 116),Z2622,Z2622⟩,⟨Z3574,(R Z7409 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5047 u14 14) u78 78) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,(R Z5573 u117 117),Z1897,Z1897⟩,⟨(R (R Z2850 u23 23) u56 56),Z6500,(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,⟨Z3800,(R Z7734 u28 28),Z3800,Z3800⟩⟩,⟨⟨(R Z1097 u30 30),(R Z5142 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2162 u44 44),Z5772,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z6738 u28 28),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,(R (R Z4103 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4539 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5182 u84 84),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z5834 u117 117),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u126 Z3202 126),(R Z6808 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4910 u14 14) u78 78) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1498,(R Z5333 u90 90),Z1498,Z1498⟩,⟨(R (R Z2451 u79 79) u103 103),Z6076,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3428,Z7083,Z3428,Z3428⟩⟩,⟨⟨Z599,(R (R Z4985 u14 14) u78 78),Z599,Z599⟩,⟨Z1749,(R Z5453 u91 91),Z1749,Z1749⟩,⟨Z2668,(R Z6362 u28 28),Z2668,Z2668⟩,⟨Z3633,(R Z7512 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z887,(R (R Z5075 u84 84) u90 90),Z887,Z887⟩,⟨Z1957,(R Z5639 u117 117),Z1957,Z1957⟩,⟨(R u57 Z2944 57),(R Z6566 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4745 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1208 u56 56),(R Z5207 u90 90),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2297,Z5906,Z2297,Z2297⟩,⟨Z3258,(R Z6867 u116 116),Z3258,Z3258⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4929 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u87 Z1581 87),(R (R Z5359 u90 90) u117 117),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R u57 Z2509 57),Z6172,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3503,(R Z7200 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5005 u14 14) u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,(R Z5498 u91 91),Z1788,Z1788⟩,⟨Z2732,(R Z6409 u28 28),Z2732,Z2732⟩,⟨Z3710,Z7579,Z3710,Z3710⟩⟩,⟨⟨Z971,(R (R Z5097 u84 84) u91 91),Z971,Z971⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z5683 u117 117),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u121 Z2962 121),Z6620,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z3880⟩⟩,⟨⟨⟨Z158,Z4778,Z158,Z158⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5254 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2336,Z5988,Z2336,Z2336⟩,⟨Z3322,(R Z6899 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R (R Z4947 u14 14) u78 78) u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1649,(R Z5395 u90 90),Z1649,Z1649⟩,⟨Z2582,Z6236,Z2582,Z2582⟩,⟨Z3534,Z7272,Z3534,Z3534⟩⟩,⟨⟨Z783,(R (R (R Z5032 u14 14) u78 78) u117 117),Z783,Z783⟩,⟨(R u104 Z1851 104),Z5525,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6452,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3762,(R Z7645 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R Z1046 u23 23),(R Z5125 u84 84),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5741,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3031 57),(R Z6702 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4067 u14 14) u78 78)⟩⟩,⟨⟨⟨Z247,Z4838,Z247,Z247⟩,⟨Z1447,Z5291,Z1447,Z1447⟩,⟨(R u126 Z2388 126),Z6032,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3372,(R Z6990 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4966 u14 14) u78 78),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z1703 65),(R Z5424 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2631,Z6306,Z2631,Z2631⟩,⟨Z3589,(R Z7424 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5053 u14 14) u78 78) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z5583 u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u87 Z2869 87),Z6510,(R u87 Z2869 87),(R u87 Z2869 87)⟩,⟨Z3806,(R Z7740 u28 28),Z3806,Z3806⟩⟩,⟨⟨Z1103,(R Z5151 u84 84),Z1103,Z1103⟩,⟨Z2187,Z5777,Z2187,Z2187⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6751,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4123 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4211,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1114,(R Z5165 u84 84),Z1114,Z1114⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z5785 u117 117),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6780,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z271 u14 14),Z4857,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1470 u30 30),Z5301,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2409,Z6046,Z2409,Z2409⟩,⟨Z3384,Z7039,Z3384,Z3384⟩⟩,⟨⟨Z580,(R (R Z4972 u14 14) u78 78),Z580,Z580⟩,⟨Z1715,(R Z5430 u91 91),Z1715,Z1715⟩,⟨Z2655,Z6324,Z2655,Z2655⟩,⟨Z3609,(R Z7446 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z856 65),(R Z5060 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1933,Z5597,Z1933,Z1933⟩,⟨(R u120 (R u104 Z2920 104) 120),(R Z6528 u116 116),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,⟨Z3820,Z7769,Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4733 u14 14) u78 78) u84 84),Z35,Z35⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R Z5189 u84 84) u117 117),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5845,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u126 Z3207 126),(R Z6829 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z387,(R (R (R Z4916 u14 14) u78 78) u84 84),Z387,Z387⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5342 u90 90),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6100,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3446,Z7096,Z3446,Z3446⟩⟩,⟨⟨(R Z623 u14 14),(R (R Z4991 u14 14) u78 78),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1756,(R Z5468 u91 91),Z1756,Z1756⟩,⟨Z2676,Z6374,Z2676,Z2676⟩,⟨Z3649,(R Z7525 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5081 u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1965 104),Z5652,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2949 121),Z6580,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4751 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 Z1239 57),(R Z5216 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2306,Z5960,Z2306,Z2306⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6886,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4935 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1606,(R Z5367 u90 90),Z1606,Z1606⟩,⟨(R u121 Z2542 121),Z6192,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3515,Z7214,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5011 u14 14) u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u107 Z1805 107),(R (R Z5505 u91 91) u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2743,Z6416,Z2743,Z2743⟩,⟨Z3735,(R Z7590 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z980,(R Z5103 u84 84),Z980,Z980⟩,⟨(R u57 Z2091 57),Z5696,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6632,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z3886⟩⟩,⟨⟨⟨Z165,(R Z4799 u91 91),Z165,Z165⟩,⟨Z1360,Z5266,Z1360,Z1360⟩,⟨Z2348,Z5998,Z2348,Z2348⟩,⟨Z3331,Z6910,Z3331,Z3331⟩⟩,⟨⟨Z514,(R (R (R Z4953 u14 14) u78 78) u91 91),Z514,Z514⟩,⟨Z1659,(R Z5403 u90 90),Z1659,Z1659⟩,⟨(R Z2608 u116 116),Z6252,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3563,Z7282,Z3563,Z3563⟩⟩,⟨⟨(R (R Z809 u72 72) u79 79),(R (R (R Z5038 u14 14) u78 78) u117 117),(R (R Z809 u72 72) u79 79),(R (R Z809 u72 72) u79 79)⟩,⟨Z1871,(R Z5538 u117 117),Z1871,Z1871⟩,⟨(R u126 Z2818 126),Z6468,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3778,(R Z7690 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z1076,(R Z5133 u84 84),Z1076,Z1076⟩,⟨Z2143,(R Z5749 u117 117),Z2143,Z2143⟩,⟨(R u121 Z3055 121),Z6717,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4081 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4313 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1124,(R Z5172 u84 84),Z1124,Z1124⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5821,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u62 Z3191 62),Z6793,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4899 u117 117),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1476,(R Z5309 u117 117),Z1476,Z1476⟩,⟨Z2425,Z6056,Z2425,Z2425⟩,⟨Z3390,(R Z7051 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u108 Z587 108),(R (R Z4977 u14 14) u78 78),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1729,(R (R Z5439 u91 91) u117 117),Z1729,Z1729⟩,⟨Z2659,(R Z6342 u116 116),Z2659,Z2659⟩,⟨Z3614,(R Z7466 u116 116),Z3614,Z3614⟩⟩,⟨⟨Z875,(R Z5065 u84 84),Z875,Z875⟩,⟨(R Z1946 u40 40),Z5611,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u57 Z2936 57),(R Z6538 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3824,Z7820,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4737 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1182,(R Z5196 u90 90),Z1182,Z1182⟩,⟨(R u108 Z2280 108),Z5855,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3211,(R Z6837 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4921 u14 14) u78 78) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1560,(R Z5347 u90 90),Z1560,Z1560⟩,⟨(R u104 Z2489 104),Z6134,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3471,Z7120,Z3471,Z3471⟩⟩,⟨⟨(R (R (R Z647 u69 69) u78 78) u79 79),(R (R Z4996 u14 14) u78 78),(R (R (R Z647 u69 69) u78 78) u79 79),(R (R (R Z647 u69 69) u78 78) u79 79)⟩,⟨Z1760,(R Z5481 u91 91),Z1760,Z1760⟩,⟨Z2686,(R Z6394 u116 116),Z2686,Z2686⟩,⟨Z3663,(R Z7544 u116 116),Z3663,Z3663⟩⟩,⟨⟨Z917,(R (R Z5087 u84 84) u90 90),Z917,Z917⟩,⟨(R u7 Z1992 7),(R Z5659 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),(R Z6596 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4758 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1248 57),(R Z5231 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2316,Z5972,Z2316,Z2316⟩,⟨(R u126 Z3303 126),Z6890,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z456,(R (R (R Z4939 u14 14) u78 78) u90 90),Z456,Z456⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5375 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z6208,Z2560,Z2560⟩,⟨Z3522,Z7231,Z3522,Z3522⟩⟩,⟨⟨Z768,(R (R Z5016 u14 14) u78 78),Z768,Z768⟩,⟨Z1822,Z5513,Z1822,Z1822⟩,⟨(R u62 Z2777 62),Z6426,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3741,(R Z7596 u28 28),Z3741,Z3741⟩⟩,⟨⟨Z989,(R (R Z5111 u84 84) u117 117),Z989,Z989⟩,⟨(R Z2105 u43 43),Z5707,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6648 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4053 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z4812 u91 91),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1439,(R Z5273 u117 117),Z1439,Z1439⟩,⟨(R u62 Z2360 62),Z6008,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3341,Z6947,Z3341,Z3341⟩⟩,⟨⟨(R u107 Z523 107),(R (R (R Z4958 u14 14) u78 78) u91 91),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u1 Z1672 1),(R (R Z5408 u90 90) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2617,Z6268,Z2617,Z2617⟩,⟨Z3569,(R Z7353 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5043 u14 14) u78 78) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,(R Z5562 u117 117),Z1893,Z1893⟩,⟨Z2842,Z6492,Z2842,Z2842⟩,⟨Z3784,Z7712,Z3784,Z3784⟩⟩,⟨⟨Z1082,(R Z5138 u84 84),Z1082,Z1082⟩,⟨(R Z2159 u44 44),Z5767,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6734,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,(R (R Z4095 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4405 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1128,(R Z5178 u84 84),Z1128,Z1128⟩,⟨(R u107 Z2241 107),Z5827,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3199 126),Z6800,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4907 u14 14) u78 78) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1495,(R (R Z5326 u90 90) u91 91),Z1495,Z1495⟩,⟨Z2430,Z6068,Z2430,Z2430⟩,⟨Z3424,Z7076,Z3424,Z3424⟩⟩,⟨⟨(R u108 Z591 108),(R (R Z4981 u14 14) u78 78),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1741,(R Z5444 u91 91),Z1741,Z1741⟩,⟨(R Z2663 u116 116),Z6356,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3619,(R Z7499 u116 116),Z3619,Z3619⟩⟩,⟨⟨Z881,(R Z5071 u84 84),Z881,Z881⟩,⟨(R u104 Z1951 104),Z5616,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2941 57),(R Z6558 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4741 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1205 u23 23) u56 56),(R Z5203 u90 90),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R u108 Z2287 108),Z5862,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R Z3233 u64 64),Z6849,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4925 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1574 u23 23),(R Z5355 u90 90),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6162 u116 116),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3498,(R Z7161 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5001 u14 14) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1764,(R Z5488 u91 91),Z1764,Z1764⟩,⟨Z2726,Z6404,Z2726,Z2726⟩,⟨Z3677,(R Z7566 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R Z942 u23 23),(R (R Z5092 u84 84) u91 91),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u7 Z1997 7),Z5666,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2958 121),Z6606,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4763 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5248,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2326,Z5980,Z2326,Z2326⟩,⟨Z3318,Z6894,Z3318,Z3318⟩⟩,⟨⟨Z470,(R (R (R Z4944 u14 14) u78 78) u90 90),Z470,Z470⟩,⟨Z1639,(R Z5380 u90 90),Z1639,Z1639⟩,⟨Z2576,(R Z6226 u116 116),Z2576,Z2576⟩,⟨Z3530,Z7242,Z3530,Z3530⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z5029 u14 14) u78 78),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u104 Z1845 104),(R Z5517 u117 117),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u62 Z2790 62),(R Z6444 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3758,Z7617,Z3758,Z3758⟩⟩,⟨⟨Z1023,(R Z5119 u84 84),Z1023,Z1023⟩,⟨(R u121 Z2119 121),Z5726,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),(R Z6666 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4061 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4825,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z5286,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2380 126),(R Z6024 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3355,(R Z6961 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z548,(R (R (R (R Z4962 u14 14) u78 78) u91 91) u117 117),Z548,Z548⟩,⟨(R u65 Z1695 65),(R Z5420 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2623,Z6292,Z2623,Z2623⟩,⟨Z3575,Z7412,Z3575,Z3575⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5049 u14 14) u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1902,Z5576,Z1902,Z1902⟩,⟨(R u120 Z2856 120),Z6502,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3801,(R Z7735 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R Z1098 u30 30),(R (R Z5144 u84 84) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2171,Z5773,Z2171,Z2171⟩,⟨(R u108 Z3107 108),Z6740,(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R (R (R Z4107 u14 14) u78 78) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4567,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5183 u84 84) u117 117),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z5837,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨(R u126 Z3203 126),Z6809,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1499,(R (R Z5336 u90 90) u117 117),Z1499,Z1499⟩,⟨Z2454,Z6080,Z2454,Z2454⟩,⟨Z3430,Z7084,Z3430,Z3430⟩⟩,⟨⟨Z615,(R (R Z4986 u14 14) u78 78),Z615,Z615⟩,⟨Z1750,(R Z5458 u91 91),Z1750,Z1750⟩,⟨Z2669,(R Z6363 u28 28),Z2669,Z2669⟩,⟨Z3642,Z7516,Z3642,Z3642⟩⟩,⟨⟨Z897,(R (R Z5076 u84 84) u90 90),Z897,Z897⟩,⟨Z1959,Z5641,Z1959,Z1959⟩,⟨(R u57 Z2945 57),Z6570,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4746 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u120 (R u87 Z1212 87) 120),(R Z5208 u91 91),(R u120 (R u87 Z1212 87) 120),(R u120 (R u87 Z1212 87) 120)⟩,⟨Z2299,(R Z5915 u28 28),Z2299,Z2299⟩,⟨Z3259,(R Z6872 u116 116),Z3259,Z3259⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4930 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1583,(R Z5362 u90 90),Z1583,Z1583⟩,⟨(R u57 Z2512 57),Z6176,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3505,Z7203,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5006 u14 14) u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1789 u43 43),(R (R Z5499 u91 91) u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2735,(R Z6410 u28 28),Z2735,Z2735⟩,⟨Z3712,Z7581,Z3712,Z3712⟩⟩,⟨⟨Z973,(R (R (R Z5098 u84 84) u91 91) u117 117),Z973,Z973⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5685,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u121 Z2963 121),(R Z6622 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z3881⟩⟩,⟨⟨⟨Z161,Z4782,Z161,Z161⟩,⟨Z1352,Z5257,Z1352,Z1352⟩,⟨Z2342,(R Z5990 u28 28),Z2342,Z2342⟩,⟨Z3323,Z6900,Z3323,Z3323⟩⟩,⟨⟨(R Z490 u90 90),(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1650,(R Z5397 u90 90),Z1650,Z1650⟩,⟨Z2585,Z6240,Z2585,Z2585⟩,⟨Z3545,Z7275,Z3545,Z3545⟩⟩,⟨⟨Z803,(R (R Z5034 u14 14) u78 78),Z803,Z803⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5527,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6454 u28 28),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3763,Z7667,Z3763,Z3763⟩⟩,⟨⟨(R Z1049 u23 23),(R Z5126 u84 84),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u121 Z2126 121),Z5742,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),(R Z6704 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4069 u14 14) u78 78)⟩⟩,⟨⟨⟨Z259,Z4839,Z259,Z259⟩,⟨Z1458,Z5292,Z1458,Z1458⟩,⟨(R u126 Z2391 126),Z6034,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3373,(R Z6992 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u108 Z576 108),(R (R Z4967 u14 14) u78 78),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u65 Z1704 65),(R Z5425 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,Z6308,Z2632,Z2632⟩,⟨Z3591,(R Z7434 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5056 u14 14) u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5586,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u120 Z2908 120),Z6512,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3808,(R (R Z7746 u28 28) u116 116),Z3808,Z3808⟩⟩,⟨⟨Z1104,(R Z5152 u84 84),Z1104,Z1104⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5778,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6753,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4231,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1119,(R (R Z5168 u84 84) u117 117),Z1119,Z1119⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5788,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6782,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z292,Z4858,Z292,Z292⟩,⟨(R Z1471 u30 30),Z5302,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2411,Z6048,Z2411,Z2411⟩,⟨Z3385,Z7042,Z3385,Z3385⟩⟩,⟨⟨(R u108 Z581 108),(R (R Z4973 u14 14) u78 78),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1723,(R Z5431 u91 91),Z1723,Z1723⟩,⟨Z2656,Z6328,Z2656,Z2656⟩,⟨Z3610,(R Z7447 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z864,(R Z5061 u84 84),Z864,Z864⟩,⟨Z1942,Z5602,Z1942,Z1942⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6532,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩,⟨Z3821,(R Z7774 u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4734 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5192 u84 84),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z5848 u117 117),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R u126 Z3208 126),Z6830,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,(R Z5344 u90 90),Z1553,Z1553⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),Z6126,(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3447,(R Z7097 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z625,(R (R Z4992 u14 14) u78 78),Z625,Z625⟩,⟨Z1757,(R (R Z5469 u91 91) u117 117),Z1757,Z1757⟩,⟨Z2680,Z6380,Z2680,Z2680⟩,⟨Z3651,(R (R Z7529 u28 28) u116 116),Z3651,Z3651⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5082 u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z1966 104),Z5653,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2951 121),Z6590,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4752 u84 84) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 Z1242 57),(R (R Z5218 u91 91) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2308,Z5964,Z2308,Z2308⟩,⟨(R u126 Z3293 126),Z6887,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z436,(R (R Z4936 u14 14) u78 78),Z436,Z436⟩,⟨Z1614,(R (R Z5369 u90 90) u117 117),Z1614,Z1614⟩,⟨(R u121 Z2547 121),(R Z6194 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3517,(R Z7217 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5013 u14 14) u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5508 u91 91),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2744,Z6418,Z2744,Z2744⟩,⟨Z3737,(R Z7591 u28 28),Z3737,Z3737⟩⟩,⟨⟨Z982,(R Z5104 u84 84),Z982,Z982⟩,⟨(R u57 Z2093 57),Z5700,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6642,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z3973 u14 14) u78 78)⟩⟩,⟨⟨⟨Z166,(R Z4800 u91 91),Z166,Z166⟩,⟨(R Z1363 u28 28),Z5267,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2351 62),Z6000,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3333,Z6911,Z3333,Z3333⟩⟩,⟨⟨(R Z515 u43 43),(R (R (R Z4954 u14 14) u78 78) u91 91),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u1 Z1663 1),(R (R Z5404 u90 90) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,(R Z6256 u28 28),Z2611,Z2611⟩,⟨Z3564,(R Z7292 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R (R Z810 u72 72) u78 78),(R (R Z5040 u14 14) u78 78),(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨Z1879,Z5545,Z1879,Z1879⟩,⟨Z2825,Z6472,Z2825,Z2825⟩,⟨Z3780,(R (R Z7695 u28 28) u116 116),Z3780,Z3780⟩⟩,⟨⟨Z1077,(R (R Z5134 u84 84) u117 117),Z1077,Z1077⟩,⟨Z2145,Z5762,Z2145,Z2145⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6719,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R (R Z4083 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4347 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1125,(R Z5173 u84 84),Z1125,Z1125⟩,⟨(R u107 Z2226 107),Z5822,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6794,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z4904 u14 14) u78 78) u84 84),(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,⟨Z1479,(R (R Z5313 u90 90) u91 91),Z1479,Z1479⟩,⟨(R Z2426 u43 43),Z6058,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3413,Z7071,Z3413,Z3413⟩⟩,⟨⟨(R u108 Z588 108),(R (R Z4978 u14 14) u78 78),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1734,(R Z5441 u91 91),Z1734,Z1734⟩,⟨(R Z2660 u116 116),Z6348,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3615,(R Z7477 u116 116),Z3615,Z3615⟩⟩,⟨⟨Z877,(R Z5066 u84 84),Z877,Z877⟩,⟨(R Z1948 u40 40),Z5612,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u57 Z2938 57),(R Z6542 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3825,Z7822,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4738 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1193,(R Z5197 u90 90),Z1193,Z1193⟩,⟨(R u108 Z2281 108),Z5856,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3229,(R Z6839 u28 28),Z3229,Z3229⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4922 u14 14) u78 78) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1563,(R Z5350 u90 90),Z1563,Z1563⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6138,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3472,(R Z7126 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u79 79),(R (R Z4997 u14 14) u78 78),(R (R (R Z649 u69 69) u78 78) u79 79),(R (R (R Z649 u69 69) u78 78) u79 79)⟩,⟨Z1761,(R Z5483 u91 91),Z1761,Z1761⟩,⟨(R Z2692 u56 56),(R Z6395 u116 116),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3665,Z7546,Z3665,Z3665⟩⟩,⟨⟨Z926,(R (R Z5088 u84 84) u91 91),Z926,Z926⟩,⟨(R u7 Z1993 7),Z5661,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z6600,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4760 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1279 121),Z5234,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2318,Z5974,Z2318,Z2318⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6891 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z460,(R (R (R Z4940 u14 14) u78 78) u90 90),Z460,Z460⟩,⟨Z1633,(R Z5376 u90 90),Z1633,Z1633⟩,⟨Z2567,Z6212,Z2567,Z2567⟩,⟨Z3524,Z7232,Z3524,Z3524⟩⟩,⟨⟨Z775,(R (R (R Z5017 u14 14) u78 78) u117 117),Z775,Z775⟩,⟨Z1828,Z5514,Z1828,Z1828⟩,⟨(R u62 Z2780 62),Z6428,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3754,(R Z7603 u116 116),Z3754,Z3754⟩⟩,⟨⟨(R Z992 u28 28),(R Z5113 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5711,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6650,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4055 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z4813,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z5275,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2362 62),Z6018,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3351,Z6948,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z540 u67 67) u79 79) u91 91),(R (R (R Z4959 u14 14) u78 78) u91 91),(R (R (R Z540 u67 67) u79 79) u91 91),(R (R (R Z540 u67 67) u79 79) u91 91)⟩,⟨(R u65 Z1689 65),(R (R Z5413 u90 90) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,Z6272,Z2619,Z2619⟩,⟨Z3570,Z7398,Z3570,Z3570⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5045 u14 14) u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1894,Z5565,Z1894,Z1894⟩,⟨(R (R Z2848 u23 23) u56 56),(R Z6494 u28 28),(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,⟨Z3786,(R Z7716 u116 116),Z3786,Z3786⟩⟩,⟨⟨Z1088,(R Z5140 u84 84),Z1088,Z1088⟩,⟨(R Z2160 u44 44),Z5768,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6735,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4097 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4499 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5179 u84 84) u117 117),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z5828 u117 117),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 Z3200 126),(R Z6804 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R (R Z4908 u14 14) u78 78) u84 84),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1496,(R Z5327 u90 90),Z1496,Z1496⟩,⟨(R u107 Z2433 107),Z6070,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3425,(R Z7080 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u108 Z592 108),(R (R Z4983 u14 14) u78 78),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1744,(R Z5449 u91 91),Z1744,Z1744⟩,⟨(R Z2664 u116 116),Z6358,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3620,(R Z7502 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z882,(R Z5072 u84 84),Z882,Z882⟩,⟨(R u104 Z1952 104),Z5631,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 Z2942 57),(R Z6560 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4743 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1206 u23 23) u56 56),(R (R Z5204 u90 90) u117 117),(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨(R u108 Z2294 108),(R Z5871 u117 117),(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨(R Z3234 u64 64),(R Z6854 u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4926 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1577 u23 23),(R Z5357 u90 90),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R u104 Z2500 104),(R Z6164 u116 116),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3500,Z7191,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5002 u14 14) u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,(R Z5492 u91 91),Z1765,Z1765⟩,⟨Z2729,Z6406,Z2729,Z2729⟩,⟨Z3703,(R Z7568 u28 28),Z3703,Z3703⟩⟩,⟨⟨(R Z943 u23 23),(R (R Z5095 u84 84) u91 91),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u104 Z2067 104),(R Z5668 u117 117),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z2959 121),Z6608,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z3878⟩⟩,⟨⟨⟨Z141,(R Z4768 u90 90),Z141,Z141⟩,⟨(R (R Z1311 u28 28) u30 30),Z5252,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2330,Z5984,Z2330,Z2330⟩,⟨Z3319,Z6895,Z3319,Z3319⟩⟩,⟨⟨Z481,(R (R (R Z4945 u14 14) u78 78) u90 90),Z481,Z481⟩,⟨Z1643,(R Z5381 u90 90),Z1643,Z1643⟩,⟨Z2579,Z6230,Z2579,Z2579⟩,⟨Z3531,(R Z7248 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z5030 u14 14) u78 78),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u108 Z1846 108),Z5519,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u62 Z2792 62),Z6448,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3759,Z7620,Z3759,Z3759⟩⟩,⟨⟨Z1032,(R Z5121 u84 84),Z1032,Z1032⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5732,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3022 57),(R Z6668 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4063 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4828,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1445 u84 84) u91 91),Z5287,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u126 Z2382 126),Z6028,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3357,Z6976,Z3357,Z3357⟩⟩,⟨⟨Z551,(R (R (R Z4964 u14 14) u78 78) u91 91),Z551,Z551⟩,⟨(R u65 Z1698 65),(R Z5421 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2626,Z6300,Z2626,Z2626⟩,⟨Z3578,(R Z7413 u28 28),Z3578,Z3578⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5050 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5577 u117 117),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u120 (R u87 Z2858 87) 120),Z6506,(R u120 (R u87 Z2858 87) 120),(R u120 (R u87 Z2858 87) 120)⟩,⟨Z3803,(R Z7738 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R Z1101 u30 30),(R Z5146 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u108 Z2173 108),Z5774,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3119 u116 116),Z6742,(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R (R Z4115 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4575 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5185 u84 84),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5838,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 Z3204 126),Z6811,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4913 u14 14) u78 78) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u126 Z1530 126),(R Z5339 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2458,Z6090,Z2458,Z2458⟩,⟨Z3437,(R Z7085 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z618,(R (R (R Z4987 u14 14) u78 78) u117 117),Z618,Z618⟩,⟨Z1752,(R (R Z5460 u91 91) u117 117),Z1752,Z1752⟩,⟨Z2670,Z6366,Z2670,Z2670⟩,⟨Z3644,(R Z7520 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z909,(R (R Z5077 u84 84) u90 90),Z909,Z909⟩,⟨(R u104 Z1961 104),Z5642,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z2946 57),Z6572,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4747 u14 14) u78 78) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u120 (R u87 Z1217 87) 120),(R Z5210 u91 91),(R u120 (R u87 Z1217 87) 120),(R u120 (R u87 Z1217 87) 120)⟩,⟨Z2300,Z5930,Z2300,Z2300⟩,⟨Z3260,(R Z6881 u116 116),Z3260,Z3260⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4931 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u87 Z1588 87),(R Z5363 u90 90),(R u87 Z1588 87),(R u87 Z1588 87)⟩,⟨(R u57 Z2518 57),Z6184,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3506,Z7204,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5007 u14 14) u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1790 u43 43),(R Z5501 u91 91),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2738,(R Z6411 u28 28),Z2738,Z2738⟩,⟨Z3713,(R Z7586 u116 116),Z3713,Z3713⟩⟩,⟨⟨Z974,(R (R Z5100 u84 84) u91 91),Z974,Z974⟩,⟨(R u104 (R (R Z2078 u72 72) u103 103) 104),(R Z5689 u117 117),(R u104 (R (R Z2078 u72 72) u103 103) 104),(R u104 (R (R Z2078 u72 72) u103 103) 104)⟩,⟨(R u121 Z2964 121),(R Z6624 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z3882⟩⟩,⟨⟨⟨Z162,(R Z4788 u90 90),Z162,Z162⟩,⟨Z1353,Z5258,Z1353,Z1353⟩,⟨Z2344,(R Z5992 u28 28),Z2344,Z2344⟩,⟨Z3325,Z6903,Z3325,Z3325⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R (R Z4950 u14 14) u78 78) u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1654,(R Z5398 u90 90),Z1654,Z1654⟩,⟨Z2586,Z6244,Z2586,Z2586⟩,⟨Z3546,Z7277,Z3546,Z3546⟩⟩,⟨⟨(R (R (R Z805 u72 72) u78 78) u79 79),(R (R Z5035 u14 14) u78 78),(R (R (R Z805 u72 72) u78 78) u79 79),(R (R (R Z805 u72 72) u78 78) u79 79)⟩,⟨(R u104 Z1857 104),Z5531,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6460,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3764,Z7672,Z3764,Z3764⟩⟩,⟨⟨(R u87 Z1051 87),(R Z5127 u84 84),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u121 Z2128 121),(R Z5743 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3045 121),Z6708,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4071 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z268 u14 14),Z4843,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1459,Z5296,Z1459,Z1459⟩,⟨Z2401,Z6040,Z2401,Z2401⟩,⟨Z3375,(R Z6994 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z577,(R (R Z4968 u14 14) u78 78),Z577,Z577⟩,⟨Z1706,(R Z5426 u91 91),Z1706,Z1706⟩,⟨Z2635,(R Z6310 u28 28),Z2635,Z2635⟩,⟨Z3593,(R Z7442 u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5057 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5592,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6522,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩,⟨Z3809,(R (R Z7752 u28 28) u116 116),Z3809,Z3809⟩⟩,⟨⟨Z1107,(R (R Z5153 u84 84) u117 117),Z1107,Z1107⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z5779 u117 117),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6754 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4131 u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4239 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1121,(R Z5170 u84 84),Z1121,Z1121⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5817,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u62 Z3181 62),(R Z6783 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),Z4867,(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨(R Z1472 u30 30),(R Z5303 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2415,Z6052,Z2415,Z2415⟩,⟨Z3386,(R Z7043 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u108 Z582 108),(R (R Z4974 u14 14) u78 78),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1724,(R Z5435 u91 91),Z1724,Z1724⟩,⟨Z2657,Z6338,Z2657,Z2657⟩,⟨Z3611,(R Z7450 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z866,(R Z5062 u84 84),Z866,Z866⟩,⟨Z1943,Z5609,Z1943,Z1943⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z6534 u28 28),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩,⟨Z3822,(R Z7780 u116 116),Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4735 u14 14) u78 78) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R Z5193 u90 90) u91 91),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z5849 u117 117),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R u126 Z3209 126),Z6832,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4919 u14 14) u78 78) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1554,(R Z5345 u90 90),Z1554,Z1554⟩,⟨(R (R (R Z2480 u40 40) u44 44) u64 64),(R Z6130 u28 28),(R (R (R Z2480 u40 40) u44 44) u64 64),(R (R (R Z2480 u40 40) u44 44) u64 64)⟩,⟨Z3469,(R Z7105 u116 116),Z3469,Z3469⟩⟩,⟨⟨Z644,(R (R Z4994 u14 14) u78 78),Z644,Z644⟩,⟨Z1758,(R Z5471 u91 91),Z1758,Z1758⟩,⟨Z2681,Z6390,Z2681,Z2681⟩,⟨Z3656,(R Z7530 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5083 u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1975,Z5657,Z1975,Z1975⟩,⟨(R u121 Z2952 121),Z6592,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4756 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1244 57),Z5222,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2310,Z5968,Z2310,Z2310⟩,⟨(R u126 Z3294 126),Z6888,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z440,(R (R (R (R Z4937 u14 14) u78 78) u90 90) u91 91),Z440,Z440⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5372 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6200,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3519,Z7226,Z3519,Z3519⟩⟩,⟨⟨Z758,(R (R Z5014 u14 14) u78 78),Z758,Z758⟩,⟨Z1818,Z5509,Z1818,Z1818⟩,⟨Z2745,Z6422,Z2745,Z2745⟩,⟨Z3738,(R Z7594 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z983,(R Z5107 u84 84),Z983,Z983⟩,⟨(R u57 Z2100 57),(R Z5703 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6644,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z3975 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),(R (R Z4809 u91 91) u117 117),(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨(R Z1364 u28 28),Z5271,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2354 62),Z6002,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3337,Z6916,Z3337,Z3337⟩⟩,⟨⟨(R Z518 u43 43),(R (R (R Z4955 u14 14) u78 78) u91 91),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u1 Z1666 1),(R Z5406 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2612 u116 116),Z6260,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3566,(R Z7297 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z811,(R (R Z5041 u14 14) u78 78),Z811,Z811⟩,⟨Z1885,(R Z5547 u117 117),Z1885,Z1885⟩,⟨Z2836,Z6484,Z2836,Z2836⟩,⟨Z3782,(R Z7703 u116 116),Z3782,Z3782⟩⟩,⟨⟨Z1079,(R Z5136 u84 84),Z1079,Z1079⟩,⟨Z2154,Z5763,Z2154,Z2154⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6720,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R (R Z4089 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4367 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1126,(R (R Z5174 u84 84) u117 117),Z1126,Z1126⟩,⟨(R u107 Z2232 107),(R Z5824 u117 117),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3195 126),Z6795,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨Z1484,(R (R Z5315 u90 90) u91 91),Z1484,Z1484⟩,⟨(R Z2427 u43 43),Z6060,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3415,(R Z7072 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z589,(R (R Z4979 u14 14) u78 78),Z589,Z589⟩,⟨Z1735,(R Z5442 u91 91),Z1735,Z1735⟩,⟨(R Z2661 u116 116),Z6352,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3616,Z7490,Z3616,Z3616⟩⟩,⟨⟨Z878,(R Z5067 u84 84),Z878,Z878⟩,⟨Z1949,(R Z5613 u117 117),Z1949,Z1949⟩,⟨(R u57 Z2939 57),(R Z6546 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3830,Z7831,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4739 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1194,(R Z5201 u90 90),Z1194,Z1194⟩,⟨(R u108 Z2283 108),(R Z5858 u117 117),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3231,(R (R Z6846 u28 28) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4923 u14 14) u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1566,(R Z5352 u90 90),Z1566,Z1566⟩,⟨(R u104 Z2495 104),Z6139,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3489,(R Z7128 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R (R (R Z4998 u14 14) u78 78) u117 117),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1762,(R (R Z5484 u91 91) u117 117),Z1762,Z1762⟩,⟨Z2722,Z6400,Z2722,Z2722⟩,⟨Z3671,Z7551,Z3671,Z3671⟩⟩,⟨⟨(R Z938 u23 23),(R (R Z5089 u84 84) u91 91),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u7 Z1995 7),Z5662,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z6602,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4761 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1280 121),Z5241,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2319,Z5976,Z2319,Z2319⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6892,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4941 u14 14) u78 78) u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1637,(R Z5377 u90 90),Z1637,Z1637⟩,⟨Z2570,Z6222,Z2570,Z2570⟩,⟨Z3525,Z7237,Z3525,Z3525⟩⟩,⟨⟨Z777,(R (R Z5019 u14 14) u78 78),Z777,Z777⟩,⟨Z1834,Z5515,Z1834,Z1834⟩,⟨(R u62 Z2781 62),Z6440,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3756,(R Z7610 u116 116),Z3756,Z3756⟩⟩,⟨⟨(R Z995 u28 28),(R Z5114 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u121 Z2115 121),(R Z5713 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,Z6652,Z3018,Z3018⟩,(R (R (R Z4057 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u84 84),Z4815,(R (R (R Z192 u67 67) u72 72) u84 84),(R (R (R Z192 u67 67) u72 72) u84 84)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5276,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2365 62),Z6020,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3352,Z6953,Z3352,Z3352⟩⟩,⟨⟨Z546,(R (R (R Z4960 u14 14) u78 78) u91 91),Z546,Z546⟩,⟨(R u65 Z1692 65),(R (R Z5414 u90 90) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,Z6284,Z2620,Z2620⟩,⟨Z3572,(R Z7401 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z5046 u14 14) u78 78),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1895,Z5571,Z1895,Z1895⟩,⟨(R (R Z2849 u23 23) u56 56),Z6498,(R (R Z2849 u23 23) u56 56),(R (R Z2849 u23 23) u56 56)⟩,⟨Z3789,Z7717,Z3789,Z3789⟩⟩,⟨⟨Z1089,(R Z5141 u84 84),Z1089,Z1089⟩,⟨Z2161,Z5769,Z2161,Z2161⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6737,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R (R Z4099 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4531,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5181 u84 84),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5831,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u126 Z3201 126),Z6807,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4909 u14 14) u78 78) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1497,(R Z5328 u90 90),Z1497,Z1497⟩,⟨(R u107 Z2439 107),Z6074,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3427,Z7082,Z3427,Z3427⟩⟩,⟨⟨Z593,(R (R Z4984 u14 14) u78 78),Z593,Z593⟩,⟨Z1746,(R (R Z5450 u91 91) u117 117),Z1746,Z1746⟩,⟨Z2665,Z6360,Z2665,Z2665⟩,⟨Z3632,(R Z7510 u116 116),Z3632,Z3632⟩⟩,⟨⟨Z884,(R (R (R Z5073 u84 84) u90 90) u91 91),Z884,Z884⟩,⟨(R u104 Z1954 104),Z5638,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2943 57),(R (R Z6562 u28 28) u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4744 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1207 u23 23) u56 56),(R Z5206 u90 90),(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨Z2295,Z5890,Z2295,Z2295⟩,⟨(R Z3235 u64 64),(R Z6861 u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4927 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1579 u23 23),(R Z5358 u90 90),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2507,Z6168,Z2507,Z2507⟩,⟨Z3501,(R Z7192 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5004 u14 14) u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1787 u43 43),(R (R Z5495 u91 91) u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2731,Z6408,Z2731,Z2731⟩,⟨Z3708,(R Z7578 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z5096 u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5670,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u121 Z2961 121),Z6618,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z3879⟩⟩,⟨⟨⟨Z157,(R Z4769 u91 91),Z157,Z157⟩,⟨(R Z1312 u28 28),Z5253,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2334,Z5986,Z2334,Z2334⟩,⟨Z3321,Z6898,Z3321,Z3321⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z4946 u14 14) u78 78) u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1644,(R Z5390 u90 90),Z1644,Z1644⟩,⟨Z2581,Z6232,Z2581,Z2581⟩,⟨Z3533,Z7266,Z3533,Z3533⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z5031 u14 14) u78 78),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5520,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R Z2795 u56 56),Z6450,(R Z2795 u56 56),(R Z2795 u56 56)⟩,⟨Z3760,(R Z7641 u116 116),Z3760,Z3760⟩⟩,⟨⟨(R Z1044 u23 23),(R Z5122 u84 84),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5739 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3029 57),Z6672,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4065 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4837,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5288 u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u126 Z2386 126),Z6030,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3359,(R Z6980 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z557,(R (R (R Z4965 u14 14) u78 78) u91 91),Z557,Z557⟩,⟨(R u65 Z1701 65),(R Z5423 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2630,Z6304,Z2630,Z2630⟩,⟨Z3579,(R Z7421 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5052 u14 14) u78 78) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5580,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u120 (R u87 Z2860 87) 120),Z6508,(R u120 (R u87 Z2860 87) 120),(R u120 (R u87 Z2860 87) 120)⟩,⟨Z3805,(R (R Z7739 u28 28) u116 116),Z3805,Z3805⟩⟩,⟨⟨(R Z1102 u30 30),(R Z5150 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u108 Z2177 108),(R Z5775 u117 117),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3124,(R Z6746 u116 116),Z3124,Z3124⟩,(R (R Z4119 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4645,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5186 u84 84),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5839 u117 117),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 Z3205 126),(R Z6816 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 Z1535 126),(R Z5340 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u64 64),Z6092,(R (R (R Z2475 u40 40) u44 44) u64 64),(R (R (R Z2475 u40 40) u44 44) u64 64)⟩,⟨Z3443,Z7087,Z3443,Z3443⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4989 u14 14) u78 78),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1754,(R Z5462 u91 91),Z1754,Z1754⟩,⟨Z2674,Z6368,Z2674,Z2674⟩,⟨Z3645,(R Z7522 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5078 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z1962 104),(R Z5648 u117 117),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z2947 57),Z6574,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4749 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u120 Z1223 120),(R Z5211 u91 91),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2302,Z5942,Z2302,Z2302⟩,⟨Z3263,Z6884,Z3263,Z3263⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4932 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u87 Z1594 87),(R Z5365 u90 90),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u121 Z2535 121),Z6188,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3510,Z7208,Z3510,Z3510⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5008 u14 14) u78 78) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1791 u43 43),(R Z5502 u91 91),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2740,(R Z6412 u28 28),Z2740,Z2740⟩,⟨Z3715,(R Z7588 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z976,(R (R Z5101 u84 84) u91 91),Z976,Z976⟩,⟨Z2083,Z5693,Z2083,Z2083⟩,⟨Z2965,Z6628,Z2965,Z2965⟩,Z3883⟩⟩,⟨⟨⟨Z163,(R Z4793 u90 90),Z163,Z163⟩,⟨Z1358,Z5262,Z1358,Z1358⟩,⟨Z2346,Z5994,Z2346,Z2346⟩,⟨Z3326,Z6905,Z3326,Z3326⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R (R Z4951 u14 14) u78 78) u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1656,(R Z5401 u90 90),Z1656,Z1656⟩,⟨Z2596,Z6248,Z2596,Z2596⟩,⟨Z3547,Z7280,Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z806 u72 72) u78 78) u79 79),(R (R Z5036 u14 14) u78 78),(R (R (R Z806 u72 72) u78 78) u79 79),(R (R (R Z806 u72 72) u78 78) u79 79)⟩,⟨(R u108 Z1859 108),Z5532,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u126 Z2815 126),Z6464,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3775,(R Z7676 u116 116),Z3775,Z3775⟩⟩,⟨⟨Z1054,(R Z5128 u84 84),Z1054,Z1054⟩,⟨Z2136,Z5746,Z2136,Z2136⟩,⟨(R u121 Z3046 121),(R Z6712 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4075 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z269 u14 14),Z4849,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1461,Z5297,Z1461,Z1461⟩,⟨Z2403,Z6042,Z2403,Z2403⟩,⟨Z3378,Z7016,Z3378,Z3378⟩⟩,⟨⟨Z578,(R (R Z4969 u14 14) u78 78),Z578,Z578⟩,⟨Z1712,(R (R Z5427 u91 91) u117 117),Z1712,Z1712⟩,⟨Z2651,Z6316,Z2651,Z2651⟩,⟨Z3594,(R Z7444 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5058 u84 84) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1924,Z5593,Z1924,Z1924⟩,⟨(R u120 Z2913 120),Z6524,(R u120 Z2913 120),(R u120 Z2913 120)⟩,⟨Z3813,(R Z7753 u28 28),Z3813,Z3813⟩⟩,⟨⟨Z1108,(R Z5155 u84 84),Z1108,Z1108⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5782,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6762 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4167 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30261 ok30261)
