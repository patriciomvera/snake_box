import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s17507 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 918834385984782390) (lf 155653) (lf 155653)) (lf 11879702701) (lf 127008828350631) (lf 837764092583575563)) (node (node (lf 112711552868493) (lf 119854821228608) (lf 112711552868493) (lf 112711552868493)) (lf 140200551833775) (lf 8523817079) (lf 126451891093515)) (node (node (lf 85232590957989897410068490) (lf 11409514538) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 42336231399437) (lf 3211543) (lf 8053850136)) (node (node (lf 26940786663461) (lf 13288865862) (lf 26940786663461) (lf 26940786663461)) (lf 122610379350219) (lf 3440993) (lf 819749696624312364))) (node (node (node (lf 7158066364012550996100) (lf 102259413745722) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 20669939748) (lf 66527500738601) (lf 918834384642424843)) (node (node (lf 1695903) (lf 1026940568519524424) (lf 1695903) (lf 1695903)) (lf 13624729795) (lf 1007707) (lf 94562832187416)) (node (node (lf 6375596055) (lf 9127657480) (lf 6375596055) (lf 6375596055)) (lf 990904631520952460) (lf 3162411) (lf 100060390408232)) (node (node (lf 12550774955) (lf 96768163708966) (lf 12550774955) (lf 12550774955)) (lf 1810637) (lf 3424633) (lf 1144008871808335916))) (node (node (node (lf 13221666949) (lf 8412634134196832010298) (lf 13221666949) (lf 13221666949)) (lf 11585104751532957909018) (lf 1648386740299874350) (lf 6442975243)) (node (node (lf 14026940553) (lf 9371927886321861476428) (lf 14026940553) (lf 14026940553)) (lf 1630279) (lf 141304358953199) (lf 1144014369366392856)) (node (node (lf 12013838499) (lf 108861046964236) (lf 12013838499) (lf 12013838499)) (lf 16040714443) (lf 3522869) (lf 119852807749672)) (node (node (lf 97318390292621) (lf 13154189380) (lf 97318390292621) (lf 97318390292621)) (lf 1585320401457348688) (lf 3408255) (lf 9371927868729675431980))) (node (node (node (lf 9195012228) (lf 9371981919621785370682) (lf 9195012228) (lf 9195012228)) (lf 1564735) (lf 140753461969072) (lf 139647305891912)) (node (node (lf 204821) (lf 1144034160576233562) (lf 204821) (lf 204821)) (lf 1663051) (lf 3449251) (lf 139646432968728)) (node (node (lf 125905692565637) (lf 10738679834) (lf 125905692565637) (lf 125905692565637)) (lf 1613973) (lf 3547567) (lf 119854821228584)) (node (lf 4228243499) (lf 13134568226422340206660) (lf 100059182333963) (lf 100060390490166)))) (node (node (node (node (lf 286739) (lf 981884780768084022) (lf 286739) (lf 286739)) (lf 450611) (lf 1108016365720846534) (lf 981879282806915079)) (node (node (lf 918828891447050372) (lf 139646433230912) (lf 918828891447050372) (lf 918828891447050372)) (lf 1144019321196298398) (lf 8523800631) (lf 94560953106456)) (node (node (lf 837756402512576650) (lf 82472499068936) (lf 837756402512576650) (lf 837756402512576650)) (lf 100344827939109294114947140) (lf 3424537) (lf 1144039658134208536)) (node (node (lf 57727112241161) (lf 1310824) (lf 57727112241161) (lf 57727112241161)) (lf 122060556427418) (lf 3391845) (lf 837764093523214380))) (node (node (node (lf 4630585349) (lf 1026922976333267002) (lf 4630585349) (lf 4630585349)) (lf 1499191) (lf 16040878283) (lf 918836583665713159)) (node (node (lf 1140957193) (lf 126450683084872) (lf 1140957193) (lf 1140957193)) (lf 1613893) (lf 893021) (lf 1026915279751708696)) (node (node (lf 12819095707) (lf 6272586616372495335436) (lf 12819095707) (lf 12819095707)) (lf 6376005711) (lf 3440941) (lf 1144014369366392872)) (node (node (lf 1417261) (lf 108863060230186) (lf 1417261) (lf 1417261)) (lf 53332690034719) (lf 3539321) (lf 1026915279751938092))) (node (node (node (lf 188423) (lf 981886979791339578) (lf 188423) (lf 188423)) (lf 103916399583387) (lf 1958063) (lf 119856096297032)) (node (node (lf 1543675923) (lf 1026932873280389196) (lf 1543675923) (lf 1543675923)) (lf 15503777987) (lf 140203773386943) (lf 981886979388424216)) (node (node (lf 15235080355) (lf 7305766414088694906892) (lf 15235080355) (lf 15235080355)) (lf 1712209) (lf 3359035) (lf 8053588008)) (node (node (lf 103915460010125) (lf 891817186803892286) (lf 103915460010125) (lf 103915460010125)) (lf 15504023779) (lf 102263909990424) (lf 9371972904725949218860))) (node (node (node (lf 221195) (lf 6443040832) (lf 221195) (lf 221195)) (lf 69823350956091) (lf 974931) (lf 112158239719435)) (node (node (lf 10256524826167014998022) (lf 1144040757645852768) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12175256455500754599946) (lf 3178761) (lf 126450682888216)) (node (node (lf 1026915284114751620) (lf 11007164452) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 2023647) (lf 3227975) (lf 8053850152)) (node (lf 11879702695) (lf 13134568226422339960868) (lf 4832165895) (lf 1026920777310011446)))) (node (node (node (node (lf 1138821) (lf 1026920777310273590) (lf 1138821) (lf 1138821)) (lf 3959873587) (lf 9076870067985174806694) (lf 94566053412875)) (node (node (lf 1433745) (lf 1144040757645852736) (lf 1433745) (lf 1433745)) (lf 21475369022) (lf 2023655) (lf 4832165912)) (node (node (lf 1812111373) (lf 91268592222216) (lf 1812111373) (lf 1812111373)) (lf 114912724082885) (lf 3391773) (lf 94562832187432)) (node (node (lf 57727649128457) (lf 107762877792324) (lf 57727649128457) (lf 57727649128457)) (lf 6510321755) (lf 3359079) (lf 837764096744439852))) (node (node (node (lf 9463472261) (lf 918836583665827898) (lf 9463472261) (lf 9463472261)) (lf 105015642742935) (lf 15973761226) (lf 1026922976333217803)) (node (node (lf 5435957257) (lf 125352379449416) (lf 5435957257) (lf 5435957257)) (lf 13758931139) (lf 1810621) (lf 100059853537304)) (node (node (lf 1319070) (lf 6272631652368769122316) (lf 1319070) (lf 1319070)) (lf 6375989319) (lf 3211569) (lf 981886979388424232)) (node (node (lf 59926672416781) (lf 11812012080) (lf 59926672416781) (lf 59926672416781)) (lf 17114587355) (lf 3391869) (lf 8043699245025388494892))) (node (node (node (lf 1237127) (lf 1026922976333529146) (lf 1237127) (lf 1237127)) (lf 102816351084699) (lf 17114718415) (lf 125351037042699)) (node (node (lf 10403094675) (lf 1026940568519573594) (lf 10403094675) (lf 10403094675)) (lf 40136939708425) (lf 1153061708313116862) (lf 102262634922008)) (node (node (lf 1351717) (lf 891800697082265620) (lf 1351717) (lf 1351717)) (lf 53331750395921) (lf 3309887) (lf 125351037042728)) (node (lf 846771849111306380) (lf 1892579) (lf 9328721944) (lf 837769591081353270))) (node (node (node (lf 1269899) (lf 139646433034304) (lf 1269899) (lf 1269899)) (lf 69823350956063) (lf 811091) (lf 119854821228555)) (node (node (lf 12282224791) (lf 1144039658134372452) (lf 12282224791) (lf 12282224791)) (lf 13758980291) (lf 3178765) (lf 112158239719448)) (node (node (lf 88858040197222780681601030) (lf 891803996422455334) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 2023575) (lf 3391821) (lf 126451891093544)) (node (lf 12819226795) (lf 125909249589412) (lf 119852807553035) (lf 918834384642572342)))) (node (node (node (node (lf 1204359) (lf 9371972910223507357750) (lf 1204359) (lf 1204359)) (lf 12550824099) (lf 66527500755017) (lf 100059853537291)) (node (node (lf 1302663) (lf 1026932871938015304) (lf 1302663) (lf 1302663)) (lf 5033746499) (lf 206716307161192) (lf 126450682626072)) (node (node (lf 156136825323532) (lf 108860778528776) (lf 156136825323532) (lf 156136825323532)) (lf 114912724033677) (lf 3522845) (lf 1035922479140667432)) (node (node (lf 10994520702000933650442) (lf 7453250307880231714852) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 794717) (lf 3482023) (lf 981879282807078956))) (node (node (node (lf 10000375941) (lf 102262635036730) (lf 10000375941) (lf 10000375941)) (lf 1107986125593821334) (lf 7315693645) (lf 9060286528)) (node (node (lf 11879456909) (lf 139646433427528) (lf 11879456909) (lf 11879456909)) (lf 13758931077) (lf 14093884496544902529118) (lf 100062001020952)) (node (node (lf 2617548835) (lf 91268860657676) (lf 2617548835) (lf 2617548835)) (lf 14966989007) (lf 3391797) (lf 102262634922024)) (node (node (lf 11068532857727317475340) (lf 122058542137406) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 17114587295) (lf 3506557) (lf 9371864818334892130348))) (node (node (node (lf 79790579942186610048679940) (lf 8486529196882861523002) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 846779546229620890) (lf 17248690353) (lf 9329115208)) (node (node (lf 12013756563) (lf 1026940569861783642) (lf 12013756563) (lf 12013756563)) (lf 57729796874309) (lf 3195139) (lf 119852807749656)) (node (node (lf 6778363941) (lf 9932963860) (lf 6778363941) (lf 6778363941)) (lf 14027432081) (lf 3408193) (lf 112156629106728)) (node (lf 3288719399) (lf 1876069) (lf 9328918552) (lf 8412553067204515938358))) (node (node (node (lf 5167751181) (lf 112158239719488) (lf 5167751181) (lf 5167751181)) (lf 105015911309471) (lf 2023603) (lf 1035953267949748324)) (node (node (lf 153933305790472) (lf 855760903269236748) (lf 153933305790472) (lf 153933305790472)) (lf 8043708269824413548682) (lf 3211535) (lf 119854821228568)) (node (node (lf 819750800901554310) (lf 11812470832) (lf 819750800901554310) (lf 819750800901554310)) (lf 104576584825608357357961242) (lf 3391835) (lf 819749694476828716)) (node (lf 16040583343) (lf 61029808136231) (lf 126453166161960) (lf 1035927976699035702))))) (node (node (node (node (node (lf 286725) (lf 8412634131997808754742) (lf 286725) (lf 286725)) (lf 11879686289) (lf 135805726941351) (lf 94562295316491)) (node (node (lf 112711552835717) (lf 1144034160575987776) (lf 112711552835717) (lf 112711552835717)) (lf 140200551833759) (lf 8121147495) (lf 126453166309478)) (node (node (lf 120407194820755) (lf 12751691838) (lf 120407194820755) (lf 120407194820755)) (lf 59928551710733) (lf 3227927) (lf 139646433230872)) (node (node (lf 22542605918217) (lf 13557301322) (lf 22542605918217) (lf 22542605918217)) (lf 121510733373595) (lf 3490145) (lf 8412535047308448284716))) (node (node (node (lf 872488965) (lf 918836583665762362) (lf 872488965) (lf 872488965)) (lf 20669939732) (lf 57731139051561) (lf 1026920777309929483)) (node (node (lf 1695919) (lf 119854821228616) (lf 1695919) (lf 1695919)) (lf 15235342531) (lf 1007675) (lf 918828887084204056)) (node (node (lf 6375858207) (lf 130851011411976) (lf 6375858207) (lf 6375858207)) (lf 990906280989720716) (lf 3195179) (lf 918834384642424872)) (node (node (lf 12550791339) (lf 104464745218086) (lf 12550791339) (lf 12550791339)) (lf 1826911) (lf 3449251) (lf 918828887084433452))) (node (node (node (lf 13221798021) (lf 8486421110491804434490) (lf 13221798021) (lf 13221798021)) (lf 11585104749883086422042) (lf 1958119) (lf 125351036977163)) (node (node (lf 11879587985) (lf 1026932871938179148) (lf 11879587985) (lf 11879587985)) (lf 12027628456416746422278) (lf 141304358887647) (lf 102258876825624)) (node (node (lf 15235063971) (lf 111060070252556) (lf 15235063971) (lf 15235063971)) (lf 14966972615) (lf 3359031) (lf 6442975272)) (node (node (lf 103915460059301) (lf 114362497499206) (lf 103915460059301) (lf 103915460059301)) (lf 193520556802128) (lf 3539327) (lf 1026915279752134700))) (node (node (node (lf 9664798854) (lf 1144016568390189114) (lf 9664798854) (lf 9664798854)) (lf 35738356244535) (lf 17181573296) (lf 981896874993221643)) (node (node (lf 172037) (lf 125352379449440) (lf 172037) (lf 172037)) (lf 50033081294923) (lf 3514795) (lf 112155286896664)) (node (node (lf 94569074278532) (lf 891800697484918810) (lf 94569074278532) (lf 94569074278532)) (lf 14832672917) (lf 3178821) (lf 1144034160575987752)) (node (lf 4228243495) (lf 13134568226422340206628) (lf 102258474024971) (lf 918834384642506806)))) (node (node (node (node (lf 548899) (lf 8412697182392592056374) (lf 548899) (lf 548899)) (lf 483379) (lf 1108016365720846502) (lf 981879282806915083)) (node (node (lf 81605370723245044590002182) (lf 125352379449408) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1144019321196232862) (lf 17114783975) (lf 100059182333976)) (node (node (lf 981871590588432522) (lf 84671522357256) (lf 981871590588432522) (lf 981871590588432522)) (lf 100344827939109294114947084) (lf 3490073) (lf 126451891093528)) (node (node (lf 26940786647049) (lf 15973220462) (lf 26940786647049) (lf 26940786647049)) (lf 999920078253801626) (lf 3424613) (lf 7527109346167288709164))) (node (node (node (lf 1409392645) (lf 1035930175722225722) (lf 1409392645) (lf 1409392645)) (lf 34638307581975) (lf 16040878251) (lf 918836583665713163)) (node (node (lf 3288473613) (lf 8053850184) (lf 3288473613) (lf 3288473613)) (lf 55530505150531) (lf 208915397443676) (lf 94566053412888)) (node (node (lf 14966579355) (lf 84671790792716) (lf 14966579355) (lf 14966579355)) (lf 7449747535) (lf 3457325) (lf 102258876825640)) (node (node (lf 26941055131661) (lf 855777394668585002) (lf 26941055131661) (lf 26941055131661)) (lf 69825498701903) (lf 3187075) (lf 1035922479140896812))) (node (node (node (lf 319495) (lf 8412697184591615311930) (lf 319495) (lf 319495)) (lf 105015911276715) (lf 17114718439) (lf 9060483144)) (node (node (lf 1812111379) (lf 9371972922318135263308) (lf 1812111379) (lf 1812111379)) (lf 1035941177349128326) (lf 1153061708850118878) (lf 102261024309272)) (node (node (lf 12013887651) (lf 7674701295563557027852) (lf 12013887651) (lf 12013887651)) (lf 53331750412365) (lf 3391803) (lf 139646432968744)) (node (node (lf 846773498580123812) (lf 936853183077679166) (lf 846773498580123812) (lf 846773498580123812)) (lf 1876195) (lf 9060220952) (lf 1035922480349102124))) (node (node (node (lf 352267) (lf 125351037042752) (lf 352267) (lf 352267)) (lf 35738356211759) (lf 974899) (lf 119856096346202)) (node (node (lf 10256632915856606773254) (lf 139646433427552) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 120410416455883) (lf 3227913) (lf 8053653528)) (node (node (lf 125355869642884) (lf 882795697656070180) (lf 125355869642884) (lf 125355869642884)) (lf 1826967) (lf 3293511) (lf 1035953265466703912)) (node (lf 12819243183) (lf 125909316706469) (lf 9060286504) (lf 1035927976698970166)))) (node (node (node (node (lf 1204357) (lf 100063611977782) (lf 1204357) (lf 1204357)) (lf 12550856883) (lf 66527500755045) (lf 94567329103916)) (node (node (lf 1695889) (lf 139646433427520) (lf 1695889) (lf 1695889)) (lf 175926223028272) (lf 16577781943) (lf 112155286634520)) (node (node (lf 6241345557) (lf 96766150443016) (lf 6241345557) (lf 6241345557)) (lf 121510062301387) (lf 3440925) (lf 918828887084204072)) (node (node (lf 1400875) (lf 936857584882286662) (lf 1400875) (lf 1400875)) (lf 6241869901) (lf 3457383) (lf 9371783753541599313964))) (node (node (node (lf 10000343173) (lf 981886979388538938) (lf 10000343173) (lf 10000343173)) (lf 855784546461073558) (lf 15973761194) (lf 1035930175722176523)) (node (node (lf 5436219409) (lf 1144039658134208584) (lf 5436219409) (lf 5436219409)) (lf 125907840311491) (lf 17181671612) (lf 100060390408216)) (node (node (lf 10805821584) (lf 7010501415318493364236) (lf 10805821584) (lf 10805821584)) (lf 7449862223) (lf 3244337) (lf 102261024309288)) (node (node (lf 59926403915789) (lf 855780693203468336) (lf 59926403915789) (lf 59926403915789)) (lf 14967070879) (lf 3416479) (lf 918828888426643500))) (node (node (node (lf 1368199) (lf 1035930175722487866) (lf 1368199) (lf 1368199)) (lf 855787295844221098) (lf 17248936145) (lf 126452897726536)) (node (node (lf 12013707411) (lf 1035947767908532314) (lf 12013707411) (lf 12013707411)) (lf 57729796874311) (lf 1148553160883421374) (lf 1144016568389681176)) (node (node (lf 6778298403) (lf 909815095591780372) (lf 6778298403) (lf 6778298403)) (lf 53331750363153) (lf 3326271) (lf 126450682888232)) (node (lf 846773498580074636) (lf 15504007331) (lf 119852807421959) (lf 7527109351664846848054))) (node (node (node (lf 1400971) (lf 981896874993221696) (lf 1400971) (lf 1400971)) (lf 69823216705591) (lf 811059) (lf 125351037239307)) (node (node (lf 819742003734659206) (lf 1144040757646000230) (lf 819742003734659206) (lf 819742003734659206)) (lf 14698520779) (lf 3195149) (lf 1144026463994478616)) (node (node (lf 88859811084653856798556166) (lf 11409817642) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 135254830006422) (lf 3457357) (lf 1144040757645852712)) (node (lf 16040452267) (lf 15369535652) (lf 125353654517800) (lf 981884780365283382)))) (node (node (node (node (lf 1335443) (lf 1035927977907241014) (lf 1335443) (lf 1335443)) (lf 12550824083) (lf 66527500754985) (lf 100060390408199)) (node (node (lf 1433735) (lf 112158239719496) (lf 1433735) (lf 1433735)) (lf 13356277955) (lf 25233924214) (lf 8053391384)) (node (node (lf 2080595991) (lf 111059801817096) (lf 2080595991) (lf 2080595991)) (lf 121510062301325) (lf 3227941) (lf 94566053412904)) (node (node (lf 11745468587) (lf 96768029491236) (lf 11745468587) (lf 11745468587)) (lf 761933) (lf 3252619) (lf 94564442964012))) (node (node (node (lf 11074117765) (lf 1144016568389795898) (lf 11074117765) (lf 11074117765)) (lf 1107989974220062870) (lf 7315693613) (lf 9328721984)) (node (node (lf 14026940557) (lf 981896875395989580) (lf 14026940557) (lf 14026940557)) (lf 125907840311429) (lf 14093884496544902529086) (lf 1026920777309929496)) (node (node (lf 2886000675) (lf 7010510422517748121612) (lf 2886000675) (lf 2886000675)) (lf 16040730831) (lf 3424565) (lf 1144016568389681192)) (node (node (lf 11068532859376786243596) (lf 12751536190) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 1144036915530023070) (lf 3539325) (lf 981879283209945132))) (node (node (node (lf 79791760605864921497911300) (lf 1026922977675739194) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 855786745484361882) (lf 17181819088) (lf 139646433034247)) (node (node (lf 801725406134829203) (lf 9371972930014716657754) (lf 801725406134829203) (lf 801725406134829203)) (lf 44535120437257) (lf 3252619) (lf 6442975256)) (node (node (lf 6778298373) (lf 10738647062) (lf 6778298373) (lf 6778298373)) (lf 114912791199888) (lf 3440961) (lf 1026932871938015272)) (node (lf 4228259887) (lf 59930430971941) (lf 125353654517784) (lf 8486340043499488362550))) (node (node (node (lf 81000834017446539126980612) (lf 1144026463994478656) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 140200551866551) (lf 1859763) (lf 125352379449355)) (node (node (lf 153933305774088) (lf 891789700288266252) (lf 153933305774088) (lf 153933305774088)) (lf 1679437) (lf 3244303) (lf 1144034160575987736)) (node (node (lf 1035923583015338118) (lf 891809493980594224) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 104576584825608357357895706) (lf 3490139) (lf 819749695013699628)) (node (lf 1450033) (lf 108203214782563847118798886) (lf 9329115176) (lf 100063611781174))))) (node (node (node (node (node (lf 548869) (lf 8486421108292781178934) (lf 548869) (lf 548869)) (lf 97318457409680) (lf 131407143297191) (lf 94562832187399)) (node (node (lf 774698310208405636) (lf 125351037239360) (lf 774698310208405636) (lf 774698310208405636)) (lf 860289795624386718) (lf 8121147447) (lf 1144040757645852683)) (node (node (lf 120409073901723) (lf 76974940848136) (lf 120409073901723) (lf 120409073901723)) (lf 44535388872717) (lf 3293463) (lf 1035953265466703896)) (node (node (lf 26940786663433) (lf 13959954512) (lf 26940786663433) (lf 26940786663433)) (lf 122610245001371) (lf 3514795) (lf 9371765739143089799212))) (node (node (node (lf 1409359877) (lf 981886979388473402) (lf 1409359877) (lf 1409359877)) (lf 169328146415636) (lf 66527500509225) (lf 1026920779927552054)) (node (node (lf 7600842271574581133446) (lf 1144034160575987784) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 15235375299) (lf 1007725) (lf 981879282806915096)) (node (node (lf 10805829787) (lf 81373255860236) (lf 10805829787) (lf 10805829787)) (lf 5436465227) (lf 3244331) (lf 1026920777309929512)) (node (node (lf 12550758563) (lf 11140923430) (lf 12550758563) (lf 12550758563)) (lf 53332690034767) (lf 3473785) (lf 981879282807144492))) (node (node (node (lf 7231862348606289805445) (lf 918836586618650682) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 105016045559963) (lf 2089199) (lf 126450682822667)) (node (node (lf 14027071633) (lf 112158239883340) (lf 14027071633) (lf 14027071633)) (lf 98531217785703672605851654) (lf 141304358887615) (lf 102259413696536)) (node (node (lf 11476983971) (lf 122055186694156) (lf 11476983971) (lf 11476983971)) (lf 16040714439) (lf 3424567) (lf 125351036977192)) (node (node (lf 95119232770189) (lf 13288407110) (lf 95119232770189) (lf 95119232770189)) (lf 1859683) (lf 2684551179) (lf 94566053838892))) (node (node (node (lf 1138699) (lf 112155286896704) (lf 1138699) (lf 1138699)) (lf 35738356244527) (lf 1007735) (lf 1026932874555457612)) (node (node (lf 10000416900) (lf 1144039658134208608) (lf 10000416900) (lf 10000416900)) (lf 99739700883462732043010058) (lf 3547567) (lf 6443040792)) (node (node (lf 125355869642914) (lf 909815095994433562) (lf 125355869642914) (lf 125355869642914)) (lf 14765555860) (lf 3162439) (lf 125351037239336)) (node (lf 7449600047) (lf 13134550210374361710628) (lf 9060220968) (lf 981884780365217846)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981884782378696758) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 417827) (lf 1108012517094375590) (lf 94564442800139)) (node (node (lf 1187975) (lf 1144039658134208576) (lf 1187975) (lf 1187975)) (lf 1144019320927797406) (lf 2089207) (lf 102258474024984)) (node (node (lf 981886983952621706) (lf 10738532360) (lf 981886983952621706) (lf 981886983952621706)) (lf 100344827939107644646129676) (lf 3195163) (lf 139646433427480)) (node (node (lf 57727649128485) (lf 891817190561988670) (lf 57727649128485) (lf 57727649128485)) (lf 120960977551514) (lf 3457381) (lf 8043618180232095678508))) (node (node (node (lf 2483134469) (lf 102262634971194) (lf 2483134469) (lf 2483134469)) (lf 11437512784544503578662) (lf 16040681643) (lf 981886979388424203)) (node (node (lf 5435957261) (lf 139646433230920) (lf 5435957261) (lf 5435957261)) (lf 55530505183301) (lf 2105565) (lf 1144008871808172056)) (node (node (lf 14966841503) (lf 10738565132) (lf 14966841503) (lf 14966841503)) (lf 5302214727) (lf 3522861) (lf 102259413696552)) (node (node (lf 26941055082509) (lf 104465416306736) (lf 26941055082509) (lf 26941055082509)) (lf 69825364451407) (lf 3219847) (lf 94566053642284))) (node (node (node (lf 581639) (lf 981886981401952314) (lf 581639) (lf 581639)) (lf 105015911276699) (lf 17114718383) (lf 9328918600)) (node (node (lf 1812127763) (lf 1035940072535146572) (lf 1812127763) (lf 1812127763)) (lf 44535120453701) (lf 1153061708850118846) (lf 1026922976333217816)) (node (node (lf 15235113123) (lf 855760901994168332) (lf 15235113123) (lf 15235113123)) (lf 53331750412361) (lf 3440955) (lf 112155286896680)) (node (lf 792728653582860428) (lf 15369789635) (lf 9328656408) (lf 1144008871808794668))) (node (node (node (lf 614411) (lf 126450682888256) (lf 614411) (lf 614411)) (lf 69823350956087) (lf 1007715) (lf 1026940568519524363)) (node (node (lf 10671546515) (lf 1035953266674679908) (lf 10671546515) (lf 10671546515)) (lf 13893214411) (lf 3293449) (lf 139646433034264)) (node (node (lf 1368103) (lf 891802896910827556) (lf 1368103) (lf 1368103)) (lf 2023623) (lf 3162443) (lf 125352379449384)) (node (lf 16040468655) (lf 15369781444) (lf 4832165899) (lf 100063611715638)))) (node (node (node (node (lf 1335429) (lf 1144014369366736950) (lf 1335429) (lf 1335429)) (lf 12282388643) (lf 57731273498697) (lf 1144008871808172039)) (node (node (lf 1302667) (lf 981896874993221704) (lf 1302667) (lf 1302667)) (lf 21475369008) (lf 2023607) (lf 6442778648)) (node (node (lf 156136825372692) (lf 104462731952136) (lf 156136825372692) (lf 156136825372692)) (lf 112713566560397) (lf 3473693) (lf 94564442800168)) (node (node (lf 90067113590792198824411146) (lf 108862389420102) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 761947) (lf 3342697) (lf 94562832351276))) (node (node (node (lf 11074084997) (lf 102261024423994) (lf 11074084997) (lf 11074084997)) (lf 1107989974220161190) (lf 15973564586) (lf 102262634921995)) (node (node (lf 9731940489) (lf 126451891093576) (lf 9731940489) (lf 9731940489)) (lf 15369543875) (lf 2089087) (lf 918834384642424856)) (node (node (lf 1319056) (lf 7453223273088327909388) (lf 1319056) (lf 1319056)) (lf 14027448523) (lf 3309873) (lf 1026922976333217832)) (node (node (lf 11068262641749675245580) (lf 108864402407486) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 140202699612319) (lf 3441021) (lf 8412634126500250615852))) (node (node (node (lf 1630343) (lf 102262635233338) (lf 1630343) (lf 1630343)) (lf 855787295844221082) (lf 17248936113) (lf 8053653511)) (node (node (lf 10403111059) (lf 119854821277786) (lf 10403111059) (lf 10403111059)) (lf 44535120453641) (lf 2105599) (lf 4832362520)) (node (node (lf 3020234789) (lf 7453250299084138692628) (lf 3020234789) (lf 3020234789)) (lf 12396576851988690042896) (lf 3350935) (lf 8053653544)) (node (lf 1433647) (lf 1859779) (lf 6442647559) (lf 8043618185729653817398))) (node (node (node (lf 1663115) (lf 1026932871938015296) (lf 1663115) (lf 1663115)) (lf 69823216672815) (lf 679987) (lf 126450683084811)) (node (node (lf 13745439023113) (lf 765688910721662988) (lf 13745439023113) (lf 13745439023113)) (lf 14698537163) (lf 3244301) (lf 119853210615832)) (node (node (lf 127005875298467) (lf 891806195445710890) (lf 127005875298467) (lf 127005875298467)) (lf 1794139) (lf 3178833) (lf 139646433427496)) (node (lf 12819226791) (lf 1892455) (lf 126452897726504) (lf 100062001168438)))) (node (node (node (node (lf 1597587) (lf 9371981917422762115126) (lf 1597587) (lf 1597587)) (lf 837769598262853778) (lf 57731273269289) (lf 100064618414134)) (node (node (lf 1695879) (lf 1144026463994478664) (lf 1695879) (lf 1695879)) (lf 13624713411) (lf 25233924200) (lf 139646432772120)) (node (node (lf 4228112411) (lf 114358336749576) (lf 4228112411) (lf 4228112411)) (lf 990906280989769924) (lf 3162407) (lf 837769590141796392)) (node (node (lf 102815948431523) (lf 11006705700) (lf 102815948431523) (lf 102815948431523)) (lf 1810651) (lf 3375481) (lf 1026915279751872556))) (node (node (node (lf 13221601413) (lf 8043699252721969889338) (lf 13221601413) (lf 13221601413)) (lf 1531963) (lf 7315497005) (lf 112155286831115)) (node (node (lf 10805715081) (lf 8412697194487219961932) (lf 10805715081) (lf 10805715081)) (lf 15369543813) (lf 14093884496544902398014) (lf 1035927976698888216)) (node (node (lf 11208532131) (lf 93467883945996) (lf 11208532131) (lf 11208532131)) (lf 13893198023) (lf 3473717) (lf 4832362536)) (node (node (lf 97318390292645) (lf 108864805060676) (lf 97318390292645) (lf 97318390292645)) (lf 1585320401457348688) (lf 3359103) (lf 8412697176895033917484))) (node (node (node (lf 79174032212100) (lf 9371972912422530613306) (lf 79174032212100) (lf 79174032212100)) (lf 12685107373) (lf 17181819056) (lf 139647037456456)) (node (node (lf 1220629) (lf 1035947769116541018) (lf 1220629) (lf 1220629)) (lf 57729259970569) (lf 3293443) (lf 125351036977176)) (node (node (lf 88255274378863047984037892) (lf 891800697216483350) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6107586627) (lf 3506497) (lf 112158239719464)) (node (lf 7449485359) (lf 57731139018789) (lf 126453166161944) (lf 837769594302578742))) (node (node (node (lf 95117487743109) (lf 119853210615872) (lf 95117487743109) (lf 95117487743109)) (lf 140200551866543) (lf 16510632114) (lf 125353654681700)) (node (node (lf 1269787) (lf 999876091345354764) (lf 1269787) (lf 1269787)) (lf 59928820162635) (lf 3293455) (lf 125351037239320)) (node (node (lf 1035927981061849222) (lf 12751994942) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 104576584816600607743361050) (lf 3318163) (lf 7527091331768779194412)) (node (lf 35737416605737) (lf 131407143526599) (lf 819749693805658123) (lf 1144014369366540342))))) (node (node (node (node (node (lf 286727) (lf 9371864823832450269238) (lf 286727) (lf 286727)) (lf 1466419) (lf 135805189808295) (lf 918828887084204043)) (node (node (lf 918813498284261508) (lf 8053850176) (lf 918813498284261508) (lf 918813498284261508)) (lf 1144019321196298414) (lf 8523800679) (lf 139646433427467)) (node (node (lf 120409073868947) (lf 81372987424776) (lf 120409073868947) (lf 120409073868947)) (lf 59928820162573) (lf 3408153) (lf 125352379449368)) (node (node (lf 57727649128487) (lf 14899478622) (lf 57727649128487) (lf 57727649128487)) (lf 122060556427466) (lf 3539297) (lf 837764092986343468))) (node (node (node (lf 2483101701) (lf 102261024358458) (lf 2483101701) (lf 2483101701)) (lf 20669825044) (lf 13282196222757233557544) (lf 102258876825611)) (node (node (lf 1187857) (lf 125351037239368) (lf 1187857) (lf 1187857)) (lf 1017924579749298371) (lf 1007709) (lf 94564442800152)) (node (node (lf 10671579287) (lf 6051225687487578062860) (lf 10671579287) (lf 10671579287)) (lf 5436465223) (lf 3391789) (lf 1035927976698888232)) (node (node (lf 6862972516324592599178) (lf 855775195645329446) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 69825498701915) (lf 3506553) (lf 94564443029548))) (node (node (node (lf 73735) (lf 9371864826031473524794) (lf 73735) (lf 73735)) (lf 103916399648923) (lf 1958095) (lf 139646432968715)) (node (node (lf 14027202705) (lf 1144026463994642508) (lf 14027202705) (lf 14027202705)) (lf 12027736546106338197510) (lf 140204310388927) (lf 918836583665713176)) (node (node (lf 12013854883) (lf 130851279847436) (lf 12013854883) (lf 12013854883)) (lf 16040845519) (lf 3522871) (lf 126450682822696)) (node (node (lf 103915728511141) (lf 13959495760) (lf 103915728511141) (lf 103915728511141)) (lf 6913040483) (lf 9328459800) (lf 1026915281094344748))) (node (node (node (lf 106507) (lf 119852807815232) (lf 106507) (lf 106507)) (lf 35738356244511) (lf 974947) (lf 1035940071326973963)) (node (node (lf 84022336846697872777953286) (lf 126451891093600) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12175202411205714526218) (lf 3383707) (lf 125351037042712)) (node (node (lf 125355399856260) (lf 7453250302382673575962) (lf 125355399856260) (lf 125355399856260)) (lf 1827015) (lf 3211591) (lf 126450683084840)) (node (lf 11879702699) (lf 13134568224772871192612) (lf 4295294987) (lf 100062001102902)))) (node (node (node (node (lf 1106053) (lf 9371927874227233570870) (lf 1106053) (lf 1106053)) (lf 417811) (lf 1108016365720617126) (lf 1035922479140667403)) (node (node (lf 1302673) (lf 126451891093568) (lf 1302673) (lf 1302673)) (lf 175926223028272) (lf 17114783927) (lf 4295295000)) (node (node (lf 981886983751221386) (lf 90169080578056) (lf 981886983751221386) (lf 981886983751221386)) (lf 100344827939109294114897932) (lf 3375389) (lf 94562295316520)) (node (node (lf 57727112224777) (lf 891820489096872004) (lf 57727112224777) (lf 57727112224777)) (lf 1810525) (lf 3539301) (lf 8412553061706957799468))) (node (node (node (lf 4630618117) (lf 1144016568389730362) (lf 4630618117) (lf 4630618117)) (lf 100617327796375) (lf 15235375275) (lf 102261024309259)) (node (node (lf 3288473609) (lf 1035953265466703944) (lf 3288473609) (lf 3288473609)) (lf 11953832472922519257092) (lf 2105533) (lf 837769590141796376)) (node (node (lf 10805821584) (lf 891800696545394700) (lf 10805821584) (lf 10805821584)) (lf 6375989323) (lf 3178801) (lf 918836583665713192)) (node (node (lf 59926672416805) (lf 108863462883376) (lf 59926672416805) (lf 59926672416805)) (lf 14967070927) (lf 3375485) (lf 1144008871808401452))) (node (node (node (lf 1122439) (lf 9371927876426256826426) (lf 1122439) (lf 1122439)) (lf 105015911211163) (lf 17114718439) (lf 125351037042695)) (node (node (lf 10134659219) (lf 1144026463994839116) (lf 10134659219) (lf 10134659219)) (lf 57729259987013) (lf 1153061708849987774) (lf 1035930175722176536)) (node (node (lf 8338730055520019054755) (lf 10738630676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 53331750395977) (lf 3506491) (lf 6443040808)) (node (lf 846773498580123788) (lf 15369789603) (lf 9060286488) (lf 837769590544482358))) (node (node (node (lf 1155211) (lf 8053653568) (lf 1155211) (lf 1155211)) (lf 69823350956079) (lf 1007667) (lf 1035947767908483083)) (node (node (lf 12282159251) (lf 9371981942711529554020) (lf 12282159251) (lf 12282159251)) (lf 120410282221763) (lf 3326217) (lf 1026932871938015256)) (node (node (lf 56628540153895) (lf 11141382182) (lf 56628540153895) (lf 56628540153895)) (lf 1630359) (lf 3195211) (lf 1144039658134208552)) (node (lf 11745452199) (lf 15369781412) (lf 9328721960) (lf 1144014369366474806)))) (node (node (node (node (lf 1597573) (lf 1026920778652483638) (lf 1597573) (lf 1597573)) (lf 12282388627) (lf 57731273498665) (lf 837769590141796363)) (node (node (lf 1695883) (lf 112156629106760) (lf 1695883) (lf 1695883)) (lf 4765294659) (lf 206716307161192) (lf 125351036780568)) (node (node (lf 156136825372684) (lf 107761266884616) (lf 156136825372684) (lf 156136825372684)) (lf 121510062301381) (lf 3490077) (lf 1026915279751708712)) (node (node (lf 10994466657705893576714) (lf 91270471270436) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 6510321741) (lf 3342703) (lf 918828887084367916))) (node (node (node (lf 13221568645) (lf 1026922976333332538) (lf 13221568645) (lf 13221568645)) (lf 1107989974220161174) (lf 15168258218) (lf 1144016568389681163)) (node (node (lf 10805715085) (lf 1144040757645852744) (lf 10805715085) (lf 10805715085)) (lf 15369609413) (lf 69826438225983) (lf 981884780365135896)) (node (node (lf 1335331) (lf 8781388846397831544844) (lf 1335331) (lf 1335331)) (lf 14027448519) (lf 3375413) (lf 1035930175722176552)) (node (node (lf 11068532859376786292772) (lf 114361960628286) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 17114587343) (lf 3473789) (lf 918828890037256236))) (node (node (node (lf 40134926082057) (lf 1144016568389992506) (lf 40134926082057) (lf 40134926082057)) (lf 855787295844155546) (lf 16040730801) (lf 9060679752)) (node (node (lf 12013723795) (lf 1144034160576036954) (lf 12013723795) (lf 12013723795)) (lf 57729259986953) (lf 3187075) (lf 112155286831128)) (node (node (lf 6778331173) (lf 108861583835156) (lf 6778331173) (lf 6778331173)) (lf 14027448525) (lf 3375425) (lf 139646433034280)) (node (lf 3288719403) (lf 1859747) (lf 6442647563) (lf 837769592691966006))) (node (node (node (lf 1155085) (lf 1035940071326974016) (lf 1155085) (lf 1155085)) (lf 96114251522628260181950494) (lf 2023651) (lf 8053850123)) (node (node (lf 153933305790484) (lf 9396248588) (lf 153933305790484) (lf 153933305790484)) (lf 14698504387) (lf 3162383) (lf 1026940568519524376)) (node (node (lf 127005875364007) (lf 909820593955225642) (lf 127005875364007) (lf 127005875364007)) (lf 104576584825608357357961290) (lf 3359067) (lf 6863008545114027376684)) (node (lf 16040452263) (lf 57731273252903) (lf 126450682626059) (lf 1026920777310076982)))) (node (node (node (node (lf 1597603) (lf 1144014369366933558) (lf 1597603) (lf 1597603)) (lf 3422855189) (lf 66527500738633) (lf 100060390408203)) (node (node (lf 1433759) (lf 119853210615880) (lf 1433759) (lf 1433759)) (lf 15235326147) (lf 1040507) (lf 837764092583575576)) (node (node (lf 4228112407) (lf 122054918258696) (lf 4228112407) (lf 4228112407)) (lf 990906280989769868) (lf 3309863) (lf 100059853537320)) (node (node (lf 11611234467) (lf 93469628776486) (lf 11611234467) (lf 11611234467)) (lf 14832853197) (lf 3408249) (lf 94566053576748))) (node (node (node (lf 11074183301) (lf 918836585008037946) (lf 11074183301) (lf 11074183301)) (lf 11585104751532957909034) (lf 1957999) (lf 119852807749643)) (node (node (lf 11879456905) (lf 981896877006602316) (lf 11879456905) (lf 11879456905)) (lf 1026932878448541828) (lf 14093884496544365527102) (lf 100063611633688)) (node (node (lf 11476967587) (lf 104463000387596) (lf 11476967587) (lf 11476967587)) (lf 14966972619) (lf 3506485) (lf 112155286831144)) (node (node (lf 103915728511147) (lf 114362363281476) (lf 103915728511147) (lf 103915728511147)) (lf 193520556818524) (lf 3383707) (lf 981879284820557868))) (node (node (node (lf 79174032212100) (lf 1035930176930496570) (lf 79174032212100) (lf 79174032212100)) (lf 12685099180) (lf 15973613744) (lf 139646433034251)) (node (node (lf 172051) (lf 9371981937213971415130) (lf 172051) (lf 172051)) (lf 57729796874249) (lf 3318163) (lf 8053587992)) (node (node (lf 125905692565667) (lf 765699907918315546) (lf 125905692565667) (lf 125905692565667)) (lf 1810629) (lf 3522881) (lf 1144026463994478632)) (node (lf 3154468903) (lf 59930162274341) (lf 9329115160) (lf 9371783759039157452854))) (node (node (node (lf 112709673787525) (lf 1026940568519524416) (lf 112709673787525) (lf 112709673787525)) (lf 140200551866527) (lf 2023543) (lf 1144039658134208523)) (node (node (lf 6107389979) (lf 1310843) (lf 6107389979) (lf 6107389979)) (lf 44535388921869) (lf 3162391) (lf 126450683084824)) (node (node (lf 8486322024707295297670) (lf 13154648132) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 104576584825607806998102042) (lf 3408225) (lf 8043600165833586163756)) (node (lf 11215841098488869093392) (lf 131407143526567) (lf 837764092583575559) (lf 8043699250522946633782))))))
set_option maxRecDepth 524288 in
private def p17507 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35408440e7823e08ac0734a6b815a00bc182807a8a570f5c2954a69891e132a19bc3370595299e0f5820488a311442654a6587960fb2531c4450869116622c84b294c3028c1ad4a5f825a0a1252ec3a10965296e146821304b129160f5812d0671279e09689e694830f4421b4a3d852e0b0a518c4470149279e0fc89e694370f2c21b423f841608fa508c33706b507260e484b29403007c15f49f3895e118a2ddc5bb0509275e0d581968b7f27a40b445bb83f2132a2d9c1a90109132624684ca83af13240fc828c832f075c0cb452f93da0f9a0cbc52f032d16c6255855f052116ae14f847c898b07e4262828c818b03141ad423b81760212119c23308f208ea066c0cd01d50eb609183ac89bf019c26f4289893e0a222d1c4851481001602680048b37128c51e4599894629122cbc49f14210dfe24f8a1a80b7011c02d4059808e01621bdc4a106fd0dde250837a82e312841bb404b809605c203dc06700f5065e0358196820301a408042c5809a0b12173c06d05cd0b0e02682c2858f01341634173809605ca075c04901d5039e02480e685cb01b417242e980da0ba225cc49f097108fe251823e86fb12841be437989420de22c5c4a113ad090e25182428483128c12044bb893e12ea25fc49f097d15162d185448a13168c28445858b46162a2b8c5b30b6115b62d985708a4f16cc29345118b66144228dc59b0a3515862d5856c8abf15842af45418ac21502296c5610a5914662b085188b0716142c1457b8b0a15ea28bc5850a2d164e2cc85928ae716642b9458d8b3216322c8c5bf0b2115562aa85968b2b15542ca44ab8b7612aa2dcc5b9095516c62d884aa8b6f16dc25545b58b6a12aa2d6c04b0b59278605a803100b927360398a008afb00fc4f942f980ea0be2044c06f011105e6029817882ff014c0bf417d80a605f20bdc05302f5069e03981a68597015416540f380a203ca031c04f00c5021e0378086810b01bc042410b80e2042a084c0710211043e038810e8aa3014c4e6452b87aa008228ec5990a551416057851c875b136c07583ad0a0a137413b4523871a0eea28fc44509a3135426844dd8afa1542006c00d09ba147a0ccc523033113de01b89e080bf013c01a805e8673031c19c80a489bf137c03d43558aca13a2045c08b06aa13da38ec1f9051516b60ef8a308acf159c2b7c5ad0add080e03981e7014904be10180a48187030c09745758692118a000c22b00010d562d5857506a914ce25b827682d709a438e400989d614ca000c047000215f428f81710012000c0b54001808e13b42828000946b06a410244d9801a022c51a84d889bf137c0454a59827e058a27cc4f90115295e527829483d3014c0f4419580d6065252ac1fd0529294e134828e94a317042a5c5b30a95293e2d0855a89bb15f426e4499893228ae255859f0b6616c20f4c1e9145529364fc83be9433120424c45798b6615e22a4ca190a9116862d185a089fb13f40454a4b8416088a2abc28f0aae1522524c20b0441291e20989dc948b08441398240948702dc51c45bd8b7e16f45114a41841609042a485bf0b3a126251fc33b014928b60478095145928f61058a3c8a47022c51a85228a4316ac29044eb8b3613aa28ec04b030a1472074c04901d1136e02484da947b08840a48240947716fc2a4456b8442140e510849889e7140c279452f8a46140e28181fe8a3b009402c44bd8a5e07fa144c2890979137e27b85ab09e1135e05581ad03fd001628e851f09ae137c274856b000a016a2b4c59b0ad1000602c800101cd14c627985038b5a14c227dc59b0a05136e04584fb09b6140c075453589be14d2002c005058928e60378a2c89ff16ac27f4a2f80b2022c51784e8946f16ac28e450d8b5a14322b2c5ab0ac928d62d684f89467022c27d84db0a0603a20b5c0e700b213fc2d584e882cb059400a816a821b01c40864a31827605c2297c08b0a5e28be2d584f6945b00e40424a2b827a05e2030c04f00c1284624084bb0b5f275424b44e7802e007c0b142898b7a139c143c5af0955027e144809f050d151e26a844b099913962728546829328442a44147828e052423e4a2987320efa513c4830832125a512c0ff0229288e2408a14940f281c2a44a218b3e14e62d9853889c31684270855b051d287e0fd828e942f12ac1e08a170b61138e2c184e30aba0a4250ec9e90041155e27385569437122425e4a1989ce155c14845438aae16fc2a14a178b6615fa50ac49f097914ee29d829109c2156a509c5bd142316fc29b4a0f844627ae25589eb0a7528361cf84b2941703ec285c4e30a1528262bd85850a9d15de2df8576940f16fc2ce4a058a26280e2d1853a940307c40d349ff87420adc18e49fd873e0bcc18e49fb877a27e62d085a30b0127de244826d045927d60a0813f04b127ce06980e493cb0a844f240cf819e03924f8c25d04b127be02a8491059527b6255858b13d7168c2da49e98282050c23e49e7868e029209ac3a707810176027805c8267023404c8132826304d404781308f3f1e7c12e882c93cb01d419e82f893bf01d414e89de93c70cdc02a829b0595278602780c100b9277e188833505f1277624c83e30b3e16262d9858893b706dc4ecc4ab0a5616642db49d787220de24eac59d13a716fc2de49d1884a12724e7c485093527360a281ef02fd) (ReplayFast.packedGroup 6 0x1406034806b14fd0d1e1a381f3014913fe25185b689db11e412944eb82b206e218bc5a1092d0c4609e8178859f006c0098166858f04f40be42c388f61032002c3cb07dd000e0018004848b0ec41c440b589260f24204404b8272078c0254031816a00c2102c12b0d0107fe1ca8a2483bf12042d784b8832b0a2c534828483070cfc1c283ba82bb0f5417884308277005c07241338342072a08fc03d010903d614b832714d613d42b482c281d3120c1e38af3092d039e27a851b02b9027625c89d50935023655383c280b30e14085402587320f0a007c4d50965002e2c1855c8003000448380dd02662c5a000c04f004a0004005891c80030004027800f004a0b3a007c907009e014401289090192014c488800100b20bec188831712360cb414c856f0a02039c00789150242046c48f890b048a116449082c712260fdc0c385f4801f0094027890700a2003c4844059813a02341ad402580020b5c0998988801f0324074400182662d044838055001e25ec0008b3900aa263c4ca400180aa24bc054805112ba014c4b880dd01ea009404d8099011a00644b18109047a04ec4c6811f03c600040c1896d040a06a40de805912e904ee00c8099021208f404d808d00aa2abc4ba8a3500b3014c02a89710276077c05481950a4a13ac02c81891329003e483805500a22574064805312e203745a080f50132006428281d909d2148427f80e7131a003c4978963155e04244ba823d1549003e4838b4100aa037407a805312e21414276853503b20614057808d001e07fa4c7c2df05ba264c18c898e96870e7c18f4b41809e015448c4245813200641228108937b0e841b24907937a241c02a804f059e246259fc1ad00f526f64838055137915be2b782e692af15041134907809e01541b08957120d2b1e24b8a2104450fa656383e8967b16f450c4b3b835a12f259cc08d001e021a59bc5030bf12b2e5658a4a966b261416a8980966711d411142cf92420b3c48b4b3188d6088a4e0c59f0a7217e24acc3c907dd159e29c8226858f0a64196809d01320fd420783bb06ea159c163495792ae0b5c4ac49bf86c225fa4dec9bd05ba0b444e249bd937a0b5c4e045b385a226fa0ffc5b303fd258e4b18111125d03d602a805112ba03d44a84a9d87422a72597c48109712cb624883d108212cae1798430965312742d38b278b0628a2207c48b081d159e2b382e4944709a45114b258b3e2c8e29c82209643055c5244acf959e127258fcb1b12310b1629d8a4a80170154027891905a62482001c00b00060b1258ec39105112c6e16a82db13792c665638220801300240ff4b1780a22c54027890c962b253c07a895a9627157c2e14b118a72088a587ca030b01103e02a80530896103a586c1bd0409266e0c28183133505ce216842f0811001600281729617097412a4b09806e0182583c3450595114626a8450960b0f442044b03862a2c0614e82f895ff123c2664afd828e05e2299c12303ca14ca066c11b01992bee05b808495f30a9423e42eb873e0bac5364af7857a00fc1f84af58c661272579c59f0b120f82578c44b0916132a577c483092d2bb621e830895d7125423e4ae588722b92574c03300c12b9e1c382a106e52b96156841f07c12b8e179832095c30f241f6430f887a01e42db8573061d2b7e1c883a702e12b76136829095b700f40444a4180ea01cc5204ad982de269256bc5b51406088256ac39914f92b4e13085478916151a568caa7077d2b3e2cf853914952b361118acb8a8216a424d4ac987c62b1e2c6853c8cf3082407082228bf3082411145f38cf217cc20985f88cf3106c2108678958b27ac5244ab99572167a561c07500e20e741c64ac18b6e16341f04abf879211f255ec4a30ae12aee03a807314c52ae629c8a4889cb13942d44ab78416283a55ac07500e20e32559c44508c12ac60f7814502f506ce29c85710366089a0a5c14b029a11f2174c32d05320b1c2b382e8955f04a41278108955b079c0de8aab827e069a2dec5bd0b392aa651589ce87fb0d9c15184cb07fa0b2a553c5830b7128ce0248a32954b06ac09d819485430cf41504aa39406156a550c3c707c51a06068810886170c2c34042a185420b2a54fc2090a82088233ac3a707220efa185c6750b3e0c2a33ac51114f619d254ec2b706c915b62b6857e953712541b94a99892a08da54bc2b707e12a560d089f095270f2c2184a91873e0bcc1c34a8f8a2e16e2546c4af08b51a161d3837686170c2c3428a8b8902126a185c4d506152a1e543822295130f3c1e68020950f11ac24d430b861619d2097c201025d2a1622284c894f309742594645872a0df2319ca4f05210c2e18584a90c8a29e428b855d0c6609841484633891a2a022fbc1a1086515ee2bd837686170e641858a850c6617dc259460f8956119424d45f780ce01ac53d825d0a2a183c28e81b902aa17da542c4a300d201ac337c287041628ec12146678342094a185ca790a2a14642b9830b0cde1284255430b80da019c1cf866706160d24541c44508b52a0622284cc94ff082c1214a7d9456126a53dc39914f301a403381168a9b15342d0849a94ef01bc05b80a494eb004c0b14a73873e0e321aac03d010d0b16162835500b529c627f84f0805300a4057819105ba016a537c3d1086100c6018808694db0ebc1c3422b824e)) (q (ReplayFast.packedGroup 6 0x309e1c985b4984b00cc02e4c239796151a610c1ff140a292a60fc633092d30761058c1b81c22b325e0cbc117dd306603780750641305e15083370639305610582690a75304e1e682b507d9100e201847c982309a4357428b825a0a2a607c33506b51036249840c97f32fe44494b15962a2432603c20b180d303615b832298170ad41b24c09888610ca2a9c0750aa51dde13682690eed301e1348240980b0e8c1c44c0381362baa600c52307152ffe0f381ed08652efe0478bbe97cb0f2c1f78be514eb010c1f6416388f605040b14127824e03540794555803629d22a9c29d0041110622085550aa52ff60fe87608a7714ec1104bfb83ea05ea1a1c34305952fe64318263103d2fbe1348290966b1f941d387e68bd72cd44864181800206042f54be188c62fcc22e499b8eaa1da41a7875c932f124c04d847c8fdb2f843f6490f84d21f4238fc7290e76098c3a5416b97de05ac38f41818302243c4cd8996836b07f40da4bf785a60b7c48c4bf586d227a25f8c4370892069a5f2c3cb086e29641f7409b842a2fc204cc053013602620c0c18117c92fce19d835a97e3085c0104bef84da09cc3954bed83ee05ea4eac48113a90276240809c97d70e5c4d847ed905a09cc3f649b1869e0f0a0c0c18b030224424d2c921136206144d24be9892a2ade10b847c897712ec55b84b883bf0e8c0ef4ab7956e09a43eb83a70fa92f9e13186d297cb26844cd891297c708742d54be184da09a43ee40f181e22a6a069c0d308f9061e0c389a10312244a5efcab91431284e5098ab693ef05bc4fb409980a202641458232830f061c0c88910898f131c23e4ac982b22b225eec49108150fa61f48220974705645d14bdb8df20e4c3784bd98122023c1464bd7962612ea13ec27d089a133258ccb1907c52f56158836497a710ec5e94bcf88762f3a2dec4810b792f4e0ac85b5178716145018227044203742398bc306c92f4626a84ce979f05643074bcd96b61fb25e5c4d50896141422e8a4508b52f262b084f0978f13542664bc589aa2bfa0dbc15903fa06da2c5c4690b152f0e15483e69427284c5ad4bc19546088a550c2270a72141a2b6c41515410c262b6830882c70fb4021816293ab126c4ea84ba977f02841ad4bbd8ae2170425c4bbb8746133a307c60f0a820884237846b14f90a3e0fe828e8b9f00042e74bb99762094a5dbc481090a120c40e4bb584aa095c0398bb0976701c403982569763086410d80208c1f16a4307442b84a610ac23e4b3396660de256cc47515b12ebe0aa822095b32b641b24bad82aa2d6a5d5c5711753156414a4b9b973604625d3c0e1044d2e960d68226920f241c232846f15992e8e50c8b2393ba167c2398b22963311ac58c4ba1932612725cfc5a9139d2e762898519140612ac23782249737144c28c8a03095611bc1114b998732045254fc43b153d2e5e4be898b931612dc4c34b9582b2055c38a4b9381c227025c8c80d110209b44704a9f82b22a7a5c7c15902ae1c6a5c6c399072a23525c5c05701f509e6109827901a2096259cc0a316710ef61a783bc9713107c39e4b8788f6094a5c2c21315d52e0e5018585044a2dc41f34b81853a2dfe02082be96fb01e408b490794fa16d4235890696f721ec03c87a096f30f3c0af83ee96ef03843834b7582aa1d925b9c0e10db92dc615480dd06c92b26564822696df08244fc4b6d87360e644624b6b87320e6c46148c787320e6c4634b69873a2d9e021803f06c91386270849693f727ec50c4b65887615c2387c15902ae1c3a5b1c54116c311ac11042798426096413c810a881311e423d840894b7042c52d82568b2316442ce4a47878e120c5234b5f84c2287a55fc495157d2c9659289ce96bb05645adc2090441255e4ab84aa816b2564596845f016a07a25acc159044d0c3603c830c953f2a7c2554b5783f615d25aac9d903712d4e01d808696a309b42d84aef88262bba4e0c26d13810a4e28c855f04ba27c412980fd04c2045c149807703f6073a5a7c10707112d360ab8aa0969709ec5a4c48f099d296e0858a5a89db13b42674279842609e41294b4793e2094c094810a93db27b41f14b2584122c925a2c083039d2d06248847c8ed7109420c876a837f06fc2304b3f9326126a59cc0a105192cc6246847c962f098c48d46578002195a31cc0010c712bce136891a95c704a4145400b80160a5256cc0dd0445295e52b849a956f122413684ba954f119c24b4aa584f6123c2694a6b89462ada534c2691432281c11f4a219496288450c419581420652152c2a5053a0fb251ac14d027e0fba515c12701aa042a512c15105520fc24fccb250939270629d85f8932b15c42da859f14062cc424b49938ace167a4c7c021043611f24c6c0ef01b525ee551829492eb02cc0454971852a293c24b496393f212724aec9f90785052653f8149149116f62de849a925f09a442d491f9382273a48dc633139d242e15d890982c20fc2483ca0304451536240854c8d0311dc340459b84d2166a342c49f0ae2167c50c468187922b9a337c4a30cdd17d624f848114f916be515849c861f0e6c18743fd86da0ff22d1c4a30b4503a620980e88adf106c56c4569805a2cfa29ac39f15c514961c88684826b0e4409a41838256060a02cc12b00b11486136837e83af04b40eb451b8176021a282c4d515e1) (ReplayFast.packedGroup 6 0x2f2a3b5c41f0ed5287601f8a1c968b00f414e8315057d2cee0558b3a963f2c7c4e14ae585360afa553c49d0b3e16242d0890716e20f821eec3dd0afe16042c485a1154e2b920bac251168a2ec20a7c175029d335615b8ae093b32da42df41bb80f20e6c4ec81ba98f3113c5374975887a31e2195c1a5029d07d6195897482f708dc11c81f502f5150e094828c845b150c1164cd3890a1262668c3b11521333e2db84ab0b1a15041f14ccd8d9231543634ccb887605642c4853907c731dc1f140f98092011c07c4cc99516331e2d48cc58abe2fba55ccab9151530462e18a14946f14ac21b43dd872e0ef20c7c4550965008e0c782dd07ba008a1f4c20b07d127ee1798c6f06c90eae1a683ab13f516ee1e58ca307e614d401d81c5182115ae20984830ad516b6084810f02560e1a274c5bb099d016e02d84e9146e16b4661883b04da2082661c26304e621c2660c33505f10f862da846d07c12d1e12e81a104362d1a636cc6d07192a3e54781fe8a3700e428d4087816e00e40434cbf8eae10844594cbd888a2f1e2468bc68f7b10f421c87bc917f22fc21e87be960710dc0e8834116050c261cb834f061226c265dc2f314c532e61eb8ca2806b00d40304cb7894629f2650cca1181132d60d0825d03a132ce0ab8cb1841615aa0b9c7eb181227940b94c3b888630ea518c4491461319e15c89bc91af11b44ee466b91ae19ac2418c6711a5235e24088d6995f127407b850b0b4d32b61b782389957015c49049f1839a074c25889f099530384507413b803a04ea5f6cbed08652d5621e807907362d525d6c9eb1759329e0d08436994b00841eb81a519470bcc21b4c11810a02ec4fe423b895a0c7411d8320880f304464c826d04e61b0a201c03d0aa505ee0a3817a83db031c0f644018802101c23e43ff87fe100a51fc4cb08ee10c20f6c1ed147d28f61668a3c99430f44216840a851f0a3c5518bae993f1aa464ec43d0ddd24be21d84390f71218621c86a2903b24bc445458b8b162184131881c911b2064446826310b9326e64d87e904e620a264dc26d04d21f623edc58b04da09a43ed477986da11f23bbc7770ef21e1c13987a08eef1ddc3c282630f2532666088be70dc1304660886c097f31fb45fc4c978fce09cc41349a584ba269264ac09b1531324e26a8c64822304444a74c9183c2022a4f8c42d063d26964f8812904a5061e0c389a498233044358416382c60592647c26904da1f5a62dc3bb012e0292612c0d9021130060608c24921f09b44874bff887a06e23d1cbff08921172326c4390f45002e00583be8bf702fc2f9c03700b9165605f8062884f31fc0398c09084d14861c8864c89df038448344278be617ea054cc5b0a41025e04b809500ea01c460040238046109c054859509dd32361cc85b09783082c5e04c8b8732128c5d545fb98fe17ea161c479058519f603a8073086d17ee33e85fb0846196262bc07300e2097412b4b058916112c58249938842055c4c98a18837f12bc22281bf188110461e4841083d700745398c57070d070612e81c103d6096409480a4991312a4635c42118d5321e1ca8399109132161cc88d699070e641ca887c833b0974640819d1771320601081071769086e1e5801d0342086c2fb8a1b13e20d0408382f898ff01cc03a8a1a92130af44844c7d8342097409981d10172021a63dc3b109912f5e1348bd717dd083e10780df044531e61cc8570972b09a46188bee963310e458c4b75972a2dd43e14c7788e60882500c43b1401159604081d28ac715942b1431986320d52228c485183d0ede1db845098eb0f44219412582ae2f7a061c125018531ce1e8844f086510460a2841098e3034c0104c6f94e631b610283869403056458c4015802a2802635c157163131a62ec8c678c96308a632c48d0772133a631c273090a106c61584e5143130ae0b78c2a98c308341114ba3890210ec5d14c5f873a12ca62ec3a7165d01660d0825704a611ec06c8059086d30261e88c088223044449647eb888629ba2c5c891105609cc3f540a98152016a25cc3a713a615dc2c584b898b72c4c56e411182222582073c02d035a039c2b44189879606224e6c0d301c906265ff83388297052c4e6400383120fdc0014be380262f8a62cc2110481315e0958108925301ac034892882d30fac0b44be3803a0afa0f7c01f003a2f8a0bcc0c100c505160a281ef02f1033e01980ce98ab0bcc5394b23873a091258ccb2308ce2c62591cb23092d314e057800900b53146524878a989f313c3894169808605a2627c7b7084a1e8a626c39915a12d5e5ab83c2867f0cfc17c4c4b85ee0e1a624c3950ae1311e0218552829b069c0a68430988b0f2c2194c43888a1172618cc310ab131062228432987f0e741c44bbb97760efa61ec261177530ee1e885f69873281408a465d8cae197431c4c3784c630b232ec0010cba125430e465d80022bcc246865c986b0e5c2b84c3385c210c2618c54b185930be1048c1a985b082c1204c2b842208b2614c0fd0b3129365268a269753014c028847b08ee08e2488c91107f22462333c4451525192e000864a82730974333404b8bee06845c3400d82720034025427d89aa09f2099c25d026515a60558568875b01241d64ba583662e924bdc97b149506ce25281b103662ea25d2c5710b6a15645018ba50529))) (q (q (ReplayFast.packedGroup 6 0xba612e82e901c21b2a174c25d0032321c1748289064a12bc07086af0d9212541de83a3074e1b4c28284cf0d9e09841d743bd877e16042d089d10d190ebe20c8af4864b0384362428984ba0a241748229095e038436589cf1236169c13084070b0631942468a29074613a2174c0e10d850a2658b84af04ba006414441bf888a06fc4ef843085130374242849b0b3e152c1088131051231642cc896104c2043c0868a2b0026023c632805d162a1b82144c0ff18361b62143c34105f107de1488a4f143107ae0cd8434839b11ec4c64117822e04220e4c1931811045e210842510d504265c4874481d30bfc19284de81330e5408a85130a1e280c2bb8b3280b70a442ac855b0a7216845434019813204240d4825d00b6006424a81eb01d1026608481a904ba016c00c849501d211fc08b8099104d045e08b87d717261b2a08bccb71782044c5ca41098352097402d8019092a03a424881470212215c44488e9102a098c456841908a1042600c849504ba051c02d847f035203a40848399196e1f7c1048c1b19310426084882f0fde0e642518aa88213027c4818c8c81d3051c07488eb1126218c40f8399022d03a6074888710262e4c38040e98fda127c074879f0732082c50780e10dbd03a624f8c8c803303a4258801907120e8c1c6825d028e016c08481c90e0613bc17988c683930e6456884ef09461b4a08bc4a304c616c2084c3a3028e15f2074c4b100320e2402d80e90212127c25883890746097402d854d07120e8c134811707321c040708bc0822f127c144846b15a232a43804109893e0e8c626888681d303a4240805b093e2b52074c4b100320e241d1864b07660ebc55a81c90139006612e805b09622ad407e83bd07460ebc1d98205070a042400c8287022e127c07485710b822cbc0e4c43f039103a6240825d028e016c2588399073603a4413820b18361b6a074c1cd107e0d9454e82a903ee0274074843f14de214a0e6ca2314a2301a08bc28704ba0ef41c28205028e016c2588117118e0dd41cc8365153a0d9c09887030552239407080e912a20ba44a94117850e09740a3805b022e13bc369411784ba0ef41d1814700b6128c08b8ad11111045e07e805b09462b140a8866f032616e428b8117175601dc0fd81cc850f09741de83a3028e016c143857d91d6218c1cc84a315a10a1e12e83bd074603f402d82868aa3098411b4287893e15345ca88870732082c143454d989a2152244c399107d0a1e24f82871476283c07086df180e1b421fec39910a90ef612e822b06e612c457383d10ef230945488bbf070e32842028a8c848b29c403d41f790a222140bb88e4813302643f341eb873217d20e4c4af039105e64f08b0902f20c8a0e4c12f08b905de2a68c06828f12c425789b08133122413984b10b7a126c1d1859f0712152c614405b80b60bac258825d095e072404c83b11646091411583fd153502660e4825d013212c402d81eb028e125455a81f7077a319c58780210136325411c80db02ee2b8a1dec4b104ba016c1798c6c83ef072412e84b100b612545878ae702f60ecc6128c548393097425781f700b612c41798c6f071a26f41158131077a2c540e443bd93c213dc5a141f787622c8c24684cf025213a20e4c09f080e25f20a3c495042a051c587823880b712bc02d81f704ba12c44d88131077a0d9406e81c90aa215f444e841f13220f7c5d0457d82622a2c2cf8539149620c4113841f07be26422a8c8751082332446543bd80b612c412e83bd026207dc2578b0f13620d8414e82bf006e2c5437786f30de21b1c0928692877b31b42d681e397c60d920e4c84510f22f04467417f83c607844cf405b83ee016c15b84af096209744d8837506c204c40bf83a307660da41e5847d184a07241a1c0e1129d072636b86f3199a3074378417f89620974587868109620e245b8825d161e016c15b82b5057a05fc1b9847d01b22f2a0bfc4b100b60d8412e8b0f03ee2ad424884950cba072400d8131056e05fc1f781c716122c540c3869283930ad415e8b790041016e258825d06ca2c3c02d41c39212273202dc13b0262097425884af07e60fb40e481c7038615f423b83c915d22b9c0bd83430762027c163818712fe24b44bc8973130224344be896f005e0b44055805a83ef0ef453283bd057a304c25784b104ba26c41b08b0f026207dc24a8ab50132300c04d83c902f507de17d809f12fa101c58a803109ee24b4183898482ff15440bf81f71889307613485bc848b0ec4122848d099e2cc40948c2497ab2b9c587c36b04560e22446cc9b11190ef612e84b1095e10e41de89b111661c24070885d149623945878bea93630ec463d8b23091a08ac2278ae6903b111463d43bd887220742408bd5077a0e8c1c480fd087212a4545859f0b4e152c2c18c1d180e26c441b4c1d887212a44d8886a97ab214460e86fc903b1c1c070881c877b10e425485bd1516169c2c18bd5077a09a44354bd5887212a441b83bd10a1207642d888b103a0b125e5c47b00aa0afc2a9814107dd16b62d6838c85df036408741eb85de07aa02cc25d00b104962108124881f103c2a34a3d8732045a193c32714792a0626a8a8082d30e845ea4143828605a25b8c39d070d0ede24683b69253019c494431981760c625a8c49f16a103d616680f489d710ec275440f881e) (ReplayFast.packedGroup 6 0x9740d081ce845b01cc1a34029825209346124009815e06440048028844b013c0198c70841f0e6c44c41ff89aa310a0e6cb9d023107260d08c44838711e423d840a823f0c7c08f831c821b0434464843d0f8d043621d84390f6d033e21d8439189d03360a88a48805b054429d4019890e0e9c50a4007800e00b412e80190e7204c436880e1129e0334111853f0a162e2c41c40cd8da21ce410382090fba12540bd80cf121a015c41c4019800e006406687610df2003445140cd819a039c07f8007003209742578197172a09843868c65021a04c44b0418d845a0a4208ec53906b9039e0708c20819b001c0d4879f10de1b7c0068748805b001c0d4802d0f3e006444080ff110e0334449844318ea29bc0c982e114fe282429240cd800e06a4016879f0032220407f8b8d092212bc2a38261185a153c22784cb14de0e8c170857a805b006412e800701ce213442a802d019a218c08e853f02e3160c33a40cd805a033408ec223040e04261e88b4081cf00b4003801902122f040734109805a3082073c8e11496033629c855915a60a42016c0e10032001c37c825d0da203fc5ca819715a61c32013c2630a9230da006c0e11496015c505853e800f0064013802d000e00340668acf0416106421287470e8203fc21384af0bca04244ac8c2302a2071c3a5822508ba14dc21f84b8819b009c0168007001a006443e80ff019a10943a140cd90fa320c07380cc8237121456340e7891a082c2578a4b01ce14dc234857714760de461e824081cf140c52540cd94422222013c0070416003400c84af149614dc2bb8a3b019a039c5108ac708d211fc241802681cf00b420c84af0032003400380cd149615042d48537147615dc1058acb151611a423f80278cd60e5407f824106f209841d184cf004e23a2066ca4b0a7e160c1cc8b5712f500b6003800d003200b406680e7149614e42ac853f0b06145c257839905222fbc0ff82610fe6229424a8bba81ef0e8c1df40e7949615045cf40cd8032320c0168007001a219c0e686d4805b21a4003820b001a006401680ff0cd62b32016c02d0032227a016c00d000e292c29b8a3b041609041308c0714fe15dc01684af072a064c456848d099e0e8c1778376805b229c003800d0032292c29f85410a2e16a4577802d03fe234a016c00d000e292c29b8a3b0032009c07f889e804f072453f4007801a006412e8c87120e001c12e8835004e1094399402784ba001c4138019190e00340138851087212745d0859f02ae2bd4288802d0232076c058c5690a62135a013c25d000e209c00c8849190e00341ec862f093a2e84365859f0b4e2bd465785110a7215e4285802d022a04640ed811b0bf2088c630820f01f602ac23a8057075a136c07382e302e1001e12e800d000e009c48f87ce804f006412e8c87001a001c48381a9045204744158483167e126c2cf85a70a22142c2c186c301f603dc08a8119078602c401380cd060e091208ec49504ba00640038825001a04c4410811d105206344a7411d883e04741d18b28831b0f240e1411d883e2ca428283a7105d001e00c825d190e0034003802d852a295c2ac846b1621001e25781fb005a001c113853f0b0615d41e14007920e016c0ed83db031a0ea424d846b044614fc28b8583022a046453d8a290786047419483071676001c07343a98b3e169c28885390b06046463083c3060e039a016c05b03b607ec483825d095e06a424e8ba10b3e169c0a885110b06045408c8a290786047403b802d01560d24194830709be18a44f8846085fb243c41d42e9899e160c144c3a31451073625180ff03fe2a3c289850f0a32168428485771476161c24d849d01f203ec51483c308d211ac16f80b107520e941be8241048601b417e8c90837f02f402f40db813600841eb8aea801b0a2406e801904ba12c400680db06ca302c15e81cd0c7206fc07086b0839b03842e641bf81362bac55f8a89039a0434050812b059603c206dc00d16e6003417480db01c21b84092868e81b7003425880dd06ca0064238841f04ba12bc2468445037e2aec265847b07aa0f5c1d183b906d6043406d80e10db6172c1ee802118ce1b5a238c0e10da90ef6241841b092d0ebe13481f686bb15fc2ac8291187a0efa177c2e1143503a605680e8832f30c4148415380ee28f2006c00d05d20a2406e8019095e06a41cc80e11992054c1ae81970d761c2424a82ef0832293461e8af485df176c6648709081e1c120cbc0dd05120ba4006839901c206a400c815306ba173c098825d096212bc1d781970792302c5a0890905de258408880ff00de265c35b419781ba17740cb86bc875f332406e8419144e293457a85a7074609842c18beb153a1ad45a486f286bb173c25885d10dce1acc0cbcc0b06ca125415e809b079611f20a9ccc902a61744376819708260c9620786e8832f2bd40bbc2611979054e1cc820b083e12744fc8af50b3e169c2d4815302ae099413385110a96160c2af8a7b07860a541a68353032e12f453f80ff0ba50036174820b0512037400c825d095e192c07086b90baa175c37a86e50bb212541ca80ff01c6037c0bb870318d21bfc2418419144e27e42cf85a50a9615e42c98c2d04c2133c6328aff07460dac086843f06f20c94238835d0dfa32cc00683fa864b12c41b282bd1816026c59880db1511)) (q (ReplayFast.packedGroup 6 0x1d420a6c14d086903c61d980f0845f023c04983ba838714ac22d411783960bbc0e7409d8926045c21f844b046a02741d181c3080a0dcc11783fe8387045c21f844b046a275413084930465045e21382c3151616a42af81c308120d9c08b813113160a420e1c49303860e8c2de836b0aa1070e0e1849308020dcc1188131172d0b0e2078235997e109420f876e846708cc11a836f0585070e2498b2d038632b20ddc43d037514265248aa314a5012e12e804a8a0b0d7441c87fb1162002c45c886f115609cc0cc8c8d0152009c21c83a701fa226c62a88a286bb002c17e85050a122a2c290859f0b3a16a42a5835d0abe316407f8bef10cd142600585088a432bcc4104509923621c2282c00b0ffa1f4466487e086ff0bdc218435d84e6274c51d837f07460d7462c446d874e2c721aec0fd187d05160a28bdc85fb0bf43f082fd1986208217ec2fd04c6243c3fe414b82962a02157c1f1055d002e00588b108da135c1ae843b04ba1eb226bc46d001622c40cc88ab073212ac2a084cf0f5a2d743fd84d3891e09ee13d8a80899f135412e8c5f14ba051a236c00b11621354236843b08721eb4192889a88db20e40cc88ab073212ac2a08b210ea90f6e222833886bb135452e8c5f06ba051c26f435d89aa317c52e8899087a1ea40a3c48d028d07361cc8498823b05dc148400b80161354373811d0d42073421c86e3064b001c52e41cd98d61a4208ec5d10dce10ec26b8a470649016e20d88ae8017066408e800b116221bc455839901c2123402d87ad07b610ec5d281cc80b7135402d400b823a1354005838f0a420e6453c88a70ba6104c236400b823a1354005886b10d2133c21d84d3000e1e52005c11d09aa1234005850500b729e41ce83a1028d002e26a88a70016133c070835d00b6144429c82611732046411180fd0362081c2eb44d38872297443244cf8332313453e83a309061214294414789aa142208ec4d5023a21bc41c82c504c2134c2228afe823b135408e8399072a175444f814714b9047608e84cf0c7620840708acb0906176a267c4d50a0a123400384cf14ba317c21c883101ce225208ec4d510d6229c41b80e1091a04745254505891a133c26f8cbd04c20e842ec8af4899f13540cc85710b62167c1308aef0a8e133c45483a315a1002e52b800b09060e8c28288ae8bb7103c43645219586148432445d9884e123426a8445197a12cc0ff84cb0a562a320a5c14b055d175e58587a88bab0e6c1cc889688e30ec423844d3907221bc13187fa889f122c22784d28ba728043d343db82b21eb2000c00107b508b6000822c8673000419c40db8002036a2e7c001143905d600081748b9b000451b45cb800228c2201c001080516960008c46838300040e0419d800206722c9c001132d16060008a888afb000462d457b8002263a0c4c001031115d60008bb88aa700042a945698002300a04dc0010135153e0008bb08a9b00045da42038002080a097c001025d14c60008a768a57000452240a580020292010c0010041142622281a10a1114a626a850516961fe2284c2af0995137e21d864c88e312345ea42c581c20b12236c40f1151103626a8a82855f298c1578c4086a310842098752852f000422284d508b607fc55d8a3f0862291423b8a8083c32c144f28c788333000424f84a109460a5c206865b0cc2197c452846d079614a444e839d09c60d44083810508e20bd417b83851762008423e8137034a27bc6228a31014e14241a387af09be01e447e88f511f223ec09181e106620662284c001093e10342368297094222941a881070cc20e741e584e308e20bdc01081a5188a11245d881050a1111c60008107073a0f2c2718a1b034a304c0104351893e103414b846d094222943308529073a227461f84710f5e137c1a8452980020bcc1e58437034a3154274840b04920aec1598c8088e3097423844a785720afa236c49f081a1284452839d116611b460488b71172129c2528413154d11b624f840d052e1284452839d10e222cc23784a508da064c0d087af02b22e0c29481b70ead075e23d821303ae10ca284caeb0519102e0008c55020a2a44179839f13fa0d642058a31034610d2274c00118aa041c54882f3049e28dc21a89e706b201fc5a144e583422e1c65344e3857a2bdc1b2408981122b6c01c836489bf022456d803b07e5103620684db89aa207226cc0011896008226bc1590dcd0afe00082bf18aa041c65244c588fa12e6000852a881b000425084450c920ce414b435180f223da157c3d5067d0a5e2518839094611bc2328c1b0d89091627183c283db000412281a1194e10d423d89a503d9060614b82ae82370544592405586a21362029c39d06c901462508c26809f082408d40018cae18e40008051009e1872028c05300a208cc5d482610002015402982910ab61684206849b0906194a027c9cf0b52157c592829502a207ec029804f030111c60d08a9504ae11ec109812d096613142fb4415882a11c44768423116911c620e8417116110563aa876d082a1dc2205c35706b2316a1eec43f14250f6e0698a1c879f0f3c09e83ee875b0a0c6494339891a09f426a8bc708b61174265827f06710ea61318c2b09ca0ef21bcc8d9074e238a1a3c25d04a50c7665383410bed0bbe01d816685c7127c2518862849b0f5c0cf8432848b) (ReplayFast.packedGroup 6 0x4941e7842102ae31ac18e80130337066c3e98743041615ac402412588ca044c2108125079e201a092c11309ae11942108a190d0a16a418e855f15ba044c09285ce89af119408987e3090a108428185d888cb10e4635811388ca044c20f874c8227119439184850e7e125c2cf854b09ae280459b87130026044c39744d788ca1c8c39f80050eb2004c2ee872e88cb10e423284270826107c002873d0736135c20781ff0ece07ec5e78c8b0e2e004c29044d78872119420f873d07361c845a8875688cb0e6c21c868507c20ab4232819919a511960028464832b0654620446789b60aba232c4d70ff90f861f0846708ca2b022e7c0130fa517365f7878a89b3230c21e87c287a7204440189750f050896112803700a50e2e4ca846508de2b1a195c3d70655053e1e9814e83af0f5432441b3895206ca0e0c24b03ad05d61c584d880e301c40ba40b981720702276c785185e1ab21e7c15716dd01660d0805909d90c763b587190ee5004e0d08c7d06761734009801700a60c7423d83cf15290c76653831d05f1113e2e7844f093105161e881448e33121428147178e2e104c38c476b8bb21dca3acc76b0eb10e2e03880750715197e64f865f10c11f6e2a9838682f703bc0bd47d1887e30ca3e7c39d0e3a0ec41a88b8508522a923decc7f07e6040415a403b879610dc01d8c448bef12843e042b5857a0ad42fb414f842a053a3cfc7d314d2201a05fc0bf03a51e5e2228c448f1f098411f46a381c21a8a149c25d03420a4a3bcc9b5136e0b5448a433b98fa00f465a431788ca0c5a08fc33b023d0c361cd830c8ee710e421d877c8ed710e421d87128ebb210421e878e8eb31c5c21e875a89130e6c2444747825e07fa0cac3d5088a0654531471b85422c1c21a44c38eba01e438d43cf934a042a18dc4c300e50abe22284d5091a32f426882af09950806048820103e2072c0e7831b08c1066e23d847909a2066c620417d879e05f2144c289187d1d0e24583d108f91ac61cc88e2847708ec60c86b08e530e6c466428b88ee1ca414544d189aa11142688a808e83330422d47378c521b7a36dc433086a0f5417c46298da2098c35f45cd98fa00e465a44d194be132a1bfc92f0db50a2e571828b07110cfe01082f70b9901ce314807309720dfc010419589aa0cfc17c819509a11ca60fc81f10865113e23389ec805300a4227471d873a11c20a5c4d5088a123426d814a8e0b1354222814b8296132a381c2a90b791bfe21c84aa8deb1b1c21c86cc8d231a446478c968dcb10e421d87b28dc703f462a46db919610f43e446bd893e128447046bb8f7a22f235cc43908761e5a35bc86f11722d443fd4211905e08443f7425384a60a3435ac25302520962358caf90041049e093836b187d196e486865b12fd1a4642b888904c62052340c49f1779137e26f8899087a1ea2337c49f094623e4330c84700f21e4a32fc43b193919764d589b30356253232dc2d11301195e1ca839911750b6e16d890c8ca71b641d386da8c9b2fc4218464b803a0e7417b85ac8c930bc421b42f585ea29b231dc4a310b918e65db84968c5f0cc4001414588860514604432187420c82314c433086a01d425c461d8d221ba437586c50d66318c37643138626303a16dc2db1309102620486288b672c7c30e85b3123918a649089c705aa271230ecb1b059a245a16dc2db12fd08e65fd82388bef16042b445918b22125a2f2c39b072a20f22edc48f17a115961ca880887c3125c155c59f0b4216241f04113986e044c55e40558556015213ec0dd0bb5029600380a503a301cc03781d0814b001c24683b70a5209f409785650149177613184508bb70aa402945d982ae2d6a0c5c0e1044e062c07d45d7873216ba20ac4d514f1016e02d84148753120c1d445cf88ca173a272c25d09c9174e00588b2846f0f3411b4293960610ca123c047145d07d61cc829282eb091c0ba41dd83ba07d20e0c06f0381000e16b80028b9f129446b45bd873e27ea2d8c4a3158906de21d81b6833b315c0ce418998fe06222bacbb30ae914ae1ca8c84899314ac26543b9877213222c5c105071915463ed858a8a5309fc64945218a421cd420987368a43108420d88588a1b104c210874689f30e6c1cc8758889b0e6c43a444b890a30ba223c31903a502de05b81ce88132fdc48e82d7138510161ce8387071a11f41d98c2486e72c943944103820629ca0e5c373039510061f5847c87ff020418f435982620442140c281089a2f121abc2b707d90d461d88386868f0fac575410187962fa2065c3c30d2902765588bec8077111c580400181960d1c04e83510262304c2138495000203bc1ac85cf13d200845b4803b14560442000cc13084e04041ab800116290eee094871c86e72d4c0e7410188f604021acc42707e60fbc15e858086af0fbc23d847702f50d4601a8b0907e50d1e1a3841b084a1ba21a3c69108321a62080c477020108de15983ec820308e4080823685df0d641ab80a482030f3c5fd40cb813a2b844ac80430792109c60985928117126c2d4855f0b4e160c2cf85110b420e6451483c314ae0a4419480b30246076c25e808b09f210f403c8b7d0a1a32dc028811901960402161c439186908d60d08261068d08ce2478a80813b027402d423184621dbc20d88ee8463104c210877280b71dac1a8876b00b6)))) (q (q (q (ReplayFast.packedGroup 6 0x72a157c21713190a161e58b2a827b04f404e4283873a0f2c23e864b09c6026a12bc5d3074e2282129c2b30576026a11fca05023105361cc8768823f024c176811f0299086609d81688103001c0408a0c8423084c09c41c18736195a0c0c5630301017e4f0805f01820c8a0c6c28305dd04b626a844515662a04265812d05dd05760a2805a82b70bc4010412b82ba10cc0d28020824b0aa41f240cf852a077409a40b993920fe44d3404f809e107c1ec800b017204942218c3b1812064c06783d11656013c20f819917ba05b4095815b090a06343d7852b153d0636104826d0319056e0cc80cf05f61dec3fe87f30c36056c3fa861f087605644ed8481074e11b43408a1704e20772095c1990fc21e546418a9e824b013c2868413083e22dc57987f88173013c20f83d906b9020e12e81a1026632d40eb806f0106153c2ba8b39017101660a884d6809f033c092804f15761354095825d03420164531827f05da1d1a095c04f024a01c626a8445000e32f41dc800f04020a12027c125019e0e840278c3b176e125c2d4855f0096098414881250256033c02783a10096098461d8bb7092e167c29c80710fde17643a54071967a2cd433c8652809706840eb825d009604e412b818f00e1013e09581c104220864027845101c22f9a10cc80f0fbe039c36042118fde08442428c1b0dc107062408a190b3a169c4e98583043208fc0e084ba847f28642d385830b3e14e411f86790cea1b6211fcb351651086650c85a90abe1a4414888270fce21f407f85a283d732d426b80830a9d07060fb84b7145104ae067812503820206179839f012e0bac1c68a910256086418f80810afa172c0f5421988a607ac17741c1819e04940038a0c833706841294125819e049426a8a5d04be2aec1ed414b89aa2bc42a381c1021104960cd8125140213b2092c0cf03360f645d18125092e16a42af85a70b06052c56e87990cea1e6a092c3a1012e2a4409283a307aa2cf43bb84a70815066e2408485033507861cf809702ed077e17783fe833728043c2419598ba1f4456f417785e613a4272415b873215920a5c7810cea1dfa092cb2b152210fc0ef40cf87b200340928177084e104c20f87f102b6225c1cc814b083e033c61d835c82b700340a88b5b0a72156443b829102b609b444e4177801a05445b7800d02a2280440087e30efa05dc4028c091876064c0cd879e82ef15ac5778207041616a43e981a103e9054e0068439029705443074125801a054421c839b0c1d02ae0068151163100a613085da801b02ac002800d024a232c0a58001118600a445e84a10bae00a445e848f047e004c42080e70ddd04960a58001000a00340558875118612041d789711082084c09287b503fa1d6a0a5c005001a02ac43a880315e6232c332815a823b086419540ab815600340028b6b02ee052c000838b0d0a054c08e82ae829702ac0a5801308ce004c0068005111a06546468811062e23920cac49f0c75052e055800d000a2dac0ca81e1084e052a0f0c153023906562fa8819090a082460d870882ef02ac002843d02ee12540f08029047e2aec0ca423f896a148438241e181560014006843d02ee00045b581e1002608fc42e8acf055f0384384423f8026000400284811432167c2d485110abe2fbc27941e1800210f43e1837f14320ebc0fb859f0b4e1d7413085110a7215e42c1821303c22e64111811901fa11d4181830704aa2b7c1e084b1180a1aea0f0c0e10cbd05de0bb842703c208fc0a541e1801a00140f08013111a0abc48d8818855f2bcc15743179726003400286fc855f004c006800504fb33243ec41e186fe2bcc3c14177801a00140f08177047f004c233417782ee1e0a0f0c00d000a078440c837f0026223422841e1894a00340028a190b3e16a42af81e10026223414841e1801a001456e83d28297111419c814a82ef05dc2284195876e0eb43a3415b89b6111419c82ae822704c44a740ab800a003422686dd01c2112c27787e9087a00043ce8acf002620a2006c11300020c7450080ab001a004c3d983990d460e2a0a9c5590ab60c5c2b8412584ba120450c81f712e2167c13081fb0a222c2c0e980fd02a502ae006843b0952044c18e8001000a004c29080ab0d71003618e8113001a00046358125094613e42d741258912056c1f0827d07150036232831d02260494006839d0762123c28181e1091e0a04540819504c2064c2a4823e83c30784540884304c218cc5774503904621cc0f08a8101fe21dc1308c2d140e2bba1d8c503108d00362e6800c80531f3c1d88b2300520422281c8c101ce1bca006c31d108e001428186f3001a1d7a2e6c007001d049612f892f091e0492232c31d0226000450c85a90abe11940008a190b52157c24085cd17de082c60d86d68b9b000450c859f0a221204002882309e725c40fd84a9000e074c03b811901c21bd20adc5e50b5e128441e40ab943216a42af859f0a7214443518993044e04640fb829502b602ac03d826f09e51486269837e8a07002c44e44d782722d7c09944658876173435c431d863a044c269839b063a044c000843900260f84154838b01ba014c50086850bee16ba18ec39b0872044c000831d00020f84154838b01ba014c63585af09421cc2092c4d502490c7625185ae824b317c38241138226322423281130842) (ReplayFast.packedGroup 6 0x42a10dc23d0ba622c42828001144203843734201800221ac0fb85d2808f011c002419b879631fc65385a50336086a096c3b7000e13542228a8107720804097812c84e72a045af812c84b727f405d853484931e5c0c9878f1979091611d80b6818b09140b88855106a1ccc212825b10a6120c24b859f0a7208841038245018a092212dc855106a1ccc212849d0b3e14e412283c9000a054412484930442081c23e424990aa20d43998425048a1f5c24284970b3e14e40f0c1e100090916365883510a2215420f8827093a167c2d4855f0b4e142c29c829503161cca0f0c15116b5068e46c81570ec106760ab869a8237046c002416394ea0fba09bc33713c60a8c1f841058736060a04bc1510019011e0238c4480ff01fc082839f09aa025c205407f826e00f41cf810509aa025c179807f0b160c7c0d182ee826f0784082839f09aa025c03f8a91034a3154083825106d2058a082c24500ff0e7c1798ab518aa32e465d8435033a041422485cb05de0e1c03f8136848b0bcc1cf84b304920e320f0c39f04ba12cc26a81e0847f153c598423b8796329c0af816104360bdc010422f85522992115c2e113fd07a657a849d04c20ba42d3418d85021354230818d15fd05be0b781aa83cb1dd43a48bd70e7107661f583648393120c2c883fa8377244449141b197920b920c0c327005e0c140c041ab826225ba0b8c1510009009e00e8be300a60be2009c02710be06ec00983a1039223cc447868311ce05dc02588dd04c20a440b8855c80270724479849f0376223c013885f119a1ca4473801311da10e46468b5104c206c2009c729119a072447981bb002605440af8161035622d447388f3093e0d3c04641ab919a06ec013885f111e1a0c0d5843f0342086c509833f1036084c5a340138376009c009885e839307240dd802710be10541d08146839306ec013885f073a10520e3c1af052906ee3b887cb111e29543e581550ab214e411380e10e15009e44781bb1036098c4738027052203f407f855d11ba160c14441bb838e09840dd88f3091e223c26a844511ce132c1d18291164e15720e3c1bb046623ca0ddc88f04d20b1438541b18422206a0d5c439039223b20cec107067d063e1cc80e1047e19e20c4c0e11735060e21e85b482ff07941998533096e11020b1c0210b5608ea04cc3a7013104f65c7876d02aa1f1a09bcb43045d03566228a9313ca1042062c3cb15d502e62558b63093102de1e581a107e60a4c651833a812709841084089917221bc1348838808709740d08a5a8007000c152804305f2299400280a301260d0401d8b0d08bd010e00180c508be10a41f78443027a000c0628463095a27cc22f842907da0a9421684430e3602e406a83ef008615d421f8cbd011202dc0e789e1030e0762044cc3f07460544044813702c612fc2e085c30abe275429c82911799058e33788c702c605fc47587cd119e10f4646417f8cde2edc0bf81831276252c4a482d307ee22da0c1c661041614ea0bfc94d0cba272c24c83070f71058e448889316f621c420c894c826f0bf42a88691073229345fc40d580ea000c062845f08520fbc1f68043054a15a205cc003018a117c21483ef07da080c23c8aeb0006031422f82a5197a10a41f783ed085a04c41b0803513e60fbc1f680430aea08ac22f84430e3602e2062c2a500ea00140628ae10792010c2c981e908862f72062c00502a203141c18cbd030603f40fd82a5000601d45b480d50a9e2d3c0ce858100420fb423e813f0bf61c6c204847f0baa058c09b80e10d42295c14a8559033215c421e889a82c7175461c8226826f06643ca81bb10c9035600280d5038e097a06ac005155a03141c1818f188903161e583ef01aa12bc25880c50711035606a845518bd035615283cb14ca10cc021854d155903161c28381000a000c22d84b3085a071c12f816304b502be34d8cb10d19011e556845c800729940028043053a0f2c03a82bb000615a41884003800a29941e58003008601d414e85688007299414e8335079600145808189187e080c4f7847f06b6031c06080bb014e031406a8137027e057c0c380af1312261c0bf81230006244c4d7862f1341000e02382450662000c03381ab0979000e49c8003120906ae27c81ab098606c44808a7c848b26a44eb8940815f26e448a89b5135a268c4dd8331015d035665e83cb14ca001419a8b01031230fc1018491053a27bc1ad80c7018203142d280d101aa041c05cc187162a187434e869b0d1a1a64345841904e602e42cb420388fa27a406c85a483130cd41ad80c114ca0014021833500ea0a741e58203197a15a406282bb03120d241b48bf50af60dac1b08afd030e2c540b584f90489080e19a8a6507662c020f3c4d503ce0a5a0ffc6e509b1079e2168740834f111426a8abb052e07fc20680c7066a069c0f38c4108ee132454041e783ce080c1da851f04fe2aac00641a7852e103419a81ff018e111466086db003e079c1018529034d066e12e83cb0392068448581d70aea153c0fc84c703350c0e003845903a5076604f816b12f906562cf859d0af2274c0ca40af815e076400142eb9196200c136887482d705ac38f42bb81222982122c695048a1a3a026c3430dd5011e023804d12310ace15b83f283971eb40bdc1fd0375026e1e68495013605ec01040b7816e)) (q (ReplayFast.packedGroup 6 0x17ac282404985c204c41ce812700a6078c15480150aa6169401b800d162a013438387010de210e418440278262011400881a906de0db41b38049067a2794150802702120f440298c3f002a080c19d821c8093256c4c38121129e0324496806713060cbc0248a11014e031c5ec80c112f225f458a81db146501264c1895b130e04844a780c9009224b40158111130a02b407482ff03aa01ec27a84fb01d601bc2a1897c80df09d4135887a80bb042c088403d8ff621bc05488b8806300c40228011007a0374043851b06c20b6c067804f00b900f60228011006204c401e806f019e013c026406f85b6196c05d8a10807b04c4018806f17c6005418c803d06aa2d14010808f17b20a7c14d80f3162a00d43bc8ca7080d017643788b913821fea022c011099e01c2020c1311311005e00f83d7033e02fa008c1bb042e004400b80e4804701d40ad40178022010401f8039002e0e841818322802f004401f800d008200e4019813112d225fc496890d00462622008c1bb042e0854109847b092a001c02e8011002e319c022807d073a1014029822516d2100c1b3800d03a60c0c61f80c3009a262448682df130901f602281bb08f6017463389e508620d1400b849502e60b2a022c1bb00ba11ec633801701e202fc02281c50426085c0878358808b06ec23d805d002e319c0788213001a011403e8031007a039c097843117e616ca097ccc10b6502fe2198287086d011602e800703a602fc1af8595008902fe098805d06ca00dc63381bb0426003407880e708f6005c003812f086202fc2f5412f998217aa078c1bb042601740088217042a11ec24a8007073a1014078805305ea2da4201812f03a501760dd8215042e001c0b381d1004206ac14d847b0aa610c40b48213001a192c09880e7017e01742f540bf88ae111a02ec9e1017e01720d5c1bb042a085c003816703a200840b487bd0426014c00680e700c204c40d582c90cb5059e0dd847b0cfa06ec0f38a65042a059a0f3c1bb042a085c15a816683772bac08483cb035704c40d540e7914600d407388388357016c4c440ef81de085c00d849504722a620c2c253068d054e0a98a65076e136c580866682a731fc14083ad05de1032065c4ab0a5e150463b40af94920312055c09b0da202ac36680af0196000409684430d9e106c02c40cb806a032c2d38583015e1b1c5f580c4825b2a4c04f80028197026c3698a190da102be055815f0d9902ae04d86d30da2054c50c85a70b062e8c34f80ab018a020433a86c8815702ac363409b8da2026c36680af02a6280434f8007091a172458c86c7025a003a04dc6d10196026a0c1c001092d032e2d080cb0d5e0586000849c8137026c0afc2b714c9026e04d848d14ca07bc26d81e70f2d026e368809b0d9203140af86c7000a0e5c0a881610d3e10f43074161800e135462f415f81363344364409b8ab612342e48281013609cc361409b8da200042e4840f0d9e120c24b859f0a7203141c884a10d8e00140a881830d3e057c0b0809b019b08841038aea8197280c0f040358dd61b5402c80350d6608ec26a86ed04da114420d81450dd100d606680cf000a1b54375800100b2054401a81850dda12045ef86c512e207dc0fe80ca830b1bac00080590daa033406785d1088a1e5c2078bc515262ac43748261054206ac0dd8483030a138211dc6b300b21bac06680cf079600143d18145062215bc37440cd8daa1bac0a980af0199054e2108058819b0f6400586ed09022e8c5ef8b6f0d421b14359821104c2307a065c0930d4102be0ab805980b20e6434a40598d360164057869702a61a4a02cc0590d1a1a6c0578697009e00040658ace80b31a3c34d80af0d2e013c0008a010d12084c24e85a90abe032c02c8ba081971a3c34d80af0d2e013c000849d0b52157c2d38583019a12b42e280e3011605e434a813101960a445148295121a0d4c1a6812303b6091a066c69b015e1a5c027800114020c9434440af8d3602bc08d868a815f1a6c11d869d048a167c29c80cd0002123c13d8171015d033624284830d161a641e48005170a0332122c49b093a1214000868a8477001434d8a8b0b3e054455c868d0a721a542e383990bea089c5ad80dd0d162a74349843d041e1a2211ac1f104e50336066868c840304c432d41bf98fe09120c0c2cd030106b621e830c80ab0d2c02a40b9873206b40d78b9a812f03845cc408b81161d5404b875501161d342f78199037e2dbc3908b19019e001410080b9087a1c44107872d14922f7c29b8757043728ec124420f842608ec5a3420181161d341cb874e837f1d540008b250e41022e3a787550e7a17a42f681bf19aa1d4c241808a837f002c3ab84810e9e1cf42f485ed011504ce06787e10e421ff43fd8481000a05143fc82c7083606ac4b88989030a06fc490411780022862067c8a7043620dc08b807f019e1fdc43581330ba5045e458820f022e137c06787f703322aa2067c8b1043620dc43585d30c9e19442408001143216742d385a913a6160c2af820105f601fc45088a718ba095c50a8271019d08062e98a190b42045c3d48199020a226208bc11710d504ce12b80a8822f086c41b82010fee1d442e9826d041230ec45789f70a8a045c2ad8a1e822f068412e8133022e05441ee824c8403086c41b8213116208d4100427f859e) (ReplayFast.packedGroup 6 0x68413081f5182100ae14886de804f127c0bd401d805e00742cf8161004e178400e859f139e00ba013c01d0b3e013200ec01d004e084c0dd402780560544013801d005e00340528082803b007401581510a9600bc002804f00850076013801d0a9600bc08b8501008a18da015c01d005e00ac0138539006201f40244031803a14e40178b61030500ae015854b0a721404018402b8056060a018cb5b0c2d00ae29c8b60804f00742a58511005e0194034806b006200240568027006e060c234847f08d600ac14182430c59009e288801d005e00c400480ad000a054429c852700ba0c2c2418b5b0306057c013405d8a2200bc0188009015a256466a808515c100c653d860c803b017400e854b0062054403382b30085019e00e805d0062152c280806680630bec2a58501005e15e429c858900d201b4113822116b60374239847508d6185c018800100860f944ee82a9095216f41be862c80bb00742a585010a7218ac02e860100de2d6c008861680df152c280801d02a20014021806782ae178a02ec54b0a4e019c03584eb00de05c4021401d8af214e4293806900da019c0358087003a02440388151044e088406e847500a6017403781b900ea198a02ec06900da181c02e860a80e300740384091803a021c017800d010b14e4293815102862d6c5c280278c4201bc2fe401d810e007401382b702c9009e29c8027003a054411380dd044211d4043852700ce01ac029802b0c1606d42f8402b8af201a40368644803b0e840438539003a0ae41f98ad9010a0bcc2bc852700d201b4033806b005502161d0853905722b642bc852700d201b4033806b064200e4029802b805613ac322860a805701a403686450cd900760328539014200ac00e82f107aa0ac4153836d098900ae032802f0742021c2a585010af21624034806d00ce029c2398475041200ac0428a9d06ca030c1548001057e0244492821f07ca24d4493866d085a093c1bd893702fe24ca048c3a1017e0d92042c06500560694010820900d201b4068808514862594217800501a61254061408580ca069401080d100d2019c495402b841211cc03280c1010a00ac49480d10042001405d80c2810b0194034806d00d6259c21b80d1097100ae03282ed062a0fcc06180bb004203440428a2d012200aa061c0c7005d03061d080c101860c541b240c7809e188a061c06d00d6266410f89548183019c0358931043e249205dc02f0002019400d811d07ae053c095816d061610fc0e440a78a72088c06e8a9d0742021c1b280a7017602fe18a806d15f6260a05dc0650a7200bc050806900da019c4a1892b085a10bc127894708fa24fc1b48945096e2e140278b310cfd02b653d8672814f0e8429c822301ba0d9404380a700d6019c49e40a780da01ac18a8afb12ed0286103822301ba05a4633854e810f009c2d4855f0a7201940d0808703ae07ac12e806502ee01f40d081510442081c54a86b504fd021e29c800700fb02dc0a88227044203741038a9d00f706fc5a3407589520df2038c00d005d01be033806b17fd01761c9837c809b00bc1de814506150126017804f16b6188a021c5010c6100de2a585010a72078430b4031953a18aa013c02f00d201ac0138031000200dc0a4862700fe18fc1d080430c06134c3238ba3022e190c2cf82b7079614e43208ad90329010e0088030806f0544002864302ae179a018c02f009e186408d8642804f00bc0068151004e167c0178b250061009e017800d02a218f4033806b0a4e14e42a5802717fe180a013c02f001a054431e8065004e2d6c30c8001041e2c643214031893a000430c402f80d201b433b839914f6143c2bb802f0ce214941bb868707461354542402f8cee29ec2878a3b0a0218d403f802f0cf619a42878a3b0a0218d428a85730a3a01b4033806b037e0f2c308843d037228940d6402f8cee29ec2878a3b0a0218d403f86690a2e0e6421c85b9093e136c343402b80d201ac494853112bd009e2808626802b31ac38a4009809e000450040078262005401880450022001c00480cf0baa00ac02784390d6d00265c0897f125a06a4004833506b6030448682dd131100260048984800f00c44968015002206a44c18007130a0bfc01580098012260407a89be80132614004897f05b22622004c29b16fd001e0188015008a004400381a9004e260450880c717b203044bc81d312fa24340ed803f15ca25fc0048988804f260c018892d002a011400880070352009c01789be804f2efc15d828d12fa3004160890d004e0d8c4bf865b060200ae067804f1135009e22c89791312076c16b819118a500560188045002206a4098894f125a00ac0138981002a260c1968299006e010c1ba8ac3073a16b402481ed1309012605682ff036201ea021c00700220114098894f006224b40138981002a260c01b8299065a00ac0d4804312fe0d7c0248985015a0bfc03d84f10ac20b9a024c131177e0aec27b845901e60a3458a81cf12fa06842034043925a06044c28bbf00b900de0988be312fe0c040c08985177e0aec146897d05d6013c07086f0802b00440988031004e26044968049002a00745f18cc112fe06044c240158022011402481310062009c4c0892d002a0d944bf8181130a0c4c5df82bb0182010c32d8504802b00542a98b0113be00dc05180a10086))) (q (q (ReplayFast.packedGroup 6 0x544524853f0a72160c2ac8037171a2fbc29d802b04c2098c40680f70bb500de52485410b5208f40b0805d006e2ae40154029805229242a085a900b20584002805c80b300a452485390ab2082c5f7853b005609841318059150100a601481a300d6017c015406b84d20b1400b4029800a01740b085a90abe169c2c18cc714520a4401583a300510176013804f10150166247880c8097013c4ae8160808f31fc08083cb0742138c06d403d90121dfc3ff800b093e0d3c117830e805f024400681610b4e160c0008007092a16fc5b481c100160164252837f03fe19d45f586bb008e1ec2013c0270452013c104848518361b72013c091004e2bcc017800d02a20fd41188b6e805f2bcc01383f5090a00bc2cf803c805f2bcc114804f005e009c1fa84850a722d6c0a88083111a08c460f402f8452013c579802707ea1f24017802b0096167c2d48539010e157c0e38b5a8097121401ec231092d00be114804f15e6009c03f885d07521dba013caf3005e009c2138229009e23bc222848d00d500be5798229009e00bc04888ee805f2dbc0a8800d090a125c2d4855f005e31cc2458a41046a151a017c229090a013c24b859f0a722bcc33c8708804f08a40a2401d81660f0a005c027019e00740278027003a00bc01e81610b42066403d85b5019e10e400e848102c216a42af85a70b0616744e980010016004430287a70f2a012c26f829112e201fc13887a518ba017409a407b803a033c644808a807b009c005801d005e00443d7402f8012033a016c3cb1709009e00e802702c2167c29c83cb07de05440664027803a017c1ec811b0265007601e886f005a084c01388a31156007403d800b11720e9c61d802f090e004a03dc02d007a084c32c807b016e06145324079874e00ba00ec03d003a054c005401d8f5a21bc455802711460e4432a819911720e9c00e80cf0116055452a81cb0ab2157444d85390af2160c5d7813508ea0d241158ade803b10ec0ac8b65191a285c4ab8ad70ab209c413780e301be11cc235820d052a14bc340801d00b900f63fd8209007a002c45c80cf10de09b404581570a7500f602f88ab004e228c45c83a7007900d65bc80b703362992016c0e7004f00b43d688ab004e1fec01a807f113601e40c78016806b009c3fd88ab073200b43d68199006a226c21e89eb04121eb45d7808a806b009c3fd8035010214dc2fc80dd1539020641c80270ff628ec04088b90dc61662040c39f0cb2103c238402790de00b43d6803502a6022c0aa88b903fa009c284889b00fe20e201ac02d0f5a0664067839d17a60e64455402d806a20e41058081006e001443780890059020601a808111360e6c41c81990016033c45c86ff198a21ba01ac081113606fc06784391876004c0cc839b0b6e163401a808a8103020402f800a812312342228abb00d5021e2508c48810b258c1df407596ea02ba038c41b084a1eaa037c28b000501b65a787da80d7135422e84cd0386132a034c1610c71019e247800103d1011e0ac804680cb01fc0df406394ce2f8202fc7970796123465e815303e213441258b3080b305842cf80010ae21a14250802a80ab09dc26e8058803b007402a405d803a077202cc01d09f9014600e84bc809b2c5400b404b8f2a1ebc5f78788803300640c3404989220352023c43b199d00c601580311145010e5d58880806300c40058833000a082c0a8804d044100de26a8445008d00c6005815f028e069a015c8a50ec62384212849d0b3e16a429c855f0056236c018880f02ae2924665884f0f82084c0d08a951106269413f84d6806300ac46d876311c210941e7402b8ec62384212849d0b3e14e40f0800511c2054437d802b11be120c0708b3e8057203c1e4876311c2109424e859f0a7200140a88a49170a213a00cc063017a262200bc6df005602ac01b801917b61bc437c84a1002e30243f584431876064c4f286ab087a12ac29680310e0e06dc34d403195c2277c05a4017805602ac00c86f1006e177c0098031087210f438386ab079602dc1078017013a01640b786be806300ac055803700321bc437c805114061614018805900fa1c1c01ac417169900c6018870d00321bc4355805902aa009a018c019006e1be401580ab17b6128426981470d7e1aac5d6869a805700dc00c8bdb0de200ac3838439033a16c2015c3cb006e1be407f81710b36052438681931881006600c802b0e1a111401a80ab041600dc37c80ff006207ec2ab8240806b09845e28628806300dc37c80ab01fe177c0c68737032d00ae00c8031015500661d080370df20e5425080190d5600ac5e98706805708641d083cb056e335454b8c17006a017c10040199876105402580130e1a0984380802b1626006201bc0370e1a012404d80430e0e0f2c2ef839d09c608fc1ce813b181501260218707006e1c3402480dd1496013610d853680931c041ce805305520adc01a86f106a201141a7839705c21aac576843d0ae613fa021c39d00861bc421c83d9006e1c34380800b06a20ab41708308808700dc668870c806f00c4055849f00fe1bc43808397006e1aac21e84ab0abe295434d4037806202ac03f81bf006202ac03f8037000e1aaa01bc707006202ac03f86f1093e056421c8105073a2f0a018c69b04d2082c14786ab04d208f425a8011013e04c44be402f8272) (ReplayFast.packedGroup 6 0x5a024c0010279011e000899a808b00040a6403d80022e3a01dc00107f900de00082e2806b0004086402f80022e32016c00116d900ae000882c804f00043db4023800221e200fc0011189007600087c4803700043e640198002184a00ac0011089004e0008790801b000439c400981c20262001c2af01fa025a000c0030022005400c8165001a004c02d800b07420004004817919561aa200cc01502ca004c02d800102aa267200ac001002a05541e5800302c201642cf4015802a000c00284e7008d0056009800100e200340a8801300be01a42cf85390442081c1e58aeb0005004e0a281610b3e14e40848013042e08543f58023040e088c06e8c668027042410381610b3e14e400681510441000600083cb002a2e140014001801202443b78481002600643ad8397002a1d14013872500021a1460f80930eb10066004801901221dba00cca8b0b4e160c00a801300fe19d40144015802a002439a80270e4a05842cf85391496038434b40158026000c0b0859f0a72006400a873b006e1caa00ac00302c2167c29c800502a2089c06e822108ea004c00c85a70b06002c00a8beb0e5d00561d082b703b2014c0ca802880270054009800302c2167c29c80c5003305c45244015802600b400140138eca002602780110011003e1c380288013013c0b0859f0a72006c524801309460b0c00c800b002a097c1d0800f0e1e0e6402781610b3e14e452481570b52157c2d38583001233141488a290c2a0a54025826704ca0ca41a980508037005402781610b52157c004878705220984119804f02c216a42af8013001200543c38291052a076c1cc85ff0b4e160c000879304e2002c1d580ab003a00ac0284019809e0004006815102c2167c29c8589002a0f8c21d8c5080270f6400a804f0026058200ac00900320e64254801480330f6402780090032006c014807f001a12544ec401b82c216a42af85a70b06142c0008229047a024433a87a100361ab200cc0190872013c0b085a90abe169c285859f0a721444004879b0d4e0a4414a81db01c2159c0c5802e80370f0c57a82950cea02cc0ed808501f2048c1d280548033013c0b0859f00020aac2b8844f055205442508029001a14d412d8a3900a5001e445803b0f8e007c0038029006a006c04380188077007c00388f106f202a40088816806b216c01a801f802e038444588e302621ac447f801f008a1f1a00fc01f174a2e6a003c03b11e2127c471800704da205c00887c700fe23244ba80198ab20062003c49f11c6323403f8007021900ee42d803591e22ddc5e0401b91c61f1c00d8706803f12a40d981190a26145c501855d044e02e414a401b911612a407081b30232063c28c88170b0e134c33a88f0803329543b640138b3e14e403a4003828a00f4009800500be0f2c532835702c6296401d8be500062f6400d8062802700f41e5805f000a051401a8357176e05440be809f025a000c21f8a1b037a007c0098018807b013c01e80270fd100f6048803c80872d9c2df403d804e00f440c8783093e2044545859f0b4e160c4ba8a29100619d41d18a91005100f6013881904fa009c40c84810c4a068400383a1010605dc0eb8b67102200a42a780788063028c08f4013800a0544005805f0026106420e87490eea305439c4013800a05440058013000210945928726803f05ac0f289d506e5006e018804316f22f9400184ad00920e240218a35188a007c00d803d0796058c63f812903f215a41464049808600145bc8be5006227a400d803d095e12b41c289f500dd010e00d84af095a0f2c0b18a650aa605d40398a1b071a16b4557825106d210aa01ec4ad0796058c01e831b02e900f60028a3513d21304622401b879629942568163003600f4036871d00620f2c256803d070e29941c48163003601b40808003077604b201ec0050aaa1354018803d095a01941e5800305162adc04f403d895a0f2c1c680d906d211f2018c4ad0796058c0028c7f046e0bcc1428ca303e604fc0108c551522040c083822d03be1932017c0b1023100ae070815715422e2a014c029110200ac43f805d001200ba015c05f079600ac002815115722c944128b850fc900be0088798805300a4048802a805300a446a800b0cd600bc1e5800502a200c40b0849710121064509835711a610fc02440318052235401783cb000a05442cf8cc70a7203145ad8b85101100be00588d100ba002420f81610f76167c2d48cc70b12157c06281a1042600bc12e8c3b04f2135c4698151078e04944de40298062017c01583cb007a00a44268067008627045c2880c8087037402182910ab214e403e8a9d117d010e1e5805f0085019e35e8c8d00872e145c84031807a2364014884d00621efc02184cf0055010e008880d1726005a018c03d171a00a4426843b00622ff4021403182b210ec24f846f0d7a00c4110814b0a7a004c2c6856c807b00a401e8067012200ac02e8481093e05842d4855f0b4e160c285859f0a7200041cc8291039a25c4130826f04e2084400583ab07860d4c03586090d4a01440708b8a80d700240d78ba70ded019e02e884b001200443c6403d8052017c1e5802b007a00140a88a8b164a167c3ea80598a72033201ec05f005612041e5800502a22a2c5928b3f0b3e037429c807d153a2e1401e403789aa019a014c20b0052)) (q (ReplayFast.packedGroup 4 0xd402284a1071e000407e85b90a2e005c07081148003004402480030742004401a8001008a12841c784b1000e009c01180ca800f00d42508009001a084c12a825904c2064c5aa8006801b128400a800d02f600aa004c0350b61000e0018009012200dc016801100022f4c01680dd0026308453580350062003c0148205009a148a004c00301ba00441098b85078a00241b0813b003212540218001026200f44b540198022007400b8091003600b424a8043042600040118027026200641ef81090ace305c283857f12da03ec02880248033127c0c4808d00ee0d241914009800210ec564810900b5000e1b28001002e0aa4001843b00122e141e2815907ce163c2a080e116b100260168091006e00ba001c0110122006c00e8019005a000c00f802702d2319c00b80db055e03f40048097001e14641d18587077d000e00880910036127c016801d0032005c0468025006a15fc63381690a22000c06d400f8052003a025c13106c2012a005c2d10015014616a800a809f015c005402985e600a2026c3b3005101161ce802880770e84606402f97a60002016c03b005e00b415b85ba807700b4017807f000200b401784a900760114005842302ae1c0c1f44023855a002a00fc34f0015001e0118c8d003d000600080068097000402640178002) (q (ReplayFast.packedGroup 2 0x304c04a800306e203b42c0802107de050423e4003811e17cc02540018002000c00b8007006600fc01c813100120d2401d8047009e2432004c131057a2b844bf8985121a04dc00589808007005c07080030225001e0988343002d000e000801101ca0d8400183c90aaa0fc2001c0ef01c9000600183a10022) (ReplayFast.packedGroup 1 0x4001815d0081000e5328003057a01840254003800600041b880f301ae10040024003857a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17507 : (runProg 6 (evenMask 217) (s17507,get4 s17507 0) p17507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h78 h84 h90 h96 h106 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u108 (R u107 (R u106 Z2269 106) 107) 108)
  have u100 := (R u108 (R u107 (R u106 Z2270 106) 107) 108)
  have u124 := (R u108 (R u107 (R u106 Z2271 106) 107) 108)
  have u76 := (R u108 (R u107 (R u106 Z2272 106) 107) 108)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u92 := (R (R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96) u124 124)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s17507 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5457 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u120 Z1212 120),Z2655,Z4199⟩,⟨⟨Z289,(R (R Z5630 u96 96) u124 124),Z289,Z289⟩,Z1597,(R u57 Z3019 57),(R Z4703 u124 124)⟩,⟨⟨Z625,(R (R Z6455 u28 28) u92 92),Z625,Z625⟩,Z1931,Z3424,(R (R (R Z4887 u76 76) u112 112) u124 124)⟩,⟨⟨Z971,(R (R (R Z7446 u16 16) u28 28) u92 92),Z971,Z971⟩,Z2323,Z3760,(R Z5215 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5509 u96 96) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2681,Z4327⟩,⟨⟨(R u71 Z331 71),(R Z5681 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u65 Z1698 65),(R u62 (R u57 Z3130 57) 62),(R (R Z4772 u76 76) u100 100)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z6846 u28 28) u92 92) u116 116),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1975 u118 118),Z3517,(R (R Z5090 u84 84) u100 100)⟩,⟨⟨(R u117 Z1058 117),(R (R Z7578 u28 28) u92 92),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u126 (R u106 Z2391 106) 126),Z3860,(R Z5246 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5536,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1470 u30 30),(R (R Z2849 u53 53) u56 56),(R (R Z4443 u96 96) u112 112)⟩,⟨⟨(R u71 Z367 71),Z5731,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1765,Z3242,(R Z4812 u76 76)⟩,⟨⟨(R u65 Z845 65),(R (R Z6994 u28 28) u92 92),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2019 71),Z3570,(R (R Z5119 u84 84) u96 96)⟩,⟨⟨Z1105,(R (R (R Z7746 u28 28) u92 92) u116 116),Z1105,Z1105⟩,(R (R Z2478 u16 16) u64 64),Z3882,Z5291⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z5580,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,Z1553,(R u120 (R Z2928 u118 118) 120),(R Z4512 u100 100)⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R Z5837 u124 124),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,Z1871,Z3333,(R (R Z4837 u76 76) u96 96)⟩,⟨⟨Z909,(R (R (R Z7297 u16 16) u28 28) u92 92),Z909,Z909⟩,(R u108 (R u106 Z2177 106) 108),Z3620,(R (R Z5170 u84 84) u124 124)⟩,⟨(R u7 Z1143 7),(R Z2581 u58 58),(R Z4131 u84 84),(R (R Z5431 u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5481 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u57 (R u26 Z1239 26) 57),(R Z2660 u116 116),Z4221⟩,⟨⟨(R Z298 u78 78),(R (R Z5637 u96 96) u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,(R Z1602 u96 96),(R u57 Z3031 57),(R (R Z4751 u76 76) u84 84)⟩,⟨⟨(R Z646 u78 78),(R (R Z6754 u28 28) u92 92),(R Z646 u78 78),(R Z646 u78 78)⟩,Z1945,Z3434,(R Z4893 u76 76)⟩,⟨⟨Z980,(R (R (R (R Z7451 u16 16) u28 28) u92 92) u116 116),Z980,Z980⟩,(R (R Z2344 u105 105) u125 125),Z3776,(R Z5223 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5515 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1341,(R u117 Z2757 117),Z4377⟩,⟨⟨(R u7 Z335 7),(R (R Z5688 u100 100) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1712,(R u62 Z3191 62),(R Z4778 u76 76)⟩,⟨⟨(R u71 Z745 71),Z6920,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1986 7),Z3530,(R Z5101 u84 84)⟩,⟨⟨Z1076,(R (R Z7645 u28 28) u92 92),Z1076,Z1076⟩,Z2405,Z3864,(R Z5252 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5559 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1481,(R u120 (R u117 Z2855 117) 120),(R Z4484 u100 100)⟩,⟨⟨(R u1 Z389 1),(R Z5741 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u107 Z1805 107),Z3257,(R Z4818 u76 76)⟩,⟨⟨(R u65 Z853 65),Z7002,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2030,Z3589,(R (R (R Z5125 u84 84) u96 96) u124 124)⟩,⟨⟨Z1119,(R Z7780 u116 116),Z1119,Z1119⟩,(R u121 Z2535 121),(R Z3996 u76 76),Z5302⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5591 u96 96) u100 100) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1557,(R u57 Z2940 57),(R Z4547 u124 124)⟩,⟨⟨(R Z515 u43 43),(R Z5846 u112 112),(R Z515 u43 43),(R Z515 u43 43)⟩,(R Z1897 u53 53),Z3351,(R (R Z4844 u76 76) u100 100)⟩,⟨⟨(R Z915 u90 90),(R (R (R Z7401 u16 16) u28 28) u92 92),(R Z915 u90 90),(R Z915 u90 90)⟩,(R u108 (R u107 Z2221 107) 108),Z3645,(R (R (R Z5176 u84 84) u112 112) u124 124)⟩,⟨(R u71 Z1161 71),(R Z2586 u58 58),(R (R Z4141 u84 84) u100 100),(R Z5437 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5488 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u57 Z1248 57),Z2665,(R Z4247 u124 124)⟩,⟨⟨(R u71 Z321 71),(R Z5646 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R u121 (R u107 Z3058 107) 121),(R (R (R Z4756 u76 76) u84 84) u100 100)⟩,⟨⟨(R u14 Z657 14),(R (R Z6808 u28 28) u92 92),(R u14 Z657 14),(R u14 Z657 14)⟩,Z1951,Z3452,(R (R Z5061 u84 84) u100 100)⟩,⟨⟨Z989,(R (R Z7466 u16 16) u116 116),Z989,Z989⟩,(R u62 Z2351 62),Z3784,(R Z5233 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5521 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1384,(R (R (R u117 Z2766 117) u118 118) u125 125),Z4399⟩,⟨⟨(R u7 Z341 7),(R (R Z5696 u100 100) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u106 Z1743 106),(R u126 Z3209 126),(R (R Z4800 u76 76) u96 96)⟩,⟨⟨(R (R (R (R Z807 u76 76) u78 78) u96 96) u112 112),Z6947,(R (R (R (R Z807 u76 76) u78 78) u96 96) u112 112),(R (R (R (R Z807 u76 76) u78 78) u96 96) u112 112)⟩,(R u7 Z1995 7),Z3546,(R Z5107 u84 84)⟩,⟨⟨Z1092,(R (R (R Z7695 u28 28) u92 92) u116 116),Z1092,Z1092⟩,(R u107 Z2439 107),Z3874,Z5260⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5566 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1490,(R u117 Z2865 117),(R Z4491 u100 100)⟩,⟨⟨(R u65 Z418 65),(R Z5817 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1822,(R Z3261 u125 125),(R (R Z4824 u76 76) u124 124)⟩,⟨⟨Z864,(R Z7075 u16 16),Z864,Z864⟩,Z2045,Z3611,(R (R Z5132 u84 84) u100 100)⟩,⟨(R Z1127 u118 118),(R u121 (R u117 Z2544 117) 121),(R (R Z4004 u76 76) u100 100),(R Z5419 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5597 u96 96) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1563,(R u57 Z2945 57),(R Z4643 u124 124)⟩,⟨⟨(R u107 Z538 107),(R Z5862 u124 124),(R u107 Z538 107),(R u107 Z538 107)⟩,(R u117 Z1903 117),Z3372,(R (R Z4857 u76 76) u124 124)⟩,⟨⟨Z938,(R Z7416 u16 16),Z938,Z938⟩,(R u108 (R u107 Z2225 107) 108),Z3672,(R (R Z5185 u84 84) u124 124)⟩,⟨(R u71 Z1169 71),(R (R Z2611 u118 118) u122 122),(R Z4159 u84 84),(R Z5443 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5498,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 Z1279 121),Z2674,(R Z4319 u96 96)⟩,⟨⟨(R u71 Z327 71),(R Z5657 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u1 Z1672 1),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z4763 u76 76) u84 84)⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R (R Z6841 u28 28) u92 92),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,Z1963,Z3458,(R Z5068 u84 84)⟩,⟨⟨(R Z1049 u53 53),Z7506,(R Z1049 u53 53),(R Z1049 u53 53)⟩,(R u62 (R u14 Z2364 14) 62),Z3830,(R Z5239 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5530 u100 100) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1391 u92 92),(R u62 Z2789 62),(R (R Z4422 u96 96) u100 100)⟩,⟨⟨(R u71 Z363 71),(R (R Z5707 u100 100) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u106 Z1756 106),(R Z3232 u64 64),(R (R Z4806 u76 76) u112 112)⟩,⟨⟨(R u1 Z814 1),(R (R Z6961 u28 28) u92 92),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2012 71),Z3564,(R (R Z5113 u84 84) u124 124)⟩,⟨⟨(R Z1101 u30 30),(R (R Z7738 u28 28) u92 92),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u107 Z2446 107),Z3878,Z5267⟩⟩,⟨⟨⟨Z162,Z5572,Z162,Z162⟩,(R Z1498 u125 125),(R u120 Z2924 120),(R (R Z4508 u100 100) u124 124)⟩,⟨⟨(R u65 Z430 65),(R Z5826 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1830,Z3319,(R (R Z4830 u76 76) u96 96)⟩,⟨⟨(R u26 Z882 26),(R (R (R Z7135 u28 28) u92 92) u116 116),(R u26 Z882 26),(R u26 Z882 26)⟩,(R u120 Z2072 120),Z3615,(R (R Z5141 u84 84) u112 112)⟩,⟨(R u7 Z1135 7),Z2560,(R (R Z4024 u76 76) u112 112),Z5425⟩⟩,⟨⟨⟨(R u14 Z267 14),(R (R Z5606 u96 96) u124 124),(R u14 Z267 14),(R u14 Z267 14)⟩,Z1591,(R u121 Z2957 121),Z4676⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z6067,(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,Z1919,Z3384,(R (R Z4881 u76 76) u124 124)⟩,⟨⟨(R Z964 u84 84),(R (R (R Z7434 u16 16) u28 28) u92 92),(R Z964 u84 84),(R Z964 u84 84)⟩,Z2318,Z3735,(R Z5209 u96 96)⟩,⟨(R u71 Z1175 71),Z2632,(R Z4172 u84 84),(R Z5449 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5458,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u120 Z1224 120),Z2657,(R Z4203 u96 96)⟩,⟨⟨Z292,(R Z5631 u96 96),Z292,Z292⟩,Z1598,(R u57 Z3020 57),(R Z4704 u124 124)⟩,⟨⟨Z638,(R (R Z6535 u28 28) u92 92),Z638,Z638⟩,Z1934,Z3425,(R (R Z4888 u76 76) u112 112)⟩,⟨⟨Z973,(R (R (R Z7447 u16 16) u28 28) u92 92),Z973,Z973⟩,Z2330,Z3762,Z5216⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5510 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2682,Z4347⟩,⟨⟨(R u71 Z332 71),(R (R Z5685 u100 100) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u65 Z1701 65),(R u62 (R u57 Z3131 57) 62),(R Z4773 u76 76)⟩,⟨⟨(R u7 Z725 7),(R (R Z6847 u28 28) u92 92),(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1976 u118 118),Z3519,(R Z5091 u84 84)⟩,⟨⟨(R u117 Z1064 117),(R (R Z7588 u28 28) u92 92),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2401,Z3861,(R Z5247 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5537,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1472 u30 30),(R u120 (R u117 Z2852 117) 120),(R Z4447 u96 96)⟩,⟨⟨(R u71 Z368 71),(R Z5732 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1787 u43 43),Z3245,(R (R Z4813 u76 76) u96 96)⟩,⟨⟨(R u65 Z847 65),(R (R Z6995 u28 28) u92 92),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2021 71),Z3572,(R (R (R Z5120 u84 84) u96 96) u112 112)⟩,⟨⟨Z1107,(R (R Z7749 u28 28) u92 92),Z1107,Z1107⟩,(R (R (R Z2480 u16 16) u44 44) u64 64),Z3886,(R Z5292 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z5586 u124 124),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,Z1554,(R u120 (R (R Z2930 u116 116) u118 118) 120),Z4523⟩,⟨⟨(R u26 (R u14 Z457 14) 26),(R (R Z5841 u112 112) u124 124),(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,Z1873,Z3337,(R (R Z4838 u76 76) u100 100)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7300 u16 16),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u106 Z2180 106),Z3632,(R Z5171 u84 84)⟩,⟨(R u7 Z1146 7),(R Z2582 u58 58),(R Z4135 u84 84),(R Z5432 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5482,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u57 (R u26 Z1242 26) 57),(R Z2661 u116 116),Z4223⟩,⟨⟨(R u7 Z317 7),(R (R Z5641 u96 96) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,(R Z1603 u96 96),(R u121 Z3055 121),(R (R Z4753 u76 76) u84 84)⟩,⟨⟨(R Z647 u78 78),(R (R Z6769 u28 28) u92 92),(R Z647 u78 78),(R Z647 u78 78)⟩,Z1948,Z3437,(R (R Z4896 u76 76) u124 124)⟩,⟨⟨Z982,(R (R (R Z7452 u16 16) u28 28) u92 92),Z982,Z982⟩,(R Z2345 u125 125),Z3778,Z5224⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5516 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1358,(R u117 Z2758 117),Z4379⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1718,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z4782 u76 76) u124 124)⟩,⟨⟨(R u71 Z746 71),(R (R Z6922 u28 28) u92 92),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1987 7),Z3531,(R (R Z5102 u84 84) u96 96)⟩,⟨⟨Z1079,(R Z7658 u116 116),Z1079,Z1079⟩,Z2409,Z3866,(R Z5253 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5560,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1484,(R u120 Z2856 120),(R (R Z4486 u100 100) u112 112)⟩,⟨⟨(R u1 Z392 1),Z5742,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1814 u100 100),(R Z3258 u125 125),(R (R Z4819 u76 76) u112 112)⟩,⟨⟨(R u65 Z854 65),Z7004,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2032,Z3591,(R (R Z5126 u84 84) u96 96)⟩,⟨⟨(R Z1124 u118 118),(R Z7789 u116 116),(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u121 (R u117 Z2538 117) 121),(R (R Z3998 u76 76) u96 96),(R Z5305 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5592 u96 96) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1558,(R u57 Z2941 57),(R Z4624 u112 112)⟩,⟨⟨(R Z519 u43 43),(R (R Z5852 u112 112) u124 124),(R Z519 u43 43),(R Z519 u43 43)⟩,Z1899,Z3353,(R (R (R Z4847 u76 76) u100 100) u124 124)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7403 u16 16),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u108 (R u107 Z2222 107) 108),Z3649,(R Z5178 u84 84)⟩,⟨(R u71 Z1163 71),Z2596,(R (R Z4142 u84 84) u100 100),(R Z5438 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5492 u112 112) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u121 Z1274 121),Z2668,(R Z4248 u124 124)⟩,⟨⟨(R u71 Z322 71),(R (R Z5652 u96 96) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R Z1630 u16 16) u30 30) u64 64),(R u121 Z3059 121),(R (R Z4757 u76 76) u84 84)⟩,⟨⟨(R u14 Z659 14),(R (R Z6829 u28 28) u92 92),(R u14 Z659 14),(R u14 Z659 14)⟩,Z1952,Z3454,(R Z5062 u84 84)⟩,⟨⟨Z1023,(R Z7469 u16 16),Z1023,Z1023⟩,(R u62 Z2356 62),Z3789,Z5234⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5524 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1388 u92 92),(R (R (R u117 Z2767 117) u118 118) u125 125),Z4403⟩,⟨⟨(R u7 Z344 7),(R Z5697 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1744,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R (R Z4801 u76 76) u100 100)⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z6950,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,(R u7 Z1997 7),Z3547,(R (R Z5108 u84 84) u112 112)⟩,⟨⟨Z1095,(R Z7703 u116 116),Z1095,Z1095⟩,(R u107 Z2440 107),Z3875,(R Z5261 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5567 u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1495 u125 125),(R u120 Z2912 120),(R Z4494 u100 100)⟩,⟨⟨(R u65 Z421 65),(R Z5818 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1824,(R Z3263 u125 125),(R Z4825 u76 76)⟩,⟨⟨(R u26 Z873 26),(R Z7076 u16 16),(R u26 Z873 26),(R u26 Z873 26)⟩,Z2048,Z3612,(R (R Z5133 u84 84) u100 100)⟩,⟨(R Z1128 u118 118),(R u121 Z2548 121),(R Z4017 u76 76),Z5420⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5600 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1566,(R u57 Z2946 57),(R Z4651 u112 112)⟩,⟨⟨(R Z540 u76 76),(R Z5868 u124 124),(R Z540 u76 76),(R Z540 u76 76)⟩,(R u117 Z1905 117),Z3373,(R Z4858 u76 76)⟩,⟨⟨Z940,(R (R (R Z7424 u16 16) u28 28) u92 92),Z940,Z940⟩,(R u107 (R Z2241 u105 105) 107),Z3675,(R Z5186 u84 84)⟩,⟨(R u71 Z1171 71),(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z4168 u84 84),(R Z5446 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5501 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1280 121),Z2675,(R Z4321 u100 100)⟩,⟨⟨(R u71 Z328 71),(R (R Z5661 u100 100) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u65 Z1689 65),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R Z4766 u76 76) u84 84) u124 124)⟩,⟨⟨(R u7 Z716 7),(R (R Z6842 u28 28) u92 92),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1965,Z3491,(R (R Z5071 u84 84) u124 124)⟩,⟨⟨(R u117 Z1053 117),(R (R Z7512 u28 28) u92 92),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u62 (R u14 Z2368 14) 62),Z3854,(R (R Z5240 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5531 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1392 u92 92),(R u62 Z2790 62),(R (R Z4424 u96 96) u100 100)⟩,⟨⟨(R u71 Z364 71),(R Z5725 u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1757,(R Z3233 u64 64),(R Z4807 u76 76)⟩,⟨⟨(R u1 Z823 1),Z6962,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2013 71),Z3566,(R Z5114 u84 84)⟩,⟨⟨(R Z1102 u30 30),(R (R (R Z7739 u28 28) u92 92) u116 116),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R Z2451 u112 112),Z3879,(R Z5285 u112 112)⟩⟩,⟨⟨⟨Z164,(R Z5575 u124 124),Z164,Z164⟩,(R Z1499 u125 125),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R Z4509 u100 100)⟩,⟨⟨(R Z436 u105 105),Z5827,(R Z436 u105 105),(R Z436 u105 105)⟩,Z1831,Z3322,(R (R (R Z4831 u76 76) u96 96) u112 112)⟩,⟨⟨(R u26 Z884 26),(R (R (R Z7192 u16 16) u28 28) u92 92),(R u26 Z884 26),(R u26 Z884 26)⟩,(R (R Z2078 u100 100) u112 112),Z3616,(R Z5142 u84 84)⟩,⟨(R u7 Z1137 7),Z2573,(R Z4028 u76 76),Z5426⟩⟩,⟨⟨⟨Z270,(R Z5607 u96 96),Z270,Z270⟩,Z1592,(R u121 Z2962 121),(R Z4687 u124 124)⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z6075,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,Z1924,Z3385,(R Z4882 u76 76)⟩,⟨⟨(R Z966 u84 84),(R Z7437 u16 16),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2319,Z3739,(R Z5210 u100 100)⟩,⟨Z1182,Z2635,(R (R Z4184 u84 84) u124 124),(R (R Z5452 u100 100) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5459,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1229 u84 84) u96 96),Z2658,(R Z4205 u100 100)⟩,⟨⟨(R Z294 u78 78),(R (R Z5632 u96 96) u112 112),(R Z294 u78 78),(R Z294 u78 78)⟩,(R Z1600 u96 96),(R u57 Z3022 57),Z4707⟩,⟨⟨Z641,(R (R Z6721 u28 28) u92 92),Z641,Z641⟩,Z1937,Z3428,(R Z4889 u76 76)⟩,⟨⟨Z976,(R (R (R Z7448 u16 16) u28 28) u92 92),Z976,Z976⟩,Z2336,Z3763,Z5221⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5513 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2686,Z4348⟩,⟨⟨(R u71 Z333 71),(R Z5686 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u65 Z1704 65),(R u62 Z3181 62),(R Z4776 u76 76)⟩,⟨⟨(R u71 Z733 71),(R (R Z6891 u28 28) u92 92),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u7 Z1981 7),Z3521,(R Z5096 u84 84)⟩,⟨⟨(R u117 Z1067 117),(R (R (R Z7595 u28 28) u92 92) u116 116),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2403,Z3862,(R Z5250 u100 100)⟩⟩,⟨⟨⟨Z87,(R Z5540 u124 124),Z87,Z87⟩,Z1476,(R u120 (R u117 Z2853 117) 120),(R Z4451 u96 96)⟩,⟨⟨(R u71 Z369 71),(R (R Z5736 u112 112) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1788,Z3246,(R (R Z4814 u76 76) u100 100)⟩,⟨⟨(R u65 Z849 65),(R (R Z6998 u28 28) u92 92),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2022 71),Z3575,(R (R Z5121 u84 84) u96 96)⟩,⟨⟨Z1108,(R (R (R Z7752 u28 28) u92 92) u116 116),Z1108,Z1108⟩,Z2507,(R (R Z3979 u76 76) u84 84),(R (R Z5296 u112 112) u124 124)⟩⟩,⟨⟨⟨Z194,(R (R Z5587 u96 96) u100 100),Z194,Z194⟩,Z1555,(R u57 Z2938 57),Z4532⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z5842 u112 112),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,Z1893,Z3339,(R (R (R Z4842 u76 76) u100 100) u112 112)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7301 u16 16),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R (R u106 (R Z2187 u105 105) 106) u122 122),Z3642,(R (R Z5172 u84 84) u112 112)⟩,⟨(R u7 Z1149 7),(R Z2584 u58 58),(R (R Z4138 u84 84) u96 96),(R Z5435 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5486 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u57 (R u26 Z1244 26) 57),(R Z2663 u116 116),(R Z4227 u112 112)⟩,⟨⟨(R u71 Z319 71),(R Z5642 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1604 u96 96),(R u121 (R u107 Z3056 107) 121),(R (R Z4754 u76 76) u84 84)⟩,⟨⟨(R Z649 u78 78),(R (R (R Z6783 u16 16) u28 28) u92 92),(R Z649 u78 78),(R Z649 u78 78)⟩,Z1949,Z3443,(R (R Z4903 u76 76) u124 124)⟩,⟨⟨Z983,(R Z7454 u16 16),Z983,Z983⟩,(R (R Z2346 u105 105) u125 125),Z3780,Z5227⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5519 u96 96) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1363 u28 28),(R u117 Z2761 117),Z4391⟩,⟨⟨(R u7 Z338 7),(R (R Z5692 u100 100) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1724,(R u126 Z3202 126),(R Z4783 u76 76)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z6936 u16 16) u28 28) u92 92),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1990 7),Z3534,(R (R Z5103 u84 84) u100 100)⟩,⟨⟨Z1088,(R (R Z7688 u28 28) u92 92),Z1088,Z1088⟩,Z2415,Z3868,(R (R Z5256 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5564 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1485,(R u120 Z2860 120),(R (R Z4488 u100 100) u112 112)⟩,⟨⟨(R u1 Z398 1),(R Z5745 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1819,(R Z3259 u125 125),(R Z4820 u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z7007 u116 116),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2035,Z3593,(R (R Z5127 u84 84) u100 100)⟩,⟨(R Z1125 u118 118),(R u121 Z2541 121),(R (R Z4000 u76 76) u96 96),(R Z5312 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5593 u96 96) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1560,(R u57 Z2942 57),Z4627⟩,⟨⟨(R u107 Z532 107),(R Z5855 u124 124),(R u107 Z532 107),(R u107 Z532 107)⟩,(R u117 Z1900 117),Z3357,(R (R Z4848 u76 76) u100 100)⟩,⟨⟨Z917,(R Z7404 u16 16),Z917,Z917⟩,(R u108 (R u107 Z2223 107) 108),Z3661,(R (R Z5181 u84 84) u124 124)⟩,⟨(R u71 Z1165 71),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z4143 u84 84) u100 100),(R (R Z5441 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5493 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u121 Z1276 121),Z2669,Z4249⟩,⟨⟨(R u71 Z324 71),(R Z5655 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R u121 (R u107 Z3060 107) 121),(R (R (R Z4761 u76 76) u84 84) u112 112)⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R (R Z6839 u28 28) u92 92),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,Z1957,Z3455,(R (R Z5066 u84 84) u112 112)⟩,⟨⟨Z1044,(R (R Z7472 u16 16) u116 116),Z1044,Z1044⟩,(R u62 (R u14 Z2358 14) 62),Z3800,(R (R Z5235 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5525 u100 100) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1389 u92 92),(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z4415 u124 124)⟩,⟨⟨(R u71 Z361 71),(R (R Z5700 u100 100) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u106 Z1746 106),Z3211,(R Z4802 u76 76)⟩,⟨⟨(R (R (R (R Z810 u76 76) u78 78) u96 96) u112 112),Z6953,(R (R (R (R Z810 u76 76) u78 78) u96 96) u112 112),(R (R (R (R Z810 u76 76) u78 78) u96 96) u112 112)⟩,(R u71 Z2007 71),Z3550,(R Z5109 u84 84)⟩,⟨⟨(R Z1097 u30 30),(R (R Z7734 u28 28) u92 92),(R Z1097 u30 30),(R Z1097 u30 30)⟩,Z2443,Z3876,Z5262⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5570 u112 112) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1496 u125 125),(R u120 Z2913 120),(R (R Z4505 u100 100) u124 124)⟩,⟨⟨(R u65 Z424 65),(R (R Z5821 u112 112) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1825,(R u126 (R u120 Z3292 120) 126),(R (R (R Z4826 u76 76) u96 96) u100 100)⟩,⟨⟨(R u26 Z875 26),Z7112,(R u26 Z875 26),(R u26 Z875 26)⟩,(R Z2053 u56 56),Z3613,(R (R (R Z5136 u84 84) u100 100) u124 124)⟩,⟨Z1129,(R u121 (R u117 Z2550 117) 121),(R (R Z4021 u76 76) u112 112),Z5423⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5602 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1571,(R u57 Z2947 57),(R Z4655 u112 112)⟩,⟨⟨Z548,Z6055,Z548,Z548⟩,(R u117 Z1911 117),Z3375,(R (R Z4876 u76 76) u112 112)⟩,⟨⟨Z958,(R Z7427 u16 16),Z958,Z958⟩,Z2295,Z3689,(R (R Z5192 u84 84) u124 124)⟩,⟨(R u71 Z1172 71),Z2613,(R Z4170 u84 84),(R (R Z5447 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5502,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1282 u90 90),Z2676,(R Z4322 u100 100)⟩,⟨⟨(R u71 Z329 71),(R Z5662 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u65 Z1692 65),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z4767 u76 76) u84 84)⟩,⟨⟨(R u7 Z719 7),(R (R Z6843 u28 28) u92 92),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1971 u118 118),Z3498,(R Z5088 u84 84)⟩,⟨⟨Z1054,(R (R (R Z7529 u28 28) u92 92) u116 116),Z1054,Z1054⟩,(R u126 (R u106 Z2380 106) 126),Z3858,(R Z5241 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5534,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1447,(R u62 Z2792 62),(R Z4427 u96 96)⟩,⟨⟨(R u71 Z365 71),Z5726,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u106 Z1758 106),(R Z3234 u64 64),(R Z4808 u76 76)⟩,⟨⟨(R u65 Z840 65),(R (R Z6972 u28 28) u92 92),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2016 71),Z3568,(R (R (R Z5115 u84 84) u96 96) u100 100)⟩,⟨⟨Z1103,(R (R Z7741 u28 28) u92 92),Z1103,Z1103⟩,(R (R Z2475 u44 44) u64 64),Z3880,Z5286⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5576,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u126 Z1535 126),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z4510 u100 100)⟩,⟨⟨Z440,(R Z5830 u124 124),Z440,Z440⟩,Z1834,Z3325,(R (R Z4832 u76 76) u96 96)⟩,⟨⟨Z887,(R Z7195 u16 16),Z887,Z887⟩,(R u57 Z2100 57),Z3618,(R (R Z5146 u84 84) u124 124)⟩,⟨(R u7 Z1139 7),Z2576,(R Z4032 u76 76),(R Z5429 u124 124)⟩⟩,⟨⟨⟨Z285,(R (R Z5625 u96 96) u112 112),Z285,Z285⟩,Z1594,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z4688 u124 124)⟩,⟨⟨Z599,Z6091,Z599,Z599⟩,Z1927,Z3388,(R (R Z4883 u76 76) u112 112)⟩,⟨⟨(R Z967 u84 84),(R (R (R Z7444 u16 16) u28 28) u92 92),(R Z967 u84 84),(R Z967 u84 84)⟩,Z2320,Z3756,Z5211⟩,⟨Z1193,Z2651,Z4195,(R Z5453 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5463,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1235,Z2659,Z4211⟩,⟨⟨(R Z295 u78 78),(R (R (R Z5636 u96 96) u112 112) u124 124),(R Z295 u78 78),(R Z295 u78 78)⟩,(R Z1601 u96 96),(R u57 Z3029 57),(R Z4731 u124 124)⟩,⟨⟨Z644,(R (R Z6738 u28 28) u92 92),Z644,Z644⟩,Z1940,Z3433,(R (R Z4892 u76 76) u124 124)⟩,⟨⟨Z977,(R (R (R Z7450 u16 16) u28 28) u92 92),Z977,Z977⟩,(R (R Z2342 u105 105) u125 125),Z3764,(R Z5222 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5514 u96 96) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z2692 u56 56),(R Z4371 u96 96)⟩,⟨⟨Z334,(R (R Z5687 u100 100) u112 112),Z334,Z334⟩,(R Z1706 u105 105),(R u62 Z3182 62),(R (R Z4777 u76 76) u112 112)⟩,⟨⟨(R u71 Z742 71),Z6918,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u7 Z1984 7),Z3528,(R Z5097 u84 84)⟩,⟨⟨Z1070,(R Z7603 u116 116),Z1070,Z1070⟩,Z2404,Z3863,(R (R Z5251 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5541,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1479,(R u120 (R u117 Z2854 117) 120),(R Z4467 u96 96)⟩,⟨⟨(R u71 Z370 71),(R Z5737 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1791 u43 43),Z3255,(R Z4815 u76 76)⟩,⟨⟨(R u65 Z851 65),(R (R Z7000 u28 28) u92 92),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2023 71),Z3579,(R (R Z5122 u84 84) u96 96)⟩,⟨⟨Z1113,(R (R (R Z7761 u28 28) u92 92) u116 116),Z1113,Z1113⟩,(R u57 Z2509 57),(R (R Z3980 u76 76) u84 84),(R Z5301 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5590 u96 96) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1556,(R u57 Z2939 57),Z4535⟩,⟨⟨Z514,(R (R Z5845 u112 112) u124 124),Z514,Z514⟩,(R Z1894 u53 53),Z3341,(R (R Z4843 u76 76) u100 100)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z7337,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u108 (R u107 Z2220 107) 108),Z3644,(R (R Z5173 u84 84) u112 112)⟩,⟨(R u71 Z1158 71),(R Z2585 u58 58),(R (R Z4139 u84 84) u96 96),(R (R Z5436 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5487,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u57 (R u26 Z1245 26) 57),(R Z2664 u116 116),Z4235⟩,⟨⟨(R u71 Z320 71),(R (R Z5645 u96 96) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z3057 121),(R (R (R Z4755 u76 76) u84 84) u96 96)⟩,⟨⟨(R Z650 u78 78),(R (R Z6796 u28 28) u92 92),(R Z650 u78 78),(R Z650 u78 78)⟩,Z1950,Z3451,(R (R Z5060 u84 84) u96 96)⟩,⟨⟨Z986,(R Z7461 u16 16),Z986,Z986⟩,Z2348,Z3783,Z5229⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5520 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1381,(R u117 Z2764 117),(R Z4395 u112 112)⟩,⟨⟨(R u7 Z340 7),(R Z5693 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1734 u42 42),(R u126 Z3203 126),(R Z4799 u76 76)⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),(R Z6939 u16 16),(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,(R u7 Z1992 7),Z3545,(R Z5104 u84 84)⟩,⟨⟨Z1089,(R (R Z7690 u28 28) u92 92),Z1089,Z1089⟩,(R u107 Z2438 107),Z3873,(R Z5257 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5565,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1487,(R u117 Z2862 117),(R Z4489 u100 100)⟩,⟨⟨(R u65 Z415 65),(R Z5752 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1821,(R Z3260 u125 125),(R Z4821 u76 76)⟩,⟨⟨Z859,(R (R (R Z7072 u16 16) u28 28) u92 92),Z859,Z859⟩,Z2041,Z3595,(R (R (R Z5131 u84 84) u100 100) u112 112)⟩,⟨(R Z1126 u118 118),(R u121 Z2542 121),(R (R Z4002 u76 76) u100 100),(R Z5418 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5596 u96 96) u100 100) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1562,(R u57 Z2944 57),Z4631⟩,⟨⟨(R u107 Z535 107),Z5856,(R u107 Z535 107),(R u107 Z535 107)⟩,Z1902,Z3359,(R Z4853 u76 76)⟩,⟨⟨Z926,(R (R (R Z7413 u16 16) u28 28) u92 92),Z926,Z926⟩,(R u108 (R u107 Z2224 107) 108),Z3663,(R Z5182 u84 84)⟩,⟨(R u71 Z1167 71),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z4144 u84 84) u100 100),(R Z5442 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5497 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 Z1277 121),Z2670,Z4315⟩,⟨⟨(R u71 Z326 71),(R (R Z5656 u100 100) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u1 Z1663 1),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z4762 u76 76) u84 84)⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R (R Z6840 u28 28) u92 92),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,Z1961,Z3456,(R Z5067 u84 84)⟩,⟨⟨(R Z1046 u53 53),(R (R Z7491 u28 28) u92 92),(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R u62 Z2362 62),Z3825,(R Z5236 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5526 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1390 u92 92),(R (R (R u117 Z2770 117) u118 118) u125 125),Z4419⟩,⟨⟨(R u71 Z362 71),(R Z5701 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u106 Z1755 106),Z3231,(R Z4805 u76 76)⟩,⟨⟨Z811,Z6958,Z811,Z811⟩,(R u71 Z2010 71),Z3563,(R Z5110 u84 84)⟩,⟨⟨(R Z1098 u30 30),(R (R Z7736 u28 28) u92 92),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u107 Z2444 107),Z3877,(R Z5266 u124 124)⟩⟩,⟨⟨⟨Z161,(R Z5571 u112 112),Z161,Z161⟩,(R Z1497 u125 125),(R u120 Z2914 120),(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R u65 Z427 65),(R Z5822 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1828,Z3318,(R (R Z4827 u76 76) u96 96)⟩,⟨⟨(R u26 Z879 26),(R (R Z7130 u28 28) u92 92),(R u26 Z879 26),(R u26 Z879 26)⟩,(R u120 Z2059 120),Z3614,(R (R Z5137 u84 84) u100 100)⟩,⟨(R u7 Z1132 7),(R u121 (R u117 Z2551 117) 121),(R (R Z4023 u76 76) u112 112),(R Z5424 u112 112)⟩⟩,⟨⟨⟨Z247,(R Z5603 u96 96),Z247,Z247⟩,Z1579,(R u121 Z2955 121),(R (R Z4667 u112 112) u124 124)⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R (R Z6063 u28 28) u92 92),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,(R u117 Z1914 117),Z3382,(R Z4877 u76 76)⟩,⟨⟨Z961,(R Z7428 u16 16),Z961,Z961⟩,Z2316,Z3733,Z5208⟩,⟨(R u71 Z1174 71),Z2623,(R Z4171 u84 84),(R Z5448 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5508 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u26 Z1296 26),Z2680,(R Z4323 u100 100)⟩,⟨⟨(R u71 Z330 71),(R (R Z5680 u100 100) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u65 Z1695 65),(R u62 (R u57 Z3125 57) 62),(R Z4770 u76 76)⟩,⟨⟨(R u7 Z722 7),(R (R Z6845 u28 28) u92 92),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1974 u118 118),Z3505,(R (R Z5089 u84 84) u96 96)⟩,⟨⟨(R u117 Z1056 117),(R (R Z7568 u28 28) u92 92),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u126 Z2382 126),Z3859,(R (R Z5245 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5535 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1469 u30 30),Z2825,(R Z4439 u96 96)⟩,⟨⟨(R u71 Z366 71),(R Z5730 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1761 u100 100),(R Z3235 u64 64),(R (R Z4811 u76 76) u124 124)⟩,⟨⟨(R u65 Z843 65),(R (R Z6992 u28 28) u92 92),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2018 71),Z3569,(R (R Z5116 u84 84) u96 96)⟩,⟨⟨Z1104,(R (R Z7743 u28 28) u92 92),Z1104,Z1104⟩,(R (R (R Z2477 u16 16) u44 44) u64 64),Z3881,(R Z5290 u124 124)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5579 u124 124),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R (R (R Z1547 u78 78) u90 90) u96 96),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z4511 u100 100)⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z5831,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,Z1837,Z3326,(R (R (R Z4836 u76 76) u96 96) u124 124)⟩,⟨⟨Z897,(R Z7295 u16 16),Z897,Z897⟩,(R u108 (R u106 Z2173 106) 108),Z3619,(R Z5147 u84 84)⟩,⟨(R u7 Z1141 7),Z2579,(R (R Z4044 u76 76) u124 124),Z5430⟩⟩,⟨⟨⟨Z286,(R Z5626 u96 96),Z286,Z286⟩,Z1595,Z3018,Z4691⟩,⟨⟨(R u14 Z609 14),(R (R (R Z6311 u16 16) u28 28) u92 92),(R u14 Z609 14),(R u14 Z609 14)⟩,Z1928,Z3422,(R (R Z4884 u76 76) u112 112)⟩,⟨⟨Z969,(R (R (R Z7445 u16 16) u28 28) u92 92),Z969,Z969⟩,Z2321,Z3759,Z5214⟩,⟨(R Z1205 u56 56),Z2652,Z4197,Z5456⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17507 ok17507)
