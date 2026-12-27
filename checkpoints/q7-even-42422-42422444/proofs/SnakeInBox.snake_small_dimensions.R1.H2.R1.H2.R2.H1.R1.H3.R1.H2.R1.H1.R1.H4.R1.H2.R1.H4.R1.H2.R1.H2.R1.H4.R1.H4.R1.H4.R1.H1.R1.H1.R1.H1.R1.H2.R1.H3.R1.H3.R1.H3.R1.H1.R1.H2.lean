import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s35253 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 1071964470836396100) (lf 57349)) (node (lf 56628540153895) (lf 954873077803057192) (lf 56628540153895) (lf 56628540153895)) (node (lf 15503843527) (lf 1026932872340865100) (lf 15503843527) (lf 15503843527)) (node (lf 131407143297191) (lf 792708307113869320) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 684626317392527492) (lf 1008889888743620632) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8707709976289488437388) (lf 9150485875051465343020) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062962225558880396) (lf 134699302060040) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1007715) (lf 747674509863337996) (lf 1007715) (lf 1007715))) (node (node (lf 1812111379) (lf 918844280247222283) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 14227947604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577716375) (lf 134701180911652) (lf 16577716375) (lf 16577716375)) (node (lf 2056413) (lf 828753600967917590) (lf 2056413) (lf 2056413))) (node (node (lf 981871590588432522) (lf 837753100688637976) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1548465) (lf 918836585679126586) (lf 1548465) (lf 1548465)) (node (lf 12913153249393756454942) (lf 138001863278660) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375389) (lf 7453277330577507614758) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335429) (lf 3375461) (lf 1335429) (lf 1335429)) (node (lf 57727112241189) (lf 116555346772008) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745221) (lf 9371981933915436531796) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731139051561) (lf 891787498379329544) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 5167751181) (lf 837764098019508268) (lf 5167751181) (lf 5167751181)) (node (lf 11745452199) (lf 1008900881645305900) (lf 11745452199) (lf 11745452199)) (node (lf 14966972619) (lf 134699570495500) (lf 14966972619) (lf 14966972619)) (node (lf 2056371) (lf 101164465717260) (lf 2056371) (lf 2056371))) (node (node (lf 10182981044251920580612) (lf 981901276059746388) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11585104749883086422042) (lf 136354743648356) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 66526963769369) (lf 137999850012710) (lf 66526963769369) (lf 66526963769369)) (node (lf 14093884496544902398014) (lf 7453232287984164061210) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1302683) (lf 9371900836136794882072) (lf 1302683) (lf 1302683)) (node (lf 15235342531) (lf 7822338331533634011208) (lf 15235342531) (lf 15235342531)) (node (lf 17114587343) (lf 138003608223824) (lf 17114587343) (lf 17114587343)) (node (lf 3260715) (lf 7453277332776530870314) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483134469) (lf 3342703) (lf 2483134469) (lf 2483134469)) (node (lf 102816082649251) (lf 1117019159478976552) (lf 102816082649251) (lf 102816082649251)) (node (lf 50032947060803) (lf 1144037459111002208) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315693645) (lf 6272559594774731063308) (lf 7315693645) (lf 7315693645))) (node (node (lf 647215) (lf 14630871130) (lf 647215) (lf 647215)) (node (lf 11879686289) (lf 126456051843126) (lf 11879686289) (lf 11879686289)) (node (lf 6107586627) (lf 1130500273559961622) (lf 6107586627) (lf 6107586627)) (node (lf 8523800631) (lf 7453223277486374420500) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268893331) (lf 123154631311456) (lf 10268893331) (lf 10268893331)) (node (lf 1548461) (lf 8412616117599299239990) (lf 1548461) (lf 1548461)) (node (lf 122610379350219) (lf 134701583761450) (lf 122610379350219) (lf 122610379350219)) (node (lf 3449251) (lf 855768597501820954) (lf 3449251) (lf 3449251))) (node (node (lf 1843345) (lf 94565113888808) (lf 1843345) (lf 1843345)) (node (lf 125907571876035) (lf 8486484168583169130568) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789635) (lf 7305577260705321746440) (lf 15369789635) (lf 15369789635)) (node (lf 3522875) (lf 909823888732012592) (lf 3522875) (lf 3522875)))) (node (node (node (lf 188423) (lf 3375485) (lf 188423) (lf 188423)) (node (lf 11068532859376786243596) (lf 7379517379178834346028) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1679437) (lf 1130488177992351752) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 6051225687487578062860) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842271574581133446) (lf 1035927979182309430) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 65425170161703) (lf 126457259802696) (lf 65425170161703) (lf 65425170161703)) (node (lf 102762974726248130400632900) (lf 138001058578458) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1693419988130267224) (lf 7453340371076686266388) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12416393367) (lf 1035911484024356888) (lf 12416393367) (lf 12416393367)) (node (lf 17114325175) (lf 8486511180285328752694) (lf 17114325175) (lf 17114325175)) (node (lf 6510321749) (lf 16443179096) (lf 6510321749) (lf 6510321749)) (node (lf 3244303) (lf 7010555471708161441828) (lf 3244303) (lf 3244303))) (node (node (lf 15235113123) (lf 918834384642424872) (lf 15235113123) (lf 15235113123)) (node (lf 8412670170696942895236) (lf 1144024264971468872) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1099004218327990436) (lf 7453223270889304653832) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424585) (lf 12348883032) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 548869) (lf 3490139) (lf 108858631192646) (lf 548869)) (node (lf 88859811084653856798556166) (lf 1035937872303685672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166964805) (lf 1144026463994724428) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071983720075411622) (lf 909828288926007304) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 900803498022609030) (lf 100064886702120) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 4228259887) (lf 8265060173910305767468) (lf 4228259887) (lf 4228259887)) (node (lf 1695823) (lf 1130484879725854732) (lf 1695823) (lf 1695823)) (node (lf 111830139851395718072385586) (lf 7453250294686092181516) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10134659219) (lf 954873081494143048) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 125358956118106) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135254830104726) (lf 134701181108260) (lf 135254830104726) (lf 135254830104726)) (node (lf 2007229) (lf 7453277321781414592534) (lf 2007229) (lf 2007229))) (node (node (lf 1812111373) (lf 8486403077401597247512) (lf 1812111373) (lf 1812111373)) (node (lf 4765294659) (lf 954865382698156090) (lf 4765294659) (lf 4765294659)) (node (lf 15101321435) (lf 1130514570432561222) (lf 15101321435) (lf 15101321435)) (node (lf 3178789) (lf 882806693175001126) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597575) (lf 3506533) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 1026940568519524392) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933703852041) (lf 1008926170412744794) (lf 48933703852041) (lf 48933703852041)) (node (lf 59930564976683) (lf 909801898499457032) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 112711552835717) (lf 1008900883859898412) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452263) (lf 9371972904725949218860) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 1130488178797658132) (lf 16040845519) (lf 16040845519)) (node (lf 9224480056518695862450) (lf 855760900920426508) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 954846693886673028) (lf 1026937272333533268) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103916399583387) (lf 139653412798566) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691900407449987383320) (lf 137999850209318) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1148555360443678942) (lf 7010528444612839030810) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10671579287) (lf 9371954879332323426328) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 8486421118188385828936) (lf 1613893) (lf 1613893)) (node (lf 53332690018385) (lf 16442523736) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178801) (lf 101166478983210) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9463472261) (lf 3424627) (lf 9463472261) (lf 9463472261)) (node (lf 837764100167843978) (lf 102266124582956) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 99739700883462732043010058) (lf 1144039658134257764) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941709) (lf 7231790286609372577804) (lf 1941709) (lf 1941709))) (node (node (lf 1302673) (lf 15435874315) (lf 1302673) (lf 1302673)) (node (lf 3959840803) (lf 109963645616186) (lf 3959840803) (lf 3959840803)) (node (lf 14295916739) (lf 1130512368188047382) (lf 14295916739) (lf 14295916739)) (node (lf 2040055) (lf 828755799856988180) (lf 2040055) (lf 2040055))) (node (node (lf 12282224791) (lf 1035953267949748324) (lf 12282224791) (lf 12282224791)) (node (lf 69823216705591) (lf 7822338321638029361206) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245066907) (lf 1130512369932877872) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178761) (lf 6494001601647080685604) (lf 3178761) (lf 3178761))) (node (node (lf 2885984291) (lf 12482723880) (lf 2885984291) (lf 2885984291)) (node (lf 117111747322053) (lf 8486511190180933402696) (lf 117111747322053) (lf 117111747322053)) (node (lf 1035953273856082082) (lf 666607518621007880) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3350935) (lf 104465953521726) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1237127) (lf 3473789) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 819749697295401004) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 1130500272620437512) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773452495) (lf 7453178237092054122508) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5435957261) (lf 918836587893719098) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957927) (lf 116561923440716) (lf 101717107957927) (lf 101717107957927)) (node (lf 117112149942421) (lf 1103492969715548186) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056315) (lf 891794095985967124) (lf 2056315) (lf 2056315))) (node (node (lf 101715094446217) (lf 109961363914776) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911309471) (lf 9371972910223507357750) (lf 105015911309471) (lf 105015911309471)) (node (lf 761941) (lf 138004682702958) (lf 761941) (lf 761941)) (node (lf 3195157) (lf 101166076330020) (lf 3195157) (lf 3195157))) (node (node (lf 10773096719422698307588) (lf 1035927976698888232) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 56630151012419) (lf 8412670172889455689804) (lf 56630151012419) (lf 56630151012419)) (node (lf 65428391796839) (lf 6494001586253917896712) (lf 65428391796839) (lf 65428391796839)) (node (lf 3490125) (lf 891817186803892286) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548875) (lf 3277151) (lf 111057654448202) (lf 548875)) (node (lf 127005875364007) (lf 954875276826345512) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874311) (lf 8486511196778003169364) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500755045) (lf 7305766411889671651336) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 352267) (lf 116557292929064) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 9150503889449974857772) (lf 7449468971) (lf 7449468971)) (node (lf 7449747535) (lf 1130494775330652172) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 7010555458514021908492) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 1117002668079775816) (lf 10403111059) (lf 10403111059)) (node (lf 16711622809) (lf 139652607492186) (lf 16711622809) (lf 16711622809)) (node (lf 53332287332425) (lf 1130500274633703462) (lf 53332287332425) (lf 53332287332425)) (node (lf 1126034063100707004) (lf 7453340372176197894166) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 156136825323532) (lf 8412634115505134338072) (lf 156136825323532) (lf 156136825323532)) (node (lf 5570650179) (lf 981886980462428218) (lf 5570650179) (lf 5570650179)) (node (lf 17114603743) (lf 138001997692998) (lf 17114603743) (lf 17114603743)) (node (lf 3211559) (lf 101166210547750) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3342697) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 1026943867054456872) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 1117012562409242714) (lf 110514274869385) (lf 110514274869385)) (node (lf 109412288176133265261609034) (lf 999873890375893000) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 918828891648401546) (lf 1144008872681259052) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11215841098488869093392) (lf 9372062976718496792620) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53331750363153) (lf 1130512368053829652) (lf 53331750363153) (lf 53331750363153)) (node (lf 2040053) (lf 76972793987084) (lf 2040053) (lf 2040053))) (node (node (lf 116558434312324) (lf 1117009265149542484) (lf 116558434312324) (lf 116558434312324)) (node (lf 102816351084699) (lf 7379535399074901999670) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398212635) (lf 1130507971483648042) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162371) (lf 7453277323980437848090) (lf 3162371) (lf 3162371))) (node (node (lf 14966579351) (lf 819749693805658152) (lf 14966579351) (lf 14966579351)) (node (lf 55530505183301) (lf 8265096218100487585864) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401323098192) (lf 1130534363252768862) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3408183) (lf 891806191687614506) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 119858310889516) (lf 26941055131661) (lf 26941055131661)) (node (lf 113813212455107) (lf 137998105485324) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906480301) (lf 666609716570521612) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433739) (lf 1138794) (lf 1433739) (lf 1433739)) (node (lf 12282388627) (lf 12483117114) (lf 12282388627) (lf 12282388627)) (node (lf 1728659) (lf 134700241584150) (lf 1728659) (lf 1728659)) (node (lf 17114783927) (lf 765693307493105684) (lf 17114783927) (lf 17114783927))) (node (node (lf 48929945346069) (lf 1144040758518464614) (lf 48929945346069) (lf 48929945346069)) (node (lf 11732412989545260630046) (lf 9150503894947532996662) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9224371956933029609626) (lf 1130525564072607792) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293449) (lf 747687705076613156) (lf 3293449) (lf 3293449))) (node (node (lf 11208532131) (lf 14630469672) (lf 11208532131) (lf 11208532131)) (node (lf 125907571875973) (lf 8486529204579442917448) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076773038304280612) (lf 6272586614173472079880) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227973) (lf 107764488405060) (lf 3227973) (lf 3227973)))) (node (node (node (lf 22541666230281) (lf 3383707) (lf 22541666230281) (lf 22541666230281)) (node (lf 103915728511117) (lf 837764095804915756) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939107644646129676) (lf 1130511267736879112) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15973843120) (lf 7453223273088327909388) (lf 15973843120) (lf 15973843120))) (node (node (lf 9731940489) (lf 981886982677020730) (lf 9731940489) (lf 9731940489)) (node (lf 101717107859607) (lf 126457528238156) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098995421161226388) (lf 137999044902938) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1007675) (lf 81370840432660) (lf 1007675) (lf 1007675))) (node (node (lf 3959676955) (lf 123155503644696) (lf 3959676955) (lf 3959676955)) (node (lf 140200551833759) (lf 8043681238323460374586) (lf 140200551833759) (lf 140200551833759)) (node (lf 14832853197) (lf 1130514569895690302) (lf 14832853197) (lf 14832853197)) (node (lf 3277079) (lf 999889283538681892) (lf 3277079) (lf 3277079))) (node (node (lf 125905692565637) (lf 954865381221548072) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736546106405347334) (lf 8265123241897275113548) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61029808136231) (lf 747672310840082440) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342673) (lf 104460584681534) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981531652230) (lf 112157300195368) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259986953) (lf 8486529211176512684116) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500754985) (lf 882780299124572168) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1400971) (lf 9329000488) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 954857686116761644) (lf 11879702699) (lf 11879702699)) (node (lf 6375989319) (lf 1130512367516958732) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 855785093665898508) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 1008918476045942860) (lf 14161240211) (lf 14161240211)) (node (lf 34638576050203) (lf 136354475212896) (lf 34638576050203) (lf 34638576050203)) (node (lf 48933972287513) (lf 1130511269750145062) (lf 48933972287513) (lf 48933972287513)) (node (lf 69826975096895) (lf 6493992588950267789338) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 6375596059) (lf 8265096191712208519192) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 1035930175990972474) (lf 14161584323) (lf 14161584323)) (node (lf 14967070927) (lf 1130525565817438282) (lf 14967070927) (lf 14967070927)) (node (lf 3326247) (lf 7453340380972290916390) (lf 3326247) (lf 3326247)))) (node (node (node (lf 872488965) (lf 3457387) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 1035953265466703912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490503816) (lf 9150612004428334268512) (lf 13490503816) (lf 13490503816)) (node (lf 1941613) (lf 5534689831825006821388) (lf 1941613) (lf 1941613))) (node (node (lf 253969) (lf 13422911560) (lf 253969) (lf 253969)) (node (lf 11879702701) (lf 116560447045686) (lf 11879702701) (lf 11879702701)) (node (lf 12396644407632502259728) (lf 1130488178931875862) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523817079) (lf 7453178241490100633620) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256632912558071889926) (lf 119856096428122) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9224218816401005428890) (lf 9371783759039157452854) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584825608357357961290) (lf 1130514568553513002) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3252619) (lf 101165405175834) (lf 3252619) (lf 3252619))) (node (node (lf 1843359) (lf 981879282806915112) (lf 1843359) (lf 1843359)) (node (lf 97926090784102505085681668) (lf 9150539933640156676168) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913040483) (lf 7305541231908302716936) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 909828291610361904) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 3506553) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 11543593004) (lf 26941055082509) (lf 26941055082509)) (node (lf 927853687049044106) (lf 138002266234954) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13503516619794991923246) (lf 6272568601973985820684) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695879) (lf 918834388870463542) (lf 1695879) (lf 1695879)) (node (lf 1499191) (lf 116561655005256) (lf 1499191) (lf 1499191)) (node (lf 48933972369429) (lf 1130494776270176282) (lf 48933972369429) (lf 48933972369429)) (node (lf 2039929) (lf 855785094202769428) (lf 2039929) (lf 2039929))) (node (node (lf 10268893333) (lf 10200875032) (lf 10268893333) (lf 10268893333)) (node (lf 12819325087) (lf 9150539923744552026166) (lf 12819325087) (lf 12819325087)) (node (lf 6510321755) (lf 138001998348358) (lf 6510321755) (lf 6510321755)) (node (lf 3244301) (lf 7453250307880231714852) (lf 3244301) (lf 3244301))) (node (node (lf 11476983971) (lf 868392) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182341) (lf 1035937872572366920) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909316706469) (lf 693629116385280008) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227975) (lf 111063023091786) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79791760533807327459983364) (lf 3539327) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707709976289488486564) (lf 8043681230626878980140) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871693) (lf 1130514566271811592) (lf 130305886871693) (lf 130305886871693)) (node (lf 1007735) (lf 6272640659568023879692) (lf 1007735) (lf 1007735))) (node (node (lf 11879456905) (lf 102263910383674) (lf 11879456905) (lf 11879456905)) (node (lf 100617327796375) (lf 119860995244116) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967005335) (lf 138001058660388) (lf 14967005335) (lf 14967005335)) (node (lf 1007725) (lf 7453178242589612261398) (lf 1007725) (lf 1007725))) (node (node (lf 85232590957989897410068490) (lf 136349643374616) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564857) (lf 900822187169611834) (lf 1564857) (lf 1564857)) (node (lf 1008927827197329612) (lf 134702925938750) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3195163) (lf 828755801064947750) (lf 3195163) (lf 3195163))) (node (node (lf 125355399856260) (lf 1035930175722176552) (lf 125355399856260) (lf 125355399856260)) (node (lf 127007486189767) (lf 9371927886321861476428) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526567) (lf 7453250292487068925960) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178841) (lf 107758045757508) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 90117) (lf 3391835) (lf 909835983359918150) (lf 90117)) (node (lf 56628540137507) (lf 981894675969933352) (lf 56628540137507) (lf 56628540137507)) (node (lf 8486430125394151096454) (lf 9150611993433217990732) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805189808295) (lf 792708308187611144) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7379382255801213173892) (lf 94567328481320) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1433647) (lf 9371846803936382615596) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464460) (lf 137997836943368) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1007699) (lf 747674510937079820) (lf 1007699) (lf 1007699))) (node (node (lf 1812127763) (lf 918844284475113544) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 136353669906516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577519767) (lf 137999715794980) (lf 16577519767) (lf 16577519767)) (node (lf 2056381) (lf 7453232285785140805654) (lf 2056381) (lf 2056381))) (node (node (lf 981886983952621706) (lf 7822320290746845429784) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1515697) (lf 9150503897146556252218) (lf 1515697) (lf 1515697)) (node (lf 105785658228184424664121374) (lf 138001863344196) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3440925) (lf 792724799788285990) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597573) (lf 3391845) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 1117009263874179112) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933166948361) (lf 1117009263874359380) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500509225) (lf 891787498916200456) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 81000834017446539126980612) (lf 900814488306286599) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 9371954890327439704108) (lf 12819226795) (lf 12819226795)) (node (lf 16040714443) (lf 137998105378828) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 101164465848332) (lf 1859795) (lf 1859795))) (node (node (lf 117108257235091) (lf 981901276328181844) (lf 117108257235091) (lf 117108257235091)) (node (lf 105016045559979) (lf 139653278580836) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526426767385) (lf 137999850078246) (lf 66526426767385) (lf 66526426767385)) (node (lf 140204310388959) (lf 747682207518474266) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1302679) (lf 8412724187497681911832) (lf 1302679) (lf 1302679)) (node (lf 14161633475) (lf 8043699260418551283784) (lf 14161633475) (lf 14161633475)) (node (lf 17114587295) (lf 16845176912) (lf 17114587295) (lf 17114587295)) (node (lf 3309867) (lf 792726998811541546) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 6862972516324592599178) (lf 1144040757645852712) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829979623499) (lf 9372063005305799114848) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315693613) (lf 6493920523659648335884) (lf 7315693613) (lf 7315693613))) (node (node (lf 81605370723245044590002182) (lf 15033524320) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450129) (lf 12214681654) (lf 1450129) (lf 1450129)) (node (lf 6107586579) (lf 138001058545686) (lf 6107586579) (lf 6107586579)) (node (lf 7986798647) (lf 738671708655091732) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671562903) (lf 1117015861950873696) (lf 10671562903) (lf 10671562903)) (node (lf 1564735) (lf 8486403093894271664182) (lf 1564735) (lf 1564735)) (node (lf 122610379350171) (lf 138000118644778) (lf 122610379350171) (lf 122610379350171)) (node (lf 3514795) (lf 891797395594592282) (lf 3514795) (lf 3514795))) (node (node (lf 123155906756752) (lf 1116987273641295912) (lf 123155906756752) (lf 123155906756752)) (node (lf 117111747289283) (lf 981894677043822664) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789603) (lf 7453151213295266594824) (lf 15369789603) (lf 15369789603)) (node (lf 3244351) (lf 96764003287088) (lf 3244351) (lf 3244351)))) (node (node (node (lf 319495) (lf 3391869) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 7527091331768779194412) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 1130493675550572552) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911023) (lf 6272586616372495335436) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 100064887128118) (lf 1187857) (lf 1187857)) (node (lf 65425170161687) (lf 13422641224) (lf 65425170161687) (lf 65425170161687)) (node (lf 102762974726248130400632852) (lf 1130507970409906202) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712122612) (lf 855765298966937620) (lf 16712122612) (lf 16712122612))) (node (node (lf 101715094462601) (lf 94568200896536) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325167) (lf 9150593966940080570422) (lf 17114325167) (lf 17114325167)) (node (lf 6510321741) (lf 138003608961118) (lf 6510321741) (lf 6510321741)) (node (lf 3260687) (lf 792723700276658212) (lf 3260687) (lf 3260687))) (node (node (lf 8338730055520019054755) (lf 954863182198259752) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172895966150788) (lf 9372062992111659581512) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074083391570215076) (lf 738665111585325064) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162443) (lf 122058139566174) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286727) (lf 3162463) (lf 999907975907491910) (lf 286727)) (node (lf 88859811120685952419553286) (lf 109958276907048) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 57729259987013) (lf 9372062994310682837068) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108012517094375590) (lf 101164197216264) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1138699) (lf 102263909990440) (lf 1138699) (lf 1138699)) (node (lf 7449485359) (lf 8412634126500250615852) (lf 7449485359) (lf 7449485359)) (node (lf 5436465227) (lf 1130485979237498892) (lf 5436465227) (lf 5436465227)) (node (lf 2023669) (lf 765688907835981836) (lf 2023669) (lf 2023669))) (node (node (lf 10403094675) (lf 981894679258415176) (lf 10403094675) (lf 10403094675)) (node (lf 12416639129) (lf 126458467762266) (lf 12416639129) (lf 12416639129)) (node (lf 135254024700054) (lf 137999715991588) (lf 135254024700054) (lf 135254024700054)) (node (lf 1941725) (lf 909828289865531414) (lf 1941725) (lf 1941725))) (node (node (lf 156136825372692) (lf 9150485864056349065240) (lf 156136825372692) (lf 156136825372692)) (node (lf 5033730115) (lf 9150539925943575281722) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195727) (lf 138001997496390) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195173) (lf 891813892429758502) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1204363) (lf 3359079) (lf 1204363) (lf 1204363)) (node (lf 57727649128485) (lf 1035947767908483112) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874249) (lf 9150593986731289870426) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076801067) (lf 74772696924168) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 774698310208405636) (lf 1035922481624170540) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040583343) (lf 1035922479409578028) (lf 16040583343) (lf 16040583343)) (node (lf 1071978770998051014) (lf 1130493676355878932) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 991349) (lf 7453376395475658784780) (lf 991349) (lf 991349))) (node (node (lf 116558434312338) (lf 1026937272601968724) (lf 116558434312338) (lf 116558434312338)) (node (lf 105015911276715) (lf 16643981418) (lf 105015911276715) (lf 105015911276715)) (node (lf 103972048137830297449857048) (lf 1130534359494672422) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1148555360443678910) (lf 7453250302382673575962) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12819095707) (lf 8486529178191163850776) (lf 12819095707) (lf 12819095707)) (node (lf 55530505150531) (lf 918844282260521032) (lf 55530505150531) (lf 55530505150531)) (node (lf 12986944728738600517712) (lf 8255242328) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211569) (lf 101166479114282) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000343173) (lf 3473779) (lf 10000343173) (lf 10000343173)) (node (lf 837765199679471754) (lf 109962706092076) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 99740291179273090748661770) (lf 1144040757645885542) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941677) (lf 7305577262904345001996) (lf 1941677) (lf 1941677))) (node (node (lf 1433745) (lf 15436177510) (lf 1433745) (lf 1433745)) (node (lf 3959840787) (lf 119859250413626) (lf 3959840787) (lf 3959840787)) (node (lf 14295916691) (lf 1130514567211335702) (lf 14295916691) (lf 14295916691)) (node (lf 16712130743) (lf 7010528441314304147476) (lf 16712130743) (lf 16712130743))) (node (node (lf 6715326495144419672198) (lf 125353654567012) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823216705583) (lf 8043699250522946633782) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610245001371) (lf 1130514568956166192) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211529) (lf 828753601907441700) (lf 3211529) (lf 3211529))) (node (node (lf 2886000675) (lf 13422362664) (lf 2886000675) (lf 2886000675)) (node (lf 125907840344261) (lf 1008916274808094792) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 828744803935240200) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 891820490707484740) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3506557) (lf 1368199) (lf 1368199)) (node (lf 103915460059277) (lf 9371765739143089799212) (lf 103915460059277) (lf 103915460059277)) (node (lf 59928551710733) (lf 134702523547656) (lf 59928551710733) (lf 59928551710733)) (node (lf 1144045712428351662) (lf 828752500785184780) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 3288473609) (lf 954865384644313146) (lf 3288473609) (lf 3288473609)) (node (lf 101717107957911) (lf 119860458373196) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510330671253) (lf 1130514567479771162) (lf 121510330671253) (lf 121510330671253)) (node (lf 1040507) (lf 891794097059708948) (lf 1040507) (lf 1040507))) (node (node (lf 12416393353) (lf 112160387203096) (lf 12416393353) (lf 12416393353)) (node (lf 140200551866551) (lf 9371981917422762115126) (lf 140200551866551) (lf 140200551866551)) (node (lf 761933) (lf 1130511271360757822) (lf 761933) (lf 761933)) (node (lf 3162391) (lf 101166076461092) (lf 3162391) (lf 3162391))) (node (node (lf 88255274378863047984037892) (lf 100062672109608) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027628456416746422278) (lf 954875278302806092) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61029942616135) (lf 828753600028393480) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178833) (lf 909831584239665214) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286739) (lf 3293535) (lf 6980042832) (lf 286739)) (node (lf 819750800901554310) (lf 1008918473160097832) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453641) (lf 1008922871877861460) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273498697) (lf 7453340364479616499720) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 614411) (lf 116557561364520) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 9371864818334892130348) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 1130496974353940492) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 7453277316283856453644) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 1144024265844047944) (lf 12013723795) (lf 12013723795)) (node (lf 136351858475160) (lf 125359358771296) (lf 136351858475160) (lf 136351858475160)) (node (lf 66526963769429) (lf 134702523793446) (lf 66526963769429) (lf 66526963769429)) (node (lf 2089087) (lf 82470352125974) (lf 2089087) (lf 2089087))) (node (node (lf 1302559) (lf 8486421091800106762264) (lf 1302559) (lf 1302559)) (node (lf 6644392003) (lf 9371927876426256826426) (lf 6644392003) (lf 6644392003)) (node (lf 15101321375) (lf 1130534361642156102) (lf 15101321375) (lf 15101321375)) (node (lf 3227943) (lf 999900283486847014) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597603) (lf 3359083) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 1035951066443415592) (lf 58827831877675) (lf 58827831877675)) (node (lf 13490503876) (lf 1144034160576118874) (lf 13490503876) (lf 13490503876)) (node (lf 109412288176133265261609002) (lf 74773770731528) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 918828891447050372) (lf 12214951990) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1369121227842879504) (lf 102266795671606) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 101553310987325458780586000) (lf 1130514567077117972) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007269) (lf 828744804740546580) (lf 2007269) (lf 2007269))) (node (node (lf 1237015) (lf 1144030862913814612) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029098) (lf 7527109351664846848054) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909905947) (lf 1130511270018580522) (lf 52232909905947) (lf 52232909905947)) (node (lf 3187075) (lf 855785094605422618) (lf 3187075) (lf 3187075))) (node (node (lf 14966841503) (lf 900814488306286632) (lf 14966841503) (lf 14966841503)) (node (lf 55531042054213) (lf 8412670170690432434248) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321437) (lf 134706147213416) (lf 15101321437) (lf 15101321437)) (node (lf 3424567) (lf 909820589123387434) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416811) (lf 123156845821996) (lf 59926672416811) (lf 59926672416811)) (node (lf 120410416455883) (lf 137999716098084) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 8191020978444014092300) (lf 1957999) (lf 1957999))) (node (node (lf 1695883) (lf 16644137080) (lf 1695883) (lf 1695883)) (node (lf 12550824099) (lf 136351925076026) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 137998776467478) (lf 14698569923) (lf 14698569923)) (node (lf 2023655) (lf 7453277320681902964756) (lf 2023655) (lf 2023655))) (node (node (lf 48929945346057) (lf 136348770959466) (lf 48929945346057) (lf 48929945346057)) (node (lf 96114251522628260181950494) (lf 8265096208204882935862) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9224362949183415074970) (lf 134701986414640) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326217) (lf 6494019616045590200356) (lf 3326217) (lf 3326217))) (node (node (lf 11476967587) (lf 15033172008) (lf 11476967587) (lf 11476967587)) (node (lf 125908377247941) (lf 1026930673317609544) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076771388835266596) (lf 828747002958528520) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260741) (lf 108863999836230) (lf 3260741) (lf 3260741)))) (node (node (node (lf 40134926016521) (lf 3408255) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915460010125) (lf 9371783753541599313964) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114897932) (lf 1103490769484300296) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15973843120) (lf 738667310071709708) (lf 15973843120) (lf 15973843120))) (node (node (lf 1187981) (lf 1008908580441292858) (lf 1187981) (lf 1187981)) (node (lf 135802102669479) (lf 13691076684) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002017000365523092) (lf 1130534358689366042) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089211) (lf 81370840498196) (lf 2089211) (lf 2089211))) (node (node (lf 6107160603) (lf 125354526933016) (lf 6107160603) (lf 6107160603)) (node (lf 9371806279240076607646) (lf 8265042167208377647162) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15101305045) (lf 138001460625470) (lf 15101305045) (lf 15101305045)) (node (lf 3293463) (lf 90166933520420) (lf 3293463) (lf 3293463))) (node (node (lf 94569074278532) (lf 981886979388424232) (lf 94569074278532) (lf 94569074278532)) (node (lf 12027736546106338197510) (lf 8412697194487219961932) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 108203214782563847118798918) (lf 747672311913824264) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391829) (lf 891820483728162884) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 1106053) (lf 1106053)) (node (lf 8486322024707295297670) (lf 1008922871206674472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 9150611997831264501844) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273269289) (lf 882780299661443080) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1663115) (lf 136348770959400) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 8265123224305089069100) (lf 11879702695) (lf 11879702695)) (node (lf 7449731143) (lf 1130514566540247052) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 882806691430170636) (lf 2023603) (lf 2023603))) (node (node (lf 7748434236364146507923) (lf 112159515033676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 139653010145376) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426865689) (lf 1130512369261789222) (lf 66526426865689) (lf 66526426865689)) (node (lf 69826438225983) (lf 7453223280784909303834) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228112407) (lf 8412670144302153367576) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 9371981919621785370682) (lf 15235326147) (lf 15235326147)) (node (lf 17114587355) (lf 138002266128458) (lf 17114587355) (lf 17114587355)) (node (lf 3162411) (lf 855775194571587622) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409359877) (lf 3260783) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267570048622602) (lf 125351439925288) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13490487432) (lf 9371972933313251541088) (lf 13490487432) (lf 13490487432)) (node (lf 7315742821) (lf 5682263784414951669772) (lf 7315742821) (lf 7315742821))) (node (node (lf 647185) (lf 13691347020) (lf 647185) (lf 647185)) (node (lf 1450159) (lf 119858981978166) (lf 1450159) (lf 1450159)) (node (lf 12396644407632368042000) (lf 1130493676490096662) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8121147495) (lf 693635713455046676) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256632915856673923078) (lf 1117012563684425818) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9224227823600260169882) (lf 7822320307239519846454) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608357357961242) (lf 138000118448170) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3318163) (lf 101165405241370) (lf 3318163) (lf 3318163))) (node (node (lf 1253521) (lf 1008900880973791272) (lf 1253521) (lf 1253521)) (node (lf 97926681079912863791333380) (lf 9371900862525073948744) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181475939) (lf 7453115184498247565320) (lf 7181475939) (lf 7181475939)) (node (lf 3440955) (lf 101166881767472) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221798021) (lf 3539321) (lf 13221798021) (lf 13221798021)) (node (lf 11068532859376786292772) (lf 136350985551916) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 981897982156300426) (lf 16845283408) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 13503584176538449985582) (lf 828744804203675660) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1433759) (lf 954863185889493046) (lf 1433759) (lf 1433759)) (node (lf 34638307680295) (lf 119860189937736) (lf 34638307680295) (lf 34638307680295)) (node (lf 46734814781461) (lf 765696606900404250) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872496543863466164312) (lf 909828289731313684) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 84122774184073) (lf 837753097467265048) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325179) (lf 981884781439172662) (lf 17114325179) (lf 17114325179)) (node (lf 6241869909) (lf 134703731900490) (lf 6241869909) (lf 6241869909)) (node (lf 3326221) (lf 765702102512386084) (lf 3326221) (lf 3326221))) (node (node (lf 12013854883) (lf 16643981352) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172896167502018) (lf 9150620998433449492552) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307497435301) (lf 6125057697579801018376) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260743) (lf 111063023288394) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79791760605864921497911300) (lf 116557561364487) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707655931444491223180) (lf 8412616112101741101100) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793800333) (lf 137997836746760) (lf 121509793800333) (lf 121509793800333)) (node (lf 974947) (lf 828753600296828940) (lf 974947) (lf 974947))) (node (node (lf 1450129) (lf 1116994971498381370) (lf 1450129) (lf 1450129)) (node (lf 105015642742935) (lf 123159530176596) (lf 105015642742935) (lf 105015642742935)) (node (lf 14161600663) (lf 1130507971080994852) (lf 14161600663) (lf 14161600663)) (node (lf 893021) (lf 693636812966674454) (lf 893021) (lf 893021))) (node (node (lf 120409073901723) (lf 139648178307096) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564849) (lf 9150485882748046737466) (lf 1564849) (lf 1564849)) (node (lf 1826911) (lf 138001460822078) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 7453250308979743342630) (lf 3244315) (lf 3244315))) (node (node (lf 1026915284114751620) (lf 102261695397928) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503794375) (lf 8412724216084984234060) (lf 15503794375) (lf 15503794375)) (node (lf 127008828350631) (lf 765686708812726280) (lf 127008828350631) (lf 127008828350631)) (node (lf 3227993) (lf 107759119499332) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 108857557385286) (lf 155653)) (node (lf 56628540203047) (lf 1008916274136809512) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646665) (lf 9371972922318135263308) (lf 1646665) (lf 1646665)) (node (lf 1108016365720846534) (lf 882806691161735176) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 900799099506311300) (lf 1138728) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719403) (lf 7822338316140471222316) (lf 3288719403) (lf 3288719403)) (node (lf 8707854107422429315212) (lf 666609718516678668) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 828755799320117260) (lf 811091) (lf 811091))) (node (node (lf 3422773267) (lf 954873077803057159) (lf 3422773267) (lf 3422773267)) (node (lf 9076626847213796245654) (lf 139652204838996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135254830104774) (lf 134701180977188) (lf 135254830104774) (lf 135254830104774)) (node (lf 2007277) (lf 828755799991205910) (lf 2007277) (lf 2007277))) (node (node (lf 981886983751221386) (lf 8265042148516679974936) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 104466222612656) (lf 9371864826031473524794) (lf 104466222612656) (lf 104466222612656)) (node (lf 12913288357932668928030) (lf 1130525565414785092) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3490077) (lf 792724800862027814) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204359) (lf 3424613) (lf 1204359) (lf 1204359)) (node (lf 57727649128487) (lf 1144030862041055272) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259970569) (lf 1144030862041235540) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282128667113555558440) (lf 891787499989942280) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 95117487743109) (lf 900814492802809900) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040452267) (lf 1026915280154820652) (lf 16040452267) (lf 16040452267)) (node (lf 14966972615) (lf 1130534357749841932) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 7453340366678639755276) (lf 1859763) (lf 1859763))) (node (node (lf 117108257235077) (lf 1008922873824018516) (lf 117108257235077) (lf 117108257235077)) (node (lf 105016045559963) (lf 15435907174) (lf 105016045559963) (lf 105016045559963)) (node (lf 12691792317210304249880) (lf 1130525563401519142) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 140204310257855) (lf 6494019610548032061466) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1564831) (lf 8486511163792654336024) (lf 1564831) (lf 1564831)) (node (lf 15235375299) (lf 8265060189303468556360) (lf 15235375299) (lf 15235375299)) (node (lf 9371954918371161129118) (lf 138004682096720) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3457325) (lf 792726999885283370) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3359091) (lf 4630683653) (lf 4630683653)) (node (lf 783720904639398026) (lf 139646433312808) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 58829979639883) (lf 9150621013826612281444) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315497005) (lf 828743704692031500) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187979) (lf 15301927012) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 136351656640566) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 1130507970141470742) (lf 1745107) (lf 1745107)) (node (lf 17114800375) (lf 828753600833699860) (lf 17114800375) (lf 17114800375))) (node (node (lf 12282175639) (lf 1117015862219309152) (lf 12282175639) (lf 12282175639)) (node (lf 34638576148527) (lf 900819988146356278) (lf 34638576148527) (lf 34638576148527)) (node (lf 121510733373595) (lf 1130534359763107882) (lf 121510733373595) (lf 121510733373595)) (node (lf 3547567) (lf 84669375381530) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 1144008871808172072) (lf 1335331) (lf 1335331)) (node (lf 125907840311491) (lf 9150566955237920948296) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007363) (lf 666607517010395144) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 909831590682116158) (lf 3277119) (lf 3277119)))) (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 8264961094718503436332) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162635) (lf 1130494775062216712) (lf 59928820162635) (lf 59928820162635)) (node (lf 17114718415) (lf 6493947545257412608012) (lf 17114718415) (lf 17114718415))) (node (node (lf 1140957193) (lf 1116992772475125814) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578662) (lf 136352864600136) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 102762974726246480931749908) (lf 1130511268944838682) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905708437688) (lf 855765300040679444) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10268876937) (lf 100065759117336) (lf 10268876937) (lf 10268876937)) (node (lf 17114325151) (lf 8486529194683838267446) (lf 17114325151) (lf 17114325151)) (node (lf 794717) (lf 16443179112) (lf 794717) (lf 794717)) (node (lf 3293455) (lf 792723701350400036) (lf 3293455) (lf 3293455))) (node (node (lf 1351717) (lf 981884780365135912) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167501956) (lf 8043735291414593568844) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1099008066820014244) (lf 738665112659066888) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195211) (lf 130854232637544) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 155659) (lf 3211615) (lf 1071965570348154950) (lf 155659)) (node (lf 88859811120685952352403462) (lf 1117002666804314152) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 8265123246295321624660) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108016365720617126) (lf 101164197281800) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 106507) (lf 109960491499560) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 8486421102795223040044) (lf 3154468903) (lf 3154468903)) (node (lf 5436465223) (lf 1130488178260787212) (lf 5436465223) (lf 5436465223)) (node (lf 2056437) (lf 765688908372852748) (lf 2056437) (lf 2056437))) (node (node (lf 12013707411) (lf 1008916277022687304) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 14630600794) (lf 16711622839) (lf 16711622839)) (node (lf 135254830006422) (lf 1130534359360454692) (lf 135254830006422) (lf 135254830006422)) (node (lf 1941693) (lf 101165136805910) (lf 1941693) (lf 1941693))) (node (node (lf 156136825372684) (lf 9371846792941266337816) (lf 156136825372684) (lf 156136825372684)) (node (lf 5033746499) (lf 8412697184591615311930) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862875) (lf 138001997561926) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227941) (lf 909828290939273254) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335435) (lf 3424615) (lf 1335435) (lf 1335435)) (node (lf 57727112224777) (lf 119853881704488) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745161) (lf 1026940568922259546) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030076604459) (lf 74773770665992) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 918813498284261508) (lf 94567328989228) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450033) (lf 9371981911925203976236) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 1130496974890811412) (lf 53331750412365) (lf 53331750412365)) (node (lf 958565) (lf 891789699013197836) (lf 958565) (lf 958565))) (node (node (lf 954846693886673028) (lf 116557561544788) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911276699) (lf 17046683754) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 1130500274902138922) (lf 1794139) (lf 1794139)) (node (lf 1148555360443547838) (lf 765696604954247194) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 14966579355) (lf 9371981900930087698456) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021443) (lf 9150503904843137646664) (lf 55531042021443) (lf 55531042021443)) (node (lf 1585320401457348696) (lf 138004682096728) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244337) (lf 7453340383171314171946) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 112161729380396) (lf 1417261) (lf 1417261)) (node (lf 99740291233317385855918090) (lf 1144050653250650218) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906676941) (lf 7453151215494289850380) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695889) (lf 868359) (lf 1695889) (lf 1695889)) (node (lf 12550856883) (lf 123157785346106) (lf 12550856883) (lf 12550856883)) (node (lf 1794259) (lf 137998776270870) (lf 1794259) (lf 1794259)) (node (lf 17114783975) (lf 7453250299084138692628) (lf 17114783975) (lf 17114783975))) (node (node (lf 1253401) (lf 126453166194790) (lf 1253401) (lf 1253401)) (node (lf 69823216705567) (lf 8412634131997808754742) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224371956933029675210) (lf 138000521101360) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227913) (lf 7453232293481722200100) (lf 3227913) (lf 3227913))) (node (node (lf 3422904355) (lf 13690830888) (lf 3422904355) (lf 3422904355)) (node (lf 125908377215173) (lf 9150593976835685220424) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731139018789) (lf 7305586267904576503816) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178821) (lf 909834889216999492) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1630343) (lf 3539325) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 8043618180232095678508) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 138001058430984) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960177) (lf 7010501415318493364236) (lf 16040960177) (lf 16040960177))) (node (node (lf 5435957257) (lf 954865384912748602) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091751) (lf 123158993305676) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269653364932) (lf 137999044706330) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1007723) (lf 909808493958610964) (lf 1007723) (lf 1007723))) (node (node (lf 828746454143238280) (lf 116558433779736) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140200551866543) (lf 7527172404258653405242) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101305051) (lf 1130512370872401982) (lf 15101305051) (lf 15101305051)) (node (lf 3211543) (lf 7453340379872779288612) (lf 3211543) (lf 3211543))) (node (node (lf 10773348923200854310916) (lf 1116992771199516712) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217785703672605851654) (lf 9150539935839179931724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029942616103) (lf 7305658325498614562824) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211601) (lf 909831585313407038) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 130849266532432) (lf 548883)) (node (lf 1035923583015338118) (lf 1026932871938015272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745223) (lf 9150593983432754987092) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731273498665) (lf 855758701897170952) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1155211) (lf 119856096297000) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 8265096202707324796972) (lf 7449468967) (lf 7449468967)) (node (lf 6375989323) (lf 138001058463756) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 792710506137124876) (lf 2056439) (lf 2056439))) (node (node (lf 14161207443) (lf 954875280517398604) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 126458870415456) (lf 1531963) (lf 1531963)) (node (lf 53332287332377) (lf 138001058676774) (lf 53332287332377) (lf 53332287332377)) (node (lf 69826975227999) (lf 999881587628425238) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 2080595991) (lf 9150503878454858579992) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 8412724206189379584058) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862863) (lf 138002265931850) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260711) (lf 101166210678822) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831861283) (lf 1117015860944044072) (lf 58827831861283) (lf 58827831861283)) (node (lf 110514207752328) (lf 8486529217773582450784) (lf 110514207752328) (lf 110514207752328)) (node (lf 109412288176133265261412394) (lf 1071931485487562760) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 139275) (lf 12483387450) (lf 139275) (lf 139275)) (node (lf 1369121227842846736) (lf 109963377180726) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 12396576851988690042896) (lf 137998642053140) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007253) (lf 675621314945531924) (lf 2007253) (lf 2007253))) (node (node (lf 84022336846697872777953286) (lf 1008926172627337306) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9224227824150620029082) (lf 8043618185729653817398) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909840411) (lf 1130512369530224682) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 891813891624452122) (lf 3195139) (lf 3195139))) (node (node (lf 1302681) (lf 918828887084204072) (lf 1302681) (lf 1302681)) (node (lf 55531042086981) (lf 8486457146985404858440) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101313244) (lf 5460866824533992112136) (lf 15101313244) (lf 15101313244)) (node (lf 3522871) (lf 909820590197129258) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 125355869110316) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410282221763) (lf 138001460928574) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438324327) (lf 666609717644263436) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1302663) (lf 837769595577647158) (lf 1302663) (lf 1302663)) (node (lf 12550824083) (lf 139650460008506) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 1130534358420930582) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 792714904183635988) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945329673) (lf 139647305891946) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819325111) (lf 8412670160794827784246) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956382669815962) (lf 1130534360165761072) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178765) (lf 828755800930730020) (lf 3178765) (lf 3178765))) (node (node (lf 12013838499) (lf 15301640232) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289221) (lf 9150611991234194735176) (lf 117111747289221) (lf 117111747289221)) (node (lf 107598678076773038304034852) (lf 7305604282303086018568) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3162439) (lf 108864000032838) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40134926082057) (lf 3441023) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739076749) (lf 7527172396562072010796) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 1130512367248523272) (lf 112713566560397) (lf 112713566560397)) (node (lf 1949872) (lf 738667310608580620) (lf 1949872) (lf 1949872))) (node (node (lf 11879456909) (lf 1026922978950807610) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841255) (lf 136353133035596) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098999269653250196) (lf 1130494776941264932) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056411) (lf 6272586621870053474326) (lf 2056411) (lf 2056411))) (node (node (lf 6107127827) (lf 126454038577176) (lf 6107127827) (lf 6107127827)) (node (lf 12819341489) (lf 8412616119798322495546) (lf 12819341489) (lf 12819341489)) (node (lf 15101305037) (lf 138001460691006) (lf 15101305037) (lf 15101305037)) (node (lf 3326231) (lf 1071946878650351652) (lf 3326231) (lf 3326231))) (node (node (lf 125355869642914) (lf 1008908577555300392) (lf 125355869642914) (lf 125355869642914)) (node (lf 13490512067) (lf 981896876067078220) (lf 13490512067) (lf 13490512067)) (node (lf 108203214782563847118798886) (lf 6494019600652427411464) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424597) (lf 891820484265033796) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 1138821) (lf 1138821)) (node (lf 26940786663461) (lf 1026937269984591912) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874309) (lf 9371972926716181774420) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738633) (lf 882780300735184904) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3020038157) (lf 11543863340) (lf 3020038157) (lf 3020038157)) (node (lf 12819243183) (lf 981879283881033772) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 137998105182220) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 909828289194442764) (lf 2056419) (lf 2056419))) (node (node (lf 1220629) (lf 1117004867103031372) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909034) (lf 126459138850916) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 66526963769417) (lf 1103492970520854566) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544902529118) (lf 6272640667264605274138) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6375596055) (lf 8486457120597125791768) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 1144016568390074426) (lf 13624729795) (lf 13624729795)) (node (lf 14967070879) (lf 1130534361910591562) (lf 14967070879) (lf 14967070879)) (node (lf 3195179) (lf 909818390100131878) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 1117018059967332392) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 9371981940512506298464) (lf 1663051) (lf 1663051)) (node (lf 7315742797) (lf 6051198665889813790732) (lf 7315742797) (lf 7315742797))) (node (node (lf 385055) (lf 14228185172) (lf 385055) (lf 385055)) (node (lf 11879686289) (lf 123157516910646) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 1130494776001740822) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 828752501322055700) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256632915856606773254) (lf 1144034161180262490) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1548475) (lf 8043681236124437119030) (lf 1548475) (lf 1548475)) (node (lf 104576584825608357357895706) (lf 138000118513706) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326211) (lf 101165405372442) (lf 3326211) (lf 3326211))) (node (node (lf 15100747921) (lf 1026915279751708712) (lf 15100747921) (lf 15100747921)) (node (lf 97926681115943860034904068) (lf 8265123239698251857992) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7181492323) (lf 630578719991365640) (lf 7181492323) (lf 7181492323)) (node (lf 3473723) (lf 7453340386469849055280) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11068532859376786292748) (lf 139649520484396) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 981896882577490058) (lf 138003608412254) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13503584176538181550126) (lf 7453160222693544607756) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695903) (lf 981884783653765174) (lf 1695903) (lf 1695903)) (node (lf 34638307680279) (lf 123158724870216) (lf 34638307680279) (lf 34638307680279)) (node (lf 51133264076821) (lf 1130496975293464602) (lf 51133264076821) (lf 51133264076821)) (node (lf 1693419988264583272) (lf 101165002588180) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 101715094462613) (lf 900803493189976088) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819292335) (lf 9371927874227233570870) (lf 12819292335) (lf 12819292335)) (node (lf 6241869901) (lf 138002266783818) (lf 6241869901) (lf 6241869901)) (node (lf 3162383) (lf 765702103586127908) (lf 3162383) (lf 3162383))) (node (node (lf 15235080355) (lf 17046683688) (lf 15235080355) (lf 15235080355)) (node (lf 7822338331541218279556) (lf 9371981927318366765128) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1099008066820260036) (lf 6493992579054663139336) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3293511) (lf 12348751952) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79791760605869319544422404) (lf 10201686040) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8707709976289488486540) (lf 8486403088396713525292) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062970472097464516) (lf 137997836812296) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 974931) (lf 7453232280287582666764) (lf 974931) (lf 974931))) (node (node (lf 1204243) (lf 1144016569262653498) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 125358553464916) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577716423) (lf 1130512369127571492) (lf 16577716423) (lf 16577716423)) (node (lf 1711434936395595868) (lf 6272631657866327261206) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 120409073868947) (lf 7379517368183718068248) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685090993) (lf 8043699252721969889338) (lf 12685090993) (lf 12685090993)) (node (lf 69825498701915) (lf 1130534361105285182) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277083) (lf 765703203097755686) (lf 3277083) (lf 3277083))) (node (node (lf 125355869642884) (lf 1116994970222805032) (lf 125355869642884) (lf 125355869642884)) (node (lf 127007486173379) (lf 1008918473831350348) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805726941383) (lf 828759097586614280) (lf 135805726941383) (lf 135805726941383)) (node (lf 3277145) (lf 999906875724726340) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 286725) (lf 3473755) (lf 108858631127110) (lf 286725)) (node (lf 88858040197222780681601030) (lf 1026930672914726952) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453701) (lf 1035940071595622476) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720846502) (lf 891813890416492552) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 900803497552822404) (lf 100059182333963) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3288719399) (lf 8043699245025388494892) (lf 3288719399) (lf 3288719399)) (node (lf 1062970472097415308) (lf 1103463281961631756) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 679987) (lf 7010528436916257636364) (lf 679987) (lf 679987))) (node (node (lf 5570256915) (lf 954873077803057163) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651826838) (lf 123159932829786) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122059885166742) (lf 1130525563267301412) (lf 122059885166742) (lf 122059885166742)) (node (lf 2007261) (lf 7453250300183650320406) (lf 2007261) (lf 2007261))) (node (node (lf 8043618172539877081226) (lf 8412616101106624823320) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1597507) (lf 8265096210403906191418) (lf 1597507) (lf 1597507)) (node (lf 12913288357382577569822) (lf 1130534361507938372) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3522845) (lf 855785095410728998) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335431) (lf 3457381) (lf 1335431) (lf 1335431)) (node (lf 57727112241161) (lf 1008926169741606952) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333810761) (lf 9372062998708729348180) (lf 57730333810761) (lf 57730333810761)) (node (lf 61030211084331) (lf 8781541966586139164680) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 112711552868493) (lf 918828891312324652) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226791) (lf 9150611975841031946284) (lf 12819226791) (lf 12819226791)) (node (lf 16040714439) (lf 1130485979774369812) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 855760900383555596) (lf 1728691) (lf 1728691))) (node (node (lf 83572884127876) (lf 1008922874092453972) (lf 83572884127876) (lf 83572884127876)) (node (lf 103916399648923) (lf 136354877866086) (lf 103916399648923) (lf 103916399648923)) (node (lf 12691900403601361141784) (lf 134701315325990) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 140203773386943) (lf 828755800259641370) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1826975) (lf 9150593950447406153752) (lf 1826975) (lf 1826975)) (node (lf 8338874188302428700867) (lf 8412634141893413404744) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843297) (lf 138003608223832) (lf 1843297) (lf 1843297)) (node (lf 3522861) (lf 909828291207708714) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630814725) (lf 3391859) (lf 4630814725) (lf 4630814725)) (node (lf 837765199746654346) (lf 100067101294636) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 58829979607107) (lf 9371981942711529554020) (lf 58829979607107) (lf 58829979607107)) (node (lf 1941733) (lf 7010429357724455305228) (lf 1941733) (lf 1941733))) (node (node (lf 1187975) (lf 15301959780) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 139650191573046) (lf 3959873587) (lf 3959873587)) (node (lf 14698586323) (lf 1130511268676403222) (lf 14698586323) (lf 14698586323)) (node (lf 16712130791) (lf 7453232284685629177876) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159251) (lf 1144037459983581280) (lf 12282159251) (lf 12282159251)) (node (lf 34638576148511) (lf 9150485880549023481910) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245066955) (lf 1130507971886301232) (lf 122610245066955) (lf 122610245066955)) (node (lf 3383707) (lf 6272640672762163413028) (lf 3383707) (lf 3383707))) (node (node (lf 2617548835) (lf 12214255656) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 8412724213885960978504) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007331) (lf 666607517547266056) (lf 15504007331) (lf 15504007331)) (node (lf 3309887) (lf 104465953390654) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1122439) (lf 3441021) (lf 1122439) (lf 1122439)) (node (lf 103915460059301) (lf 8412535047308448284716) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921869) (lf 1130496974085505032) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718383) (lf 828747003226963980) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473613) (lf 900822189384204346) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 139651399532616) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762974726248130400518164) (lf 1130512368456482842) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712106168) (lf 7453376399873705295892) (lf 16712106168) (lf 16712106168))) (node (node (lf 12416393365) (lf 102264782405656) (lf 12416393365) (lf 12416393365)) (node (lf 105015911309487) (lf 1026920777712959542) (lf 105015911309487) (lf 105015911309487)) (node (lf 6241820749) (lf 16845832296) (lf 6241820749) (lf 6241820749)) (node (lf 3326223) (lf 909828290805055524) (lf 3326223) (lf 3326223))) (node (node (lf 55528357437477) (lf 1008906378532012072) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 8265096220299510841420) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 6272640657369000624136) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 882809986475393086) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286731) (lf 3244383) (lf 111057654382666) (lf 286731)) (node (lf 127005875298467) (lf 1144024264971190312) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852103) (lf 8412724220483030745172) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870067985174806694) (lf 101164197412872) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 221195) (lf 112159514787880) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 918828889097732140) (lf 4228243499) (lf 4228243499)) (node (lf 6376005711) (lf 1130493675819008012) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 765688909446594572) (lf 2007267) (lf 2007267))) (node (node (lf 14161191059) (lf 109960491778120) (lf 14161191059) (lf 14161191059)) (node (lf 136901614297241) (lf 136354072559706) (lf 136901614297241) (lf 136901614297241)) (node (lf 1108007568218308758) (lf 1130496976098770982) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1810621) (lf 101165136936982) (lf 1810621) (lf 1810621))) (node (node (lf 1279072873453092876) (lf 8265060162915189489688) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 5570617411) (lf 8486484160886587736122) (lf 5570617411) (lf 5570617411)) (node (lf 15101321423) (lf 1130525565549002822) (lf 15101321423) (lf 15101321423)) (node (lf 3162407) (lf 101166210482214) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3457383) (lf 1335443) (lf 1335443)) (node (lf 57727649128457) (lf 1144034160575987752) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877828) (lf 1035947768177016922) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 58830516477995) (lf 1071931485487497224) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 7527046280383705464964) (lf 1116987274916986924) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215841098488869093392) (lf 1144008871808679980) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53331750395977) (lf 134702523645972) (lf 53331750395977) (lf 53331750395977)) (node (lf 958549) (lf 909804096448970764) (lf 958549) (lf 958549))) (node (node (lf 116558232961156) (lf 1117009264881107028) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911211163) (lf 139654620758136) (lf 105015911211163) (lf 105015911211163)) (node (lf 52233044189211) (lf 138001058709546) (lf 52233044189211) (lf 52233044189211)) (node (lf 1148555359906676926) (lf 765696606027989018) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12819095703) (lf 11543085096) (lf 12819095703) (lf 12819095703)) (node (lf 46734412161093) (lf 8043735289215570313288) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348688) (lf 138003608305758) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3309873) (lf 7453367404769078444074) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 116559775957036) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291233317385788735498) (lf 137997837049864) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676909) (lf 666609716033650700) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302667) (lf 1106026) (lf 1302667) (lf 1302667)) (node (lf 12282388643) (lf 125356808634426) (lf 12282388643) (lf 12282388643)) (node (lf 1728707) (lf 1130525562327777302) (lf 1728707) (lf 1728707)) (node (lf 2089207) (lf 765693306419363860) (lf 2089207) (lf 2089207))) (node (node (lf 13745439023113) (lf 1117019160754192486) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823216672815) (lf 918834386655871030) (lf 69823216672815) (lf 69823216672815)) (node (lf 9224371956933029675162) (lf 138000521166896) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260681) (lf 747687704002871332) (lf 3260681) (lf 3260681))) (node (node (lf 6644129827) (lf 14227767336) (lf 6644129827) (lf 6644129827)) (node (lf 117111478853765) (lf 9371954905720602493000) (lf 117111478853765) (lf 117111478853765)) (node (lf 107598678076773038304280644) (lf 7453160220494521352200) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195205) (lf 107764488208452) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 8264979109117012951084) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551661581) (lf 1130507969201946632) (lf 59928551661581) (lf 59928551661581)) (node (lf 1949932) (lf 7231862344203410636812) (lf 1949932) (lf 1949932))) (node (node (lf 5436219409) (lf 981886982408585274) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091735) (lf 125358016593996) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098999269653364884) (lf 1130525562596212762) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1007707) (lf 909808494495481876) (lf 1007707) (lf 1007707))) (node (node (lf 1269787) (lf 119856968712216) (lf 1269787) (lf 1269787)) (node (lf 140200551833775) (lf 7822320309438543102010) (lf 140200551833775) (lf 140200551833775)) (node (lf 14832853205) (lf 1103492972131467326) (lf 14832853205) (lf 14832853205)) (node (lf 3227927) (lf 855774095059959844) (lf 3227927) (lf 3227927))) (node (node (lf 125905692565667) (lf 900822184887795752) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736542807803314182) (lf 9371900864724097204300) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 57731273252903) (lf 7453232278088559411208) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244369) (lf 104460584615998) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548899) (lf 3342687) (lf 122052770775128) (lf 548899)) (node (lf 1035927981061849222) (lf 1035940071326973992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964745) (lf 9371954912317672259668) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500755017) (lf 7305793433487435923464) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1269899) (lf 123154631229480) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 8412670155297269645356) (lf 7449600047) (lf 7449600047)) (node (lf 7449731147) (lf 1130507969470382092) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 792710507210866700) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 981896878281670732) (lf 12013756563) (lf 12013756563)) (node (lf 34638576115739) (lf 15033253984) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426865737) (lf 1130507971215212582) (lf 66526426865737) (lf 66526426865737)) (node (lf 69826975227967) (lf 6272631660065350516762) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 4228112411) (lf 8043735262827291246616) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 1026922976736215098) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862815) (lf 138002265997386) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309863) (lf 1071957877524906022) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3441003) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 1144037459110920232) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 110514207752328) (lf 1026943867457142880) (lf 110514207752328) (lf 110514207752328)) (node (lf 109412288167125515646877738) (lf 999873891047030792) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 139271) (lf 13422878792) (lf 139271) (lf 139271)) (node (lf 1369121227708629008) (lf 112162400469046) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 12396644407632502292496) (lf 137998642249748) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023543) (lf 828747003763834900) (lf 2023543) (lf 2023543))) (node (node (lf 10256524826167014998022) (lf 1035947770391609434) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9224227824150619963546) (lf 837769593363054646) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 50033349713947) (lf 1103492970789290026) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227907) (lf 909828290133966874) (lf 3227907) (lf 3227907))) (node (node (lf 15100797081) (lf 954857684640038952) (lf 15100797081) (lf 15100797081)) (node (lf 55530505150469) (lf 954873079279550536) (lf 55530505150469) (lf 55530505150469)) (node (lf 1859683) (lf 828739306377019400) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 93465468403754) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074183301) (lf 3473785) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964941) (lf 126455380754476) (lf 59926403964941) (lf 59926403964941)) (node (lf 8043708269824413548682) (lf 138001997799494) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438324303) (lf 8781316788803793485836) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1433735) (lf 900819990360948790) (lf 1433735) (lf 1433735)) (node (lf 837769598262853778) (lf 112163608428616) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1744981) (lf 1130493676758532122) (lf 1744981) (lf 1744981)) (node (lf 2023607) (lf 792714905257377812) (lf 2023607) (lf 2023607))) (node (node (lf 1261056275853246472) (lf 1144050654123114616) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12819325103) (lf 8486457137089800208438) (lf 12819325103) (lf 12819325103)) (node (lf 1810525) (lf 138001461477438) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 7010528450110397169700) (lf 3195149) (lf 3195149))) (node (node (lf 15235063971) (lf 15435874344) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311429) (lf 9371972920119112007752) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307497681061) (lf 7453178234893030866952) (lf 130307497681061) (lf 130307497681061)) (node (lf 3211591) (lf 1071965575314260038) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79790579942186610048679940) (lf 3506559) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6936768500368374268044) (lf 7822320301741961707564) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793849485) (lf 1103492968507588616) (lf 121509793849485) (lf 121509793849485)) (node (lf 1933488) (lf 738667311682322444) (lf 1933488) (lf 1933488))) (node (node (lf 1187977) (lf 1035930178205564986) (lf 1187977) (lf 1187977)) (node (lf 105015642841239) (lf 139651667968076) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967005383) (lf 134702523777060) (lf 14967005383) (lf 14967005383)) (node (lf 2056379) (lf 828747003898052630) (lf 2056379) (lf 2056379))) (node (node (lf 6107389979) (lf 10201415704) (lf 6107389979) (lf 6107389979)) (node (lf 12819308721) (lf 8486403096093294919738) (lf 12819308721) (lf 12819308721)) (node (lf 14832804045) (lf 1130525565012131902) (lf 14832804045) (lf 14832804045)) (node (lf 3490073) (lf 6494019617145101828134) (lf 3490073) (lf 3490073))) (node (node (lf 1026915284114751620) (lf 1026922976333217832) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893181639) (lf 9150566957436944203852) (lf 13893181639) (lf 13893181639)) (node (lf 131407143526599) (lf 7305676339897124077576) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490133) (lf 891820485338775620) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 1035944469373550632) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 9150621005030519259220) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738601) (lf 7453376393276635529224) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5167489029) (lf 819749699509993516) (lf 5167489029) (lf 5167489029)) (node (lf 16040468655) (lf 8412724198492798189612) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 1130525561656688652) (lf 13893198023) (lf 13893198023)) (node (lf 2056403) (lf 101164465651724) (lf 2056403) (lf 2056403))) (node (node (lf 5704458261) (lf 1144026464867303500) (lf 5704458261) (lf 5704458261)) (node (lf 11585104751532957909018) (lf 15301689444) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332287234073) (lf 1130514568285077542) (lf 53332287234073) (lf 53332287234073)) (node (lf 14093884496544902529086) (lf 828753601236353050) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6375858207) (lf 9150539907251877609496) (lf 6375858207) (lf 6375858207)) (node (lf 14161600707) (lf 9372062984415078187066) (lf 14161600707) (lf 14161600707)) (node (lf 140202699612367) (lf 16845045840) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244331) (lf 91266445148198) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630585349) (lf 3309935) (lf 4630585349) (lf 4630585349)) (node (lf 102815948431523) (lf 1144039658134208552) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829174317131) (lf 1117015860944126048) (lf 58829174317131) (lf 58829174317131)) (node (lf 7315742765) (lf 6124985642184786214924) (lf 7315742765) (lf 7315742765))) (node (node (lf 647199) (lf 14228217940) (lf 647199) (lf 647199)) (node (lf 1450157) (lf 125356540198966) (lf 1450157) (lf 1450157)) (node (lf 6107603027) (lf 1130496975025029142) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 7231862348601457147924) (lf 8523800679) (lf 8523800679))) (node (node (lf 100615582834835) (lf 1144034161448697946) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685107373) (lf 8265042165009354391606) (lf 12685107373) (lf 12685107373)) (node (lf 104576584816600607743361050) (lf 1130525563669954602) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3350935) (lf 7453340374375221149722) (lf 3350935) (lf 3350935))) (node (node (lf 1843353) (lf 1035922479140667432) (lf 1843353) (lf 1843353)) (node (lf 117111478853827) (lf 8412697192288196706376) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504023779) (lf 828743704423596040) (lf 15504023779) (lf 15504023779)) (node (lf 3506491) (lf 891809490222497840) (lf 3506491) (lf 3506491)))) (node (node (node (lf 73735) (lf 3219847) (lf 73735) (lf 73735)) (node (lf 11068532857727317475340) (lf 6863008545114027376684) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 981897982089117834) (lf 1130485978969063432) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17114718439) (lf 675616916899020812) (lf 17114718439) (lf 17114718439))) (node (node (lf 1695919) (lf 1008906381418037302) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 125357748158536) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972254741) (lf 1130500273828397082) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693419988264583256) (lf 101165002719252) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10268893321) (lf 1026904284635398168) (lf 10268893321) (lf 10268893321)) (node (lf 12819292319) (lf 8412724203990356328502) (lf 12819292319) (lf 12819292319)) (node (lf 761947) (lf 16845832272) (lf 761947) (lf 761947)) (node (lf 3211535) (lf 828759099465662500) (lf 3211535) (lf 3211535))) (node (node (lf 12013887651) (lf 837769590141796392) (lf 12013887651) (lf 12013887651)) (node (lf 8412634141899923931268) (lf 1117002666804592712) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099008066820260004) (lf 828752500516749320) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3342663) (lf 12348883024) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760605869320014209030) (lf 900803497686532120) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8707709974640019669132) (lf 900814490588217388) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 990904631520952460) (lf 1130525561388253192) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974899) (lf 747674509326467084) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 918844280247222279) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 126458065109076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14966907031) (lf 1130514568150859812) (lf 14966907031) (lf 14966907031)) (node (lf 2056429) (lf 7453223278585886048278) (lf 2056429) (lf 2056429))) (node (node (lf 837756402512576650) (lf 8486340027006813945880) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1548473) (lf 8412634134196832010298) (lf 1548473) (lf 1548473)) (node (lf 69825498701855) (lf 1130512371275055172) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293467) (lf 828759099599880230) (lf 3293467) (lf 3293467))) (node (node (lf 1368103) (lf 918844280247222312) (lf 1368103) (lf 1368103)) (node (lf 15503777987) (lf 8486529206778466173004) (lf 15503777987) (lf 15503777987)) (node (lf 135805726941351) (lf 7305703361494888349704) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342681) (lf 107759119564868) (lf 3342681) (lf 3342681)))))))
set_option maxRecDepth 524288 in
private def p35253 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc06d90cea353068487851a78c2240da876c1a921d946961638349063d468e079913490df21c443790b4a34333743168ceaa33f03dc0af8080a33b31fc630519b895216928bec499092a45f28ccc6f30dee06bc1778372a32f03c4899519583a207ca872c0c9019e43928c9c2ad23231bfc33b518f80d206bc177814aa1a305ac868518d84724436061910d0f391e6e42e879aa31703c404051898dea34e48448d34a30f1ea415a512981320a8c37b8247049a44a28c2c84d0f25460e426874c98f31bd463c908918e945e6031822322f146060308136a2ff1bd424b849b22fb347c8448d1aa28701848a147b790e21eda8bdc6f52112362a8a5c79d22960ac2839c04b20e545e601d8076a2ef1bdc37986a10d2a06941bc830506e545d668f85f11b111d5e42f8756a0770b6487747478d121bf481d88448e431d1c39051738d561d1c85a51719b1613fc6d050fb8d1243ec410516f84721e448b6c85f0f3945ae031915aa2d31d7442e8754a2cf0154057513b84b20ac2899c09522651cfe24b849b1b111cee3ef80c30e7e1d9a399c78f0f2e1ccc39d87490fba44ea8b2c76101851ce6061875d0ec21ccc39c87490fb244ee89d807aa2c7030c1f6876122c321343ec515f80c6019468d515d838a092a8adc1cb041145662f89157871a0fca8aac02f049543b604b90ec8017024412880e70015454e8448d8ea2a301dc0028134a29f0204025804d1955453637f8672a297217c3d55149809602028a2d1450185451e426876ea28b1d8c8378134a287030c3b091418e721dbc09e513f81861d9415987af8e761eba89ec1950332333a89dc00907d9002e14586f5055e43ac3d4800b00c201943998cbf19921e6c84482390c5a332a89cc08f0122337289bc65514ad44d604a90e48ed721743b55133809202aa898c62d0a6a28b2885c061221544be0a68080a25b01dc873c0c321ce1d22895c2a700d60bb4109477d907a1df2890c2d9224144a6143806321d543f687e878ea24f065409a5125854e0c12891c7330ed604da890c2af20fe081a88fc85d0f1d44760338080a237217c3bc51178e061bfc37b827d050202641519116a2330a0488bc1d30495445642e87d4a227123403281992223030c3b087390fb20faa887c0c30ef2443642f875ea217040c884c0c30ec2441e39c876f026d441602980aaa20704240a551018ee220f43ca50ff826a01dc3b590fd90ba1d223b4c85f0ed143ee4388844a1f31bdc0fec09903f9419604d9064a1ef1cec3cb50f590e620d64328834a1e71e5c061873b0ec943b637b86f521d907f6151824683eb07d401081fca1e31bdc37a8183812e060a877c1cb040d43b60888186a1d70abc874c0c30f52439e42e875ca1cb014405550e38dea126424a90e19b2642246ce50df8192032c1b950dd80d60a9c86dc1d10425021e0338086a1b3409c36d50d78046435601981f2a1a71afc38f874790de1d1c430c8610df9434607b8080a19f1bdc37a90cd812e061a865c6ff0cdd40a635c9028a1931a7c34a8403094a1422863c65f0e55431636b830b028a0b3c18147b58d6a0f242bb84ec8e8b1d143da50c383b6077435446df89c61fdc36f87438e862162860c5650b5942fe0a28304a17b05dc0c550b58d7242d285dc6d70dc542e68338034a16f1b0439050b58dd61c82424c6ab0dbd200642486888f071e0c3fac8550fe91e0640088710f011dde3a18776a167015c0fb50b186ee19d23d9c87110011b8e35886e28e831d043d982e6a15f14ec344880510aa2122856c6f7066a0cdc1698244a157429c35450a985860aec07050a7805e00c42e450a583c20a9412250a38546090a850c2a10489427e2bb864d07a611f284ec4bf09860ee400c87cd10ba1cc284dc85310aa206a84cc6b30bba1c2c2765097803e00c41ee509583aa074c83e5093866a41f404c81d305460912133c1d304ce090a848c35b0669423e27f84f70235423603380f90101422e0868126a08b0e7482250898136127c1ce845ea10f0564842c109024d420e5088bed0c3e2fa2840d0811c56104471150819c4a38b420a8e20a0ff1e3c42e87a886731bdc19f8338a0fb1bdc19c507b8de641e61a08710a0ef033406e81c29c4b109c2078e24a0db41b4285507580da1b4c201507380ce03dc0b28082800300240028001091a103c1f5813720e31f6c837c83d0ee141b60d386cf0b4941ae06980d9006941a637e882510aa219a833c1d503ae1aa2283c6d30a0e01b424f8402a0cb128422f506382ce049a830c6c90dc5417e3378677053e417625480e0a0b715d424150598d2e1a8c2845057891612da82ac0f70346057c0e1505381ee019c0b5808090172174405505182b20424094504f8aea121a373c6b10dcd413637986f71739412e03380f90109412625990478faa21743f550458136127c22b450d8a1a1a642834c7f98f214d463f5043834e070c2d98710a0831af429086dea07f14e481ec6fd100240ee4388860a0730a9412350378d561b742e8903590a2208e4328822a0671bf43d2884310d140c62ba8710a05f1bbc2ae84430a7d40b63009018a057156429d50298dba1c7c813c84f204b21c4437502382320602810c6a30d32182c30282a90425407e35586230a3a1b8280ec6ab0d7a1b7a80dc4c9099600d280cc1d90542086a36dc6ab0db5) (ReplayFast.packedGroup 6 0xe346cd434fa436037437980db0cd6179c0d0800b23d244e40c980cf00be106490e921f07e244e40c980dd019e1bd437986f70fb21f6c426883d0ec21dc4061828f19ba34ec0d184b5197e1184081845b027a34e41a783450a6a2e4a90fc05f01ba064c00591e9034244e406d86f30cd6179c90d8419034e34fc14780c30ece47d402f83f0a43b1bd43f787f1109a1f243ec876707da030c1c3838d051e117c69c521ba32206941c18d56a42f460c3f7520f839e0734900c6450e8d47fe379920ea3fb0a3c18c8015002e05e4223823ca37700cc109517787ce1a5434f81a3034e143a39cc05f0e710b8e12782ae85bb0b8c16e8746a2bb42246cc473f8e7e364c2498d9ca2a71d74061400b8346002a89fd13919ba072c3cb50f3892a3652688c413097133d667a8295052e345a67acd2b052635f2663d1531b31330e12682b0994f1c6c29a858693bf0b8416d87468ecb18b45c8400b834e002c0d0819301b6033c02f86f7197232f4667808f13be47f43b28cbf0496074c65d821f194e335414a8cc30f2e03ac07291ff1981330e2f68cd2994f002c0d08cb9034e333c06780dd0dee036c3b28cbf049632f40e98cbb043e47f44ef808f0326017c379866b0bce331c3cb829319851e5e87982088ecb002c0d38ccf23fa32f44ef81a11972023c0c980dd01b6017c379828d194e335433585e719ea08243cb88150eca030c663c0ed1999329e0058cbd034e333c8fe81a11972036c37a86f3194e332c29a862d18661c6c661d1771989329e4ef81a11972023c06e80cf00be1bd4844845b08be3324230803100460e1c1cb85f1198e00fc20683ed0faa1f5c42e885f0f9a1cd41dc801909ae04046538cc302ce04a267ac22719a5277e06d80cf0dee07140e5824b197d002e00581a71a22358c1c18d50801733d400582df02661a8434a8343061246ec89f829300be03ac8ae8d11034e36c404782930dee480469f831913bd48060c980dd01b6033c37a86f70496091c019824d08be43ac24b8d98a2bb037406d86f30cd6179c83f820aa27f0a4c0d080db019e44fc8ae8797102a1d943a881a10326017c6768cf101da123c21580c3000601ea8ddc1a71a2246ea4f0cd2f23ce33e2005ccf5243648040d0921b19c633d409986a10d2a0c2406d81a7242e27846ab81a119c6023c8d981930192036c067805f0dee0e0c8fd80eb050e48746be849d21d609341238d310016093c64b910519f5487614380dd01b61bcc33585e7041241fe83f82b4a437036c0999176908f2194423868893c346cc081819300be27846a3d219040d278606e80db019e1c0437a86ff0dee0a1c1468d471a62092c8f98033192e117c6b984831ae2119c4f052198f2e20543b9813ca42f45dc6bb51bb844e36ba8bec1cb0632093411b513f834e33ba688c57b026646ea67ac1a71a4a45f406d813322ee345c0d08cd9011e064c067805f0dee33d46878247049a0afc68880eb051244fa67ac0db026645dc68b828f034e34948be8cf51a2248561c18d1499eb068466c808f03260324067805f01d644fc1268251049e32448828cf4a36346c466f521380be087c01e8076a247448c3a451b381b6033c37b81c5039646ca686cd4523ce3432908c0dd01b61bcc24984971b1e36c4907c6010cd545f637a917ca41b0a5c6a2520ba3d21bfc33886011a6a35246b6828f01d60ad2904c5e70429481e38d865ca1ff017c8a888150f2e081c009800721fd454602f87510ee64542871c49d21c548168f38d42a40720f43e25201844e35ea8ffd1f3191547f637a84950932332c8448cc8a3f7351c16f8cc08f4720543d151f9853e19aa8f3c1d323cd1f4642687d0a0c7015c83151f78212463a8fac7c90fbd47ce04a86f704ca091a8b4d169018547c6029826923df074c0f951ed8ebe030a8f5c29f0cdd47a604c91cea3cf1bdc04c82630491479615f827ca257074489551e3a3061d628f0c1030269477e18c8236a1b701ac86d51dd812208da8e1c6ab2385476e33090caa3b346a418651d18532092a8e7c6f723a132a643987b990ca1ee2186d191061a32a48e78067009603e48ebc1650101473e63091b1237a1a8434a91cf07060c0a8eac2bf03e5473e1868ca902b204244ec91d519b2087c8e751d5a37a0bc467051d38fe21d6e3e4875aa39f335c8e6c057024d0c368de830d061633828e0c09501ea09b4882430da37a2764670830d165647348e08cf0a39b473c63091cd19c147460ec82a1049547368e69052a39f46f467089d912ee053c65c82f1070633641118cdea39b0474380868d0d3e016c2798977023e2c028e5c29b0425472636e91c78dfa21444328862a38b1a5434f8504a37b2b0c8e291bd0de60d245965149819203548a446df8d5612fc28d855b0dbd1d0e3a187f6a1b70a6c86d51c58dee2b428dec6f715a246f456151c38d721b728dfc239220f441c3cf480390ca200a8ded1bf237a1ba48e187b0a37b0b1c36086e905ce04cc8de90b710e6470e43287b923494706346869d0dfe187c2ef8b1ea37f1bcc59651bd8af646ee34a869f0a1146e6329867090a7215442951b78eca030a8dad0ed19c11fce43287f2a367092c698516f839645bc877515d80c61bdc877820722ba33728d8c37719c146be11e879d10be1eac15a51ab812e1bdc8d551ad83560dca8d5c249048e)) (q (ReplayFast.packedGroup 6 0x363c8ff8d25243a36ba5c2c05f0e2b104c1f641738a5e3684076808f0016017c37b8099239e091c1258d25049a009c0e980e11a0e0b0410f8d51050e05cc87545338a5e36646d080d3019a129c6c7838d08261c546bb8b851a7e14cc8cc913c98ab41fc8774533882614bc6cc80ed02ee023c02f8c55091614ca64dcd99091603b4047805f0fb221343b080c318ab0a141bd8d50970b1bdc6d080ed011e017c8e7824b1a4a07140e98d07043e00f403d874910ba1cc40bac17500311c5629784a71b1e104c06680d3091603b40bb808f00be065c1c88d3f051e14ce061875d0ebe217442f87eb0f3a12d4230844308c6119c11d8d85193e09348b3439180be1bdc8e7824b1a4a074c14983911a0d14be5c282ab0506037c06885350dea14bc9168d711ae6117c1c38c548a5f2e14154829f0506037c068852f0a6614d40cc8177011e017c37a87151936422422d845f08c20e1c1cb92011a4235346c58d81044603ac24c803f081a0b7616e80c2a4030664047805f01da123c62a80c31afe1d7420f911390ba1fac25a4c9b80be1ba462c8d951a96347c076848f0396088c06187970eba1d7c3b0885d10be21343d4879d0f260ac411e82070c7e16f44ef4715970a0a9406b853503321c525c2c00b0e021bd437f9113170a026c64d4b85970a14d46b8837b2321444e5c285350d2a1a7c25384a32402143a5c2c00b0e021bd437f8b850136128c64dc45b08be00a49184b85a2260a3c64d8535033205dc047805f0de648cc6ca80ed091e030c3ae875f0ec2217442f884d0fd61e743ec8793170a19ac2f392111b1247fc68f82df039608325c2cd95091e03b406980d91709444e29a8199011e1bd4889920f0136128c014845e993701a40bb800b0e021bd437f920f051e326c04d84a308b6117c918c0e1072e121c914c0f50ced326e29a8199011e017c3798d9501da123c0618761109a1f643c98c9b0cd6179c9088d8923fe347c6cd921d844e456a908c48f00be104c1f84c9b811e14d46ca80ed0332017c24780c30ec221343ec875f10be1e743ae885d0fd601a40698b85819a129c6c4841319362e1411b5209802a0faa64dc05f038a005c0e583ed2412347a5c2c7010dfe09345c280ab0162015423e4b859b2a123c38086f30dfe1bdc2418c9b01422e142be84b2a41f14d40cc808f222645dc38ac7152311444e37b8d951a72123c04c91cf04960e4c0e281d3222546668cc8d62a40335c415591991ab945de37b8099054a092c01986f50946117a889c05f0de636246ca8d1f19fe129c076848f0526087c33585e70f2d1c5624c8535011e002c38086f50dfe0e4c04d84a308b6117c0198387072e121c38a80f318aa03846bec2a51a750e4e02f86f71a72365404c91cf054a03b41c94d2d8c1619aa62ac08f01da104c88947158dee0a0c14480e1049603d469643938496104c68f81d3052633fc1c8c0c3043e00f416ec761230601ea005c1a105ba03b467682dd01da002c06e80db0dea1bdc0d281a722ee45ec1c8834f07261c546bb8d991b620c643b2471587260e4416e80ed22ee45ec0d286f50de61bdc38a8b911726315438d922898ab002c06d80dd05ba03b48bb834f1b491c560d282dd01da0e4c18c8d728727002c16e80ed23d234ea1c8d17705ba03b48bd8d950a6a0b7407681a71b410d3e8ff8d8a85bb002c0d080dd01b61bd41a782dd19ce42248ff921c85bb0d3c0d0800b23d244e40c980dd01b6017c16e81a3034a069c906921101861d7c3b1885f107a1de43ce87e5102248c48ff86f52462422437486f3246a35f43b3810302f20c6418d8c551aee35c4316844f089a30cc00b8391072615ac38a9201047135f666a920f1af948d669891891a7e329c6a25231999234d46b6920f820646ee18c8178a09b12448bd4767998a332c8fe844e8c571d9c06142dd869e068400591e92272064c06e80db01aa033c02f86f5034606940d3922d241a48ac90880c30ebe1d8c42f883d0ef21e743f287c50c5646ec844923124660c64374855f241e366462c85330e36413416e8352a41f157c18c86e90de61bdc31685350a6e47f45ce823b047a112c62e8717241d48ce6678535199548c66d8853521c146ee8f4922b06321bd46c98d8f0a6a1c6c6c4835308be0b648dd462b8342002c8f4913901b603741a781a5241a064c02f81a72422030c3ae885d0fd6033c37a91ff1b22363c6c5842b0a6a12d43158d88a45f335424b8ccaa41b483414782911ada47fc6be520da3d234c469a91ff2419489e9069226a423037406d86f5245e438c6c7921122b948be8ff8d8f091e362a870c6f521c148b637a8d6d1aee422429a8d70a457462429a8d3ea45318b46b8434f869e432a913cd31052235f2912c71b0b0d488e06e80c9019e1c0437a86ff015602c4011805508be11f2910c71b06a518ae230845a85bb189c31582dca43f053c09b521d801647a40d091a1a3b24684679444f8c5a113a906c28f2419486e24d848d1b490d3e1f39191001647a40d080dd019e01bc380868d0dea1a7437f86f7069e1264249848d1b4234ec6768da31b2a06cc20c845b08be35cc1cb8319086e17746c0848716ea17348e08d02869f037437980db0cd6179c00581a123d244e40c980cf00be1bd490d834f1a86368c1478413018648743b084b5109a11843ec845b07da) (q (ReplayFast.packedGroup 6 0x344614d834f23fe12e42158d9099ab1bd40b986f30016189c2d285a702ea0a3c047819700be030c3b0884d0ede1d7c42f879d0eba21743f583190af632f40e5823d0886314c82b8cbba2e2333262ccd9309fe3352629c197011e44f238bc05f0de619ac2f3907f1b45189e25284a91b25073e0ba828f011e065c02f80c30ec221343ec875f10be1f943ce8779063205cc2bd86e91976073462c838f039e0faa1c7c4131b29073e3ce808f002e0e3c11e855f0c4e40fa0e6c319051e065c04786e90de61bdc29b853123fa18b4225823d11f208ec5ce84610c8a07240e781cd049a1c5c050874718a2314c02980b299771bfc33b8175051e023c0cb805f01861d7442e87eb02e6002c37a86f319760a6c6968d9d095216946ca85a71a2134b60ba828f011e065c02f80c30ec221343ec875f10be1e743bc817323fa110462e4cbb87ce05cc34e86950de632ec6ce84a91a330a7c6964cbb82ea0a3c047819700be030c3b0884d0fb21d7c42f879d0ef205cc8fe844118ba0a7c6d24c5d80be1bcc39f83f30bce19ac6d2473f89523692220c05f088105d60cb8173011e05d421e873f18ba45dc90d904d21c1317621e9189091a34ea39fc6f50942026c22f8397070e00a401990890686017c37b873f239e45dc1258cf50532030c3ae876110ba21343a487d918ba32ec8cc8d1a9977017c1f583f3081a17c468c473f8dea1bcc00584a10b4a169c04d845f072e0e1c22d8461087a46246998cbb081a1f5442e87eb096634ea0bac73f02ea124424b8d9482eb1cfc14b819702e6023c02f80c30ec221343ec876f02ea47a469c8cc11a4734d427f8cbf020604dc0a98d3c998347a41c68cbb80be34ec220c41307d505d639f8297032e05cc6be8175088205cc0cb8297011e017c0618761109a1dbc65d8cbd80be346c27f8cbd020604dc0a98d229977026414b805f01861d84426876f0eba21743d483430dee36bc06b919909fe33041118cbb1986092265dc761109a1e4c3ae885d0e92017c01981c503a6082410385e705be432465d84051aa9330602f91fb1a9e33040a9813aa33302643b0884d0f261d7442e87a90e920a5c005805f0dee35241119199049a092401781c503a6081c67e82d905be484c664814d0295466614b82b09b5f026400587030dfe1bdc123824b049a009c0e982811b5e12948b3c0f301c136be3ae885d0f520a5c6a482230561110614b808f032e017c0618761109a1e4c3ec83e70882347c8ba8d4b0446082400b83f28883023c02f80c30ec221343ec838d08820fac2098d2088830e3402f80c30ec221343ec8dae82eb0264047805f018605cc00586f70532479c82382470496093401381c502ea45642208d88a2b31294647c0fb01c111063af885f0e6a1d7442e8755011e017c67e8c99007a11020bac08f00be030c3af885f0e6a323c01e91591a3e0e340ba515980be17c410f8796991f1d7c42f8735011e017c67f8c8f071a00e40ba4d7d852e023c0cb805f01861d8442687d91a72343c6be8d3509fe459a6bec05f22b11cfe0b98d7d06861a8434a86f71a8a367404c91cf1a56466439f844509fe0c2466a82df02ee2cda8cccd450132473c695834319ea065c047805f01861d8442687d92332364c27f913d19a946661c69199082636928ccc05f07d534363b0884d0f261d7442e87491a8a02648e78d2b068633d4005805f0dee343414c821f038e484c1258207029a009c01782d905be052c66a4d7d832e023c00586f50de612a42d285a7233247a415491ff1a6a48046be8d430faa106442e87eb097234ea907c2df21fd48068f98d890916362a8f9c493091a36528ccc00b229a46428b3d13d197d35f637984a900be0e4c1c683f307d6179c2098d7d0cd5453637984a9032e023c34e8695053e19ac305806d09fe03ec07080991a72343c69d8cbf0526122c89ec10313bf0b7c8a147c5a27a023c0cb8319229a1bd484491671b62363c24d829100be030c3ae885d0ec221343ec919900d61d8c41e87c50ebe217c3ce87eb053636844ef8b850bce085410c81c505b208f432a835293bf026c37a838713bd46666d88d8f0936017c69285f107e1459e37a90891b1e104c6d0513d81da36825ccc60f0be22e62823c29923e536be2f883f2888314bc22081749b0b35cc6aec3771abd355601e807a9aa317c46904d0781d603b46b9837b1a99326e1bb8d5898bb017c6958d931aaa361c111803f081a01ea4efc45d08c212d2297c0390145094e1c18d5c82e7432c37a852f02e6026c84484a308b6117c6c78461070e0e5c6c2803f081a094c6d04533a3061e7a129c08f00be03b4246825305060a7c15482ab1aa234946bb8223032e0b72129c48d01da1bcc33585e7096a411c5c241738a5e3664298853718ba05dc047805f0dd23684076848b02e60a0c14f82a905560a946a88d251aee34fc11181cb032e030c3af876110be21343ce879321d608f487782530c5e277a0b9c52f1b32368424580ed0016017c37986f70a6605cc69f8c9b017a065c89e8d7706e60dec16c82fb1aa2349462ac22318a9326e379866b0bce14bc6cc848b01da023c02f8d071aee326c38a8d8f23fe34946d7828d039641fe11387968e2b122c02f838d0e29341e379866b0bce122c076808f00be0a3c061875f0ec2217c42687790f3a1f643c991fd170a) (ReplayFast.packedGroup 6 0xe0c6b34d7f80be030c3ae885d0e9201ec00387969a17065c047805f0012342c694842b1a1e35fc14780c29b4f1bdc04c82471b3b0b040704d7f8016017c3ae885d0e921fac03c84b9029a169c6a5c0fb0385342e00b8197011e017c14980c30f2e1d7c113821f10be366c68587790f3a47f4902439187260e446b684a7219533f638d8d98994b1c0437a86f30dfe327c38d8583095e11245fc9189208e120a64fcd991a7e11248238467193d0e461c9805f00e6352c244808f032e33d40618ca519fa1d8c41e88111afe0e4421481970912361e9128da6994b1d7c42f879d0ef2065c04790e11a1a47f46524d7f832e122469292251a550e464f08390994b1d7c42f87e5091203340698073011e4384224846108c6119c6c38ca500aa02b21c8c6f521121d8c41e88110ebe217c3f280730dee0e44686831907ee2dc21c8c1970912037c0698073011e48941c88d99089e34fa4f0c75f10be1de43ae885d0e92065c039808f00be002400a807b02f2087c18c838313c133f603986f50de61bdc6c78d1b1b261c6c5c983191a6a479c67e821f145d352e0cb848901be034c04786f70946129c6c48d1b0526030c3ae875f10ba217c3aa87790f3a1f946488449001247f4683cd35208e091c64c824d0145324614980cd01a6023c230846308ce35fc64c904700aa34d48be80ae8fbf065c047805f001247f403d8d35043e479c67e4393811e017c1f3848d08260e4c0e68cf5192235dc0cc87de99230f9c1c981cd19ea104c246808f00be065c3efc0c30ec221343ec875b87ce0fac1f88387071a35548ba8d9c87270e4c6bb8d170332432c2468073011e017c2518d71071a1d6c38a85ef1af51d6e3eb87d910be21343f287610892030c233828d0957325c8238d30872712341f3808f00be065c1c98cf50956030c3b0884d0fb21d7442e87eb0e9203340698413091a002c02f86f507d60e1c004845d00f211840a684b30b4e070a1c9c4a3032e037c0698413091a023c02f86f70e62030c14782930726343c1c69047048e0fac648824d0fbe119c3ad852e8e63017c3af876110be21343bc87d907d605ce0cb8073011e00541c6817906320e4a039c0731a0e46440b980731b0905ce03987311a9605cc64dd0cb0dfe34446b68c9b0ced05ce0b990ca9b3f35b427f8cc51aea040c0ca8153221105ce0b980730e6246446cbc6f50de6002c38086ff039a0a7c036908922b219ac04a83fb06f6325c2418d7b1ae2119c21589029a97352c8c84d8381861d743b0885d109a1d243ec807900120faa6c0c387071a35546ca4d4f8552353a6a5c0731a9636126afc2fb06e5352e6a5829b00161bd40b986f30e6216942d3805f0826432c6a7c48d0de619ac2f38d4e9aa3126c1f3805f1aa20e1c1c68d5522ea0e3c1f84d558dea117e04d845e9aa3126c02f8d5107e5353e3ea83f09a970f9c3988d49839a432a3eac7d510ba34b63f584b89a33104c02f838d07d5335637b8d3917330afc123473182e605d625490ca80e705cc005817501c603ac07280ed1a9a110418c8c9d012a01cc0e784bb22f6073c1a1857b0d421a5437b8d8b1b2a45c465d8d2100da0c2416f8cd5166e18b46d241cf894a362a039c17501ca03b464e809501d63534220831901c6002c03786f50d3a1a5437b83e700e612ec0e681cf1b4a183c22d8d2108ea17c4696843516ed12ee035829b01c101ce0b984a100e5073e1f381cd1b2a369431681ce888332748238d3a839b1a7434a86f31a3101ce0ba80ed01ca03ac05d817300be1cfc6ca8d4d193a0e348238d3b063218b40e6885f0fae0fac37b807313f507363bc879d0fca07320e7c3e70d3a1a5437b8b991a4105d60b9800b0dea1bcc0e784a10b4a11040ba84bb088a464225dc09b0dea05cc250845f072e42246bf86f3001616942d3802908b6118468d873119aa35248bd8223007e017c20f807b0e9a21343f784ba8e631bd4844843d21c212446c5417588821bd40b986f30016073c25085a502ea1bfc24d848d1b4a1cc422286768e63026c37a84a108be0e5c1c380310052002c66a87309a5b105c2068d828e630a3c047800b00be34846a68d810396088c01f840d00f61d2442e87310f1e0064877810102060b6465a8ccd029605746af44418dea05cc379800b039e12842d285a70136117c1cb838708b611848448175051e065c047805f01861d743b0885d109a1fac3ec84411afe45ec59cc41f0965111604d86f508be0e5c014845b0dfe0a6c07080f5209d110602f844107d610346c041cf82ea0c640cb8173011e017c0e7848923e611146c4806d09fe332c6cb810302a604dc3b8883d0f422ce46888d9d09223652688c2a923fd2ce66658489051e0d0c00586a10d2a1bcc37b8d1f0612072c16f823d11aa2ce487f86570446367466a8d4a888b05cc0ba81cf23e60c6424584450dea1bcc00584890b4a15ec37b81bf130232ec0a98d9e99ab1a7434a86f3053e19ac8ac860a839f05d4147819702e6023c02f80c30ebe1d8442f884d0ef21e743f2876f039e33540e68d8909fe332c081813702a6365a66ac1cf02ea0a3c047819700be030c3b0884d0ede1d7442e87eb0f520d0c0b9862718b2344465e8cd518a6362427f8cca9a231bd4379800b0b4a169c15491ff0cd634446a48d91045e482a62cc05f18b2040c09b81531b59)))) (q (q (ReplayFast.packedGroup 6 0x217c3f281730c5205d48f48073011e24f43e284a10e7e113c6ca4629895236822c1c17302ea47a4039805f0b06489c6b9808f00be030c0b9862780e61bd437986f70e620c645c9871b1b49160e04786f50dd21bcc37b84a31b2a35cc62d8d3b071a0a3c18c80c317222e4c3af86290c5e1c6442f87790fca189c0bc417382ea0a6c035807300161bd437b858302e603ec070817111e105ce2c1817502e60d0c64d817302ea160c61790cb06ee2d6c6b14c2f82e60f9c0ba800b0de60a6c37b837305f61a5434f857b0a1d2e1614d91e900d601cc00586f50de61bdc3b285a518b211145c28319172223c431691591b112e1602f8d228ecb1bd437b8d8f1a7e36c484483190eca36620b9c1732196160c0ba829b23d201ac039800b0dea1bdc6888d6d1a6a0c644788c8e96bb1d8442687d90ebe217c3f2877902ea47a4039808f0016017c37a86f30f8a169422283eb0f1200548dd47c580e6023c6d88d3f0f8a113c6cc4b5b8826002c02f86f50de616942d38d4e82e7432c2c18175053601ac039800b0e021bd437f817301f6038404a809b192e120c6b8834b88ce245a0b9c1750536160c379866b0bce01ac039808f0016017c37a86f701f6038404d88f1127e05cc1a580c28b07160c1bb8b5b2196129c6ac4b5b96b6432a227c38d089d2d6e34f858302ea002c379829b0dee0dcc17d869507ce12a428745838b06432a49ed1e91a7e12843c4c761109a1f648f48cc11a711cc63b1883d102201cc9128d0c8b0705d48f48073011e017c37a86e90de61bdc25484a3094e1c5c2c18d6d18ae34d46c78d8906320a3c5c88b93018618a431787190ebe217c3bc879d0fca05e48fe86278c4e112238bc197033235da2c1c08f00be1c5c06185830e620a3c6ab473182ea47a42c18d2e8e2f160c25184130e62355a2c1c4a7095205d414d806b0d2a1a7c330821905e2143a0b9c761109a1f643af885f0ef21c545c281731ae105d61bd817487270a34877417582ea35cc0ba807300161bd435086950de60e4c24487170b061e246c5908909fe0c249178da522fe0b7c5ae865716b51e2624d8da48e2f122437a871721c636c424d849722ba24f238bc4890dea073484490f31b410e4e0cb817500e6023c005805f07261c5c2c18cf501861d8442687d90ede36946a88cbd072605d438b8197011e017c00580730b0633d40618761109a1f646d28d510af6314c65d471780e61bd434e86950dee034c06f84a50952128439f81cf1a42365430785f1185e18b45cc8d7c8727065c047805f02ea0e4c38b8cf501861d8c41e88111b4a36840cb807324491c5e00581cd053e01b46d38d211a760a4c0e587168727065c0ba8073011e017c37a86f30dee034c06f839319ea030c3ae885d0f1236846908da50e362e4c18c8d3b0882479c12582470072340c0e2824d043e07a23eacb9302f21124314862f0e32189e2b58107020a1d1a1c9c19702ea023c02f84a3094e36546908d8b071a0a4c0618761109a1f641f983918bde368a0bac391072605d4244848d0922122c6cb90e082eb0e4c1c8808f0016017c37a86f302ea16946cb85a719ea367c20987d50c4d1d9e3eb875590be1f921c9c39100e6002c1c98489091a1244245858321c10e4e0cb839100e6023c005805f0dea0e4c2c18cf501861d7c3b0885f109a1de43ce87e50fb21dbc313875518b232f4036908909fe314c3b38d7d01f61f7e04c829901c11d5637a86f3001601cc2c1808f032e017c0618761109a1f64313875f10be1f943ce87790eba21743f587490b4a169c68d8d931b1a10a425984610eaa36243adc09b08b51d56039808f0fbe119c2278c99208e34d2313c05f08261d6a2c1c6f50dee073414f806d211245648a6844d863223c21c9c1970722023c02f84a50952128467a80c30ec221343ec83931a36346468f4393811e065c02f80c30ebe217c3f2879d0eba21743aa84a1094a037c06980730dee0e4c20986271b12324422684490c5a00246834393811e065c02f80c30ebe217c3f2879d0ef21d7442e87490952129425080730726362464887df08910e4e047819700be030c3b0884d0fb21d7c42f877900e60e4c18c920902f10e4e047819700be030c3b0884d0fb234346be85f123ce1ce438a821f19fd0e460478393072227842c18d771a2e35b40cc806d2196002c379829f0cd6369c2f38d7b1a6210ac1468d6693c31bd4247848b198d160e1c8839300e6002c37a86f30dee328c67a893d00da160c6928d2b0e362e4c49f83191a1e0a6464745838dea4224047819700be030c3af885f0fca01cc37986f70b0610a44f08c9f06322e4c67e8dac993f1d8c41e88110ebe217c3f2819700e6023c6528d0c93c3023c0cb805f01861d8c41e88110ebe217c3bc8073002a05e418c8d871a19160e37a90890ebe217c3f28073011e1bcc37b89e10b060c645c98c9f19fb113c67e4c9f870635a22c1c6f5211201b43b1883d10221d7c42f87e5032e01cc047800b1a1a327c38d85830b52342c69e493d8dea1bcc37b8d8f1b261c6c5c9893d063234d4685c2991b4d328e039800b0dea1bcc37b81cd053e19ac03690890bce369c6858ca31a52343c215831907f62dc2651c19700e6023c005805f0dea1bdc14980c30ebe217c3f28d670856366c6a1844908ce0c6465188f101ea03826b3cd7f044e) (ReplayFast.packedGroup 6 0x11060ad808082e713fc69a838d02e60fca1c8cca71a6104d60058c6701f201a4379829f02be04d40e6866b01c200741a6c3fb010504d669c8d3b0916343c031800b18ce02f489c84a9094e04d4061823781d2324c0e7c049231504d669c8d35071a337469f85350916002c63391390ebe217c3f2844908c6119c6998c93009e462a05ec0bd051e0a3468b40bd8f1234c2039c2370026072c0bc8d1f0a6a3492005c391026a18a41c884410722113c22d80b9017a04d4039800b00be1bcc37b8cd919be088c0e7809921f20a8c125824d06e6071489041cf80e6116c05c80bd026a002c37986f7069a073c66e46278952073222dc00b21e2002c09a86270722116c220c44f00e6336466f82870882432a22dc00b21e204d422d86298016189e37986f7054e0dcc176807319c1116e3b2800b08b643c409a807319b20a1c8d8445b8722113c0398cdf19d6336422d848b19d9116e111807319d6024c09a800b00be1bcc37b80c322521d841a68cdd109a0aac3c9903b06e5113e09a807300161a8434a86f30dee0a741b98377236a0c12220c6f5211201cc005805f094645dc6aa8031072e433c6728cdf19ce336466e803f081a03ac111807b0e9221743c7844122b504d609a9190888f0e348884391801643c21a6c073234104d609a90ca82e735142f88d0e826b01cc005839100e6002c2238135069a01cc0c38173026a189a0c3c7010dea1bfc04b809501363234241834b19d505ce035800b215104d603986950d3e12a4253813502e6113c676413580e612a42c184a7091203640698765053e002c02f86f50dee18a46738091051e43b40c380c3199203f40858761196221340a7876f026a1cd416f8d1a82e701cc25484a709461a5434f817319d6113e876850e82e7116c8f480730952160c24480d901a61d9414f800b00be1bd437b844f21da061c01780fd021608542f3871502e61f6c147883d197e32b43b8921e889f116c8f480730952160c24480cd01a61d9466e828f089e1184231846719ca323402a82bf015d116e03984a90b06128c24480d30eca0a7c00586f50dee116c68f873119d60a4c048873e88b701cc25485830912034c14f800b0dea1bdc22d8187005e092c3ae828f0f130a4c687475d871a024c209876500be444222dc0730952160c244876519b20a4c0b984418bde33c21a6c07300160d341c8d0f119c50d36039800b088e1d941c880730016116c1a68d1121e2339a1a6c6f3053e1d941c8866b0bce1104147823100e6476402f87010dea1bfc37b81cd21121d7404b809519b233ac67884830916110c11388e9123e0d3489f475d8eca0e44313c1cd00da0a7c0058c8e88b71bcc14f8765072219ac2f38441051e0244039805f0dea0f9c2468413039a2d6c2c180c30c4e1d743b0885d109a1fac3ec9211096a33bc6cc8461012e116a3b2c073001603b4223d0f119d90e4603984a90b06129c251848901b2034c220828f0122002c02f86f50dee030c3b0884d0ede0e4439a844719da43b40c38ccd01fa042c90f8cb48e6b01cc005805f0dea1bdc67390ed030e332401780fd021632c40a7813505b2472a223c0730016017c37a86f70c4e33ac8768187199603f4085921f19650e462208091051e01cc25485830912017c061875f10be1cd425384a301a6111c3b28d2107223652223c09100e64764005805f0dea1bdc6738d1b1b12061c0e5844701fa042c00c803b19611d9603984a90b06128c24480d300161bd437b862719d6347c39fd0ed030e332c07e89de888301cc005844123d243c466e473ba22a1d22220c441053e01cc00586f30e760734335806d07ce179c6d391891a7633746878d430126122c04b8293085645642c18d668e77110414f807301a6128c25484a70e7618a4398858305260e42220c0e501da11021c8c0930912017c0618761109a1f64313839122ad18a6039800b0dea1bdc67386291a691cee039800b0dea1bdc66c86291a1d1cc6039800b0dea1bdc6758d390c5345540c3462780e64764221844e8b07066c0cf8ccf21da33ba227c0930826017c1c7c0c322261d720b9c05f01261cec38a407382e603ac0768d4d06f6002c039817301d60394076844f0dea1a7434a86f30dee35346b98da508820c643138b911726368431686551b2a2e3c84484a1071e183a227c17301da039407580e300e6002c37a86f71a9a35cc64e8441053e0c6404a88ef01c2111625484a723890d3e22786f50dee34841c88661171d073e155837305b2017c62a417586320b7c59a4173a322002c0ba829b02e612240e7834f039e12242498499071f1bd43798da11b2a11142d241cf89121bd4379848d0922122c4f090e10b4a34442228d8882e705cc0e781971b09073e1bd81ce869f0d3c86541cf871e05cc0ba829b23d201cc047805f039e0d3c90680c30ec221343b78d73170a34ec3138da4839f073c2278d3b0b0635cc3b286278dea1bcc37b83190e362e4a2c1cda5089f129c6c5438f82e635740b98175053647a4039808f0016017c37a86f30b0618a491380c30ebe1d8442f884d0fca1f646b9862716ba1f142d284450f120e3c1c6844f18b9189e047805f02ea47a414d81730b0618a49138627018518a602f86f30cd634ec2f38d731b02368c147841922c5160e0b9817523d2023c02f85830c52489c0618d730ebe)) (q (ReplayFast.packedGroup 6 0x160c09b8f991f7a3cfc7d68e131e220a1c111808f039603ac39f814f1dc203cc313473f820606540e5808f050e018c38b8ee101e644d412691be8e2f040c0ca80eb00c6448c8bc4627a26a093431741378b06189c7c08f7b1bde3c847818319032e040c02f828901e61c643cf884d0ede1c5c09b47198122025411e823b039209348828f4c8e2f054c7ce46278b060a4c31382df1df23c246e78f07011e088c0758319039646ba314c051024d189e14980630c4e375c7988f2b1df203ac11180910396066c87790ff0f26053c4268eb90f3e468c12682388b071c5c31485831f023dec6f78f211cfa0a24048831901d6094411d879d10be1eac14482b28b070b7c2c18ef88c531c5c3148717011e065c3138f811ef637bc7818e7d05120c6402f810304a21c6411d4627832e023c03182930c4e3e84784831903961cd60818731847a1c668a0879e8c4f0a4c0318197011e189c18c81cb047a1e7c426876f0f2643bc1118dcf020604f2313c293032e3c1c6fc822301d6189a38bcf991f7a3cfc7d68e131d4a0a1c04786e98396088c075868d84a218be8a582388c533c846eb8f311cd23cac031829304460234128916e8c4f43fc0a98fb28b07023c14982df1e12373c7838e5d044603ac18c81cb04a2452c11e4537902a1f1a298c70f070912c61498197063243bc1a98793109a1f0a255cfb90446382222dc37b004d113e026908c8883012c220444d869a0ddc013444580620f8a1c8c6f723a10d360058c6c804f46a4013408180d6068c178814a804f4644013834d01f60a6c03586a10d2a02041c1839081030e0c07d829b00d61a8434a919f01020c0c0da91cb043200b48ed84ba8723008400e91cb042a0c0c8ed834f834603821a6c00b070631b21a5c1d103f107de0e881f684a70fec2854237a21a08f20e7c09920710736033804d0109061e29b85310e8d05d604c87030dfe1bdc88c8246826b012482941078ec6030a013c027232102f6026905280e7093489940278dee009c06780db032601cc6718ceb19b2024c0318293017a468467991e7208e091c24b8cd7191a0934020810702e603a4676410788ce33b205eccd90526018c67580930326037406d80cf0de61bdc3358cf119da179c245810723ce411c1258cd7191a071411080bc820f33ac676848b01b60374379866b0bce33c40e6809319b2002c6308193026a03a40838c8c826b33740e5829300c6002c630913f018608843b08ce119ae2134026908d0f26058c10682df197102f6074879680e7432c09a8d171ae2002c6378073004e032406d80d5019e1c04346869d0dfe1bdc6b98d7b017a08c48f39047049612ac67d85df090600842338221010a285421885cd1ad502f605e8135004e036c06e86f30cd6179c6bd8d731a2e35c40058c6f00e605d464b81078092032406a80cf0e021bfc0834175891646cc031800b18de023c0c980c901aa03a43cb82210312355c0b5914e826b432c013819301ba036c06786f30cd6179c0ba8d1f0346332c66a82df02060a4c03181cb026905d601380db019e1bdc5cc8027034e05d2083c107015905d63508695039e0c2403983e7004e05d415f922282eb1c0437f8175090608dc18c818705be485211bc6f51a76343c649922b08ce0b7c5a541cf8346009a0c3c6f50dee2cdc59a8443166501ce01380dd1a91009e8658073088a1bdc04c82990496009c6d341758dfe1c0424186f50de61bdc9198ccd1916119c5be8bf906922d2a0b9d169014501ce03990cb02ea338c0cd858302e632e20bac197032a1c5c662817389fe189a09ad219041901ce03990ca820f11f4218808480e71a8434a80730612002c38086ff053e05cc1868ce319d6318466c8cb919da019c07c82df020e129c0708095026a061a0b9c29f00e61c0437986ff02e6041c03683e7094e19ac0ba9159012a0fec24181cf1ae235cc6bd8c971aea119c2138902839f1bd437b831911e223e4474844304a505d614f86a10d2a0c2438086f50dfe05d407c80e1012a120c0e78d71245a35cc1a58c96839f1bd437b831911aa23c447c88e92466110c16f8d1e82eb1a8434a830900161bd437b8c6518be31bc8ce817482e70a7c35086950612002c38086f50dfe319c6988d391a1e32fc03380f905be041c25380e1012a238c46e81358906110c46c41078d2a1a7c313850e80e7432c09a806900161bcc14f80fb00e6073433580e109fe00740b9810718c105ce07d806902be0d32083c00b0dea1bdc8ce844d18dd01ce034800b0d421a540398c6102be0e0c1808105820e052a039c4a904a601cc1c18d6280e7129c8af8489026a02f489c853500e6217c3af87d7101a030c08285810b4e4152083c01f233d041629a84a722be12240058c7b18ea0e340b9858080e714d4253848900d21f9411b815f00e635cc6b6838d0892119c0e78c9680e7122425482370fca1e743bc853501f61bd437486f30dee0c648fe834f00e62e4c5c881790892093431f87190c5e041c082856b08ce44cc6288746846f1f943ce87790a6a002c37a86e90de61bdc6328c6f189e072c18c91fd0faa08f20b9c4b107d504d603480bd2272002c6338d391a1e018c09a8d45092e057c0b98237018505ce69c8d45092e343c03187610ec6213441e87d910220e440b98d3e872334e46a284970722337211bc2371a75) (q (ReplayFast.packedGroup 6 0x217602b81f290ab1bac85b484d88523892421c6f7212121060058c7e80f7017c03d407780be01da03ec05f00f901e602f807880ff017c03f46358dda18d231bc6ed0c6d18ce37686328c631bb4318453d8dde14f229cc6ef0a71174e35685d2840f018c10340a3811a028a11cc091047105e6047817887df01941f743ed80ca0fb2225c09308950fae03283ea87e701941f943f180ca0fc2106c0630419082603182088417018c105413d80c204f209cc061027104ee030813a8893024c22444e78d5e139a272c6af09c9138e35784e2847b024411e46dd8d561b7238ec6eb0e390c76378831c8a7f1bbc29f453b8dde14ea41fc6ef20550c863788320863f1bc418f46e18d561b82270c6af09c11c7e375871e8477024411d45d58d5a17522e7c6ad0b9d174635685d0907b1ac4830444180d21102040c1610101200642a8800905b215441647e190aa1f82412c8551049207e43288628ff721343fd478d909a1e323f1c85d22a51f2e42e87e28f831f2c3e047a78f961e9a3c3c7cb0f0d207640f881c9013207c40447f7903e1fda3f4c81f0fd11e1640f87849073210c41c482f908620ba3f3c8430fcd209e42188268e7b21c439e483390e220ca415c87110551f263e4884090631f2441848178f92205a3ffc7c90ffd1fc63e487f0902b205441f4811907a20423fec83d0ff91f3e42f87ce8f17217c3c546fd90da1bf2433c86b0df9218e43186fc909721a437e484590ce1bf2344c84b0d111cf6422868880331cf400c4c578632065c14783508727018c1c94c55820601848934c5181e2012488e4c4f80d6472a617c067233d2fe637990c6973302648524b93813242825c7c09921452e1602b908a84cf026413344578136115a059c095016502be04a80ae8bbf1acc2ef4b7d80d640b2109c06b0425116604d845888bb026c22e421b80d6086a10bc06b042d08560358214843301ac10c424b8132092a121c0990485091604c8244848f0264123424981320922397c6f30e5d1cae379872a866b1bdc19a47298de61ca2396c6f30e5913be35a84ee8a9f1bd42a745518dea15422a9c6f50aa5153637a854c880701b4201414b80d2052a041c067010502260338088815b025405640ab812a02aa058c0950161177635985dc8bcb1acc2f245e18d6617822f1c6b30bc513d635a84f489e31ad427844ed8d6a13b2279c6b509e5021603380848dcb1ac4372433b8dee0cea19bc6f7066d0cce37b833296bb025c8114181812e06020bfc09702fd061604b81848aab1bd42aa4b5b887a116a1c8c09907212d2e0058c78966f05748fb4b358d8e1b8a599c04d2095277e03590188fcb002c63e47d5801631d23cec00b18e11e4e0058c688f13002c633476f801631923b1c00b18c51d7e0058c608e9b002c63741378016320a061c13701863cfc49e8ee10e9a0624752474d8e9a05847e2474d834635bc3ea473780d201248cf40c3826e1d8c3c480c31e623a4c3b78fb90dd301a40d181610295030e0618f2b1d1224f40c48ecc87d309340f940c3851202440618f211bae1ba473440c3812224f40d1828900d20c644ef81cb047a1e7c42680c3029605340b087e481870a240488319039608f43ce885f0ebe1e7c42687930e9a1cdc0318197006203f44f080eb0446030c8ad84890bce2ccc0c4803b003201ec1f4840508063aaa599c5e70912393401c801900f60fa420284031dcd27866e181891b75277e73e81891d8d24f60d1806902b2440a3c4c1370f123cc47d08fb900d2068c0b0814b0226203619d87c28f1304dc3c4880d11df05847d3480d834634dc3eac0690296007c3e347a590861e923c4c09105121d8c09b878903961f540a6816102b21f94426879f047a0c6479b47e58e9a382476d87d981d645e23eac1a300d2052c00f811306761f0c0d18ce90f8f03cc04a80ad01561e3c32887c5868209e23e1c31915a11e263b181371bde3c843c481611f191e260d180690296007c68e878904521f0a3c4c01f01d63474079878903921f0e7a6878f81e6025405680ab0386194413990308f13007c18c80910512025411e879d10be02ac3d58cc28ef301a40d1815f02951dbe08481891da51d8e08281368ebb094474e410580d2068c0af81048b0709441278e70826f04dc2c18f991f7a3cfc3988fac80e703c403947318e623a943ae8f6d009a414c7e2475d850e023c0e5825104721e7442f87ab01ce1dba398c067009243447e24627849a468a2c1c5831e623e047d08f09011e065c18c810300c60a4c0e582df0e61160e14485830c4e1d8c7958f07032e040c16f87711eb201343ae477180c6071c10e8d468ec70a2404881cb0ec63be472e8319047a1e7442f87ab1e16094407380bd1dfe1dbe10e82ae8ec7072c04882890e6a39a4073825104721e7442f87ab05651cfe16f81cb0122018c14487351cd2094411c879f109a1e4c877821d0e7e013478d473585be066c0e5809100c60a2418c87348c4f019c7908e7d03123b1c07b804b23ad160e2c186270ec51d96328847c8ec701243aed0531f4d189e313875c8ec301240788067225d1d76024873f80ce434479b4627839602441448319047a1e7c426876f009203c4033912f0c4e04d47854627832e018c16f91e08b073c8402480f100ce44bc781810300c2065c7bd831901e20a248838718826f) (ReplayFast.packedGroup 6 0x7ca662c70d0e1e11f2661c5710aa533062fa882f0d1132fe02a80ac997b0c641a94cbb8eb6117c1cb904e99730fb439d807a90d701844359071027932d635981f8996700fc075822f084a01ea658c73b00f132b62b685750302007c0564ca7809202b2652c1110ef1328e0128180993f13342a64c9d835204440bf4c9b8a922d7264cc6cf0e55325e266856d0b121532645c10b18d306840bf47c381d2010c23680a28017002c3e18c8a8bfb17dc2fe86a88f87002c634800b06f60e0c7e28381066e1f0a62bc2df18ad0e862c885b4873f0e841cf86a8992747d41f5423781220a3c18c8236992315d423e4c8da1fa0822645c3831f4d320e1c0871098ff13142764c7d8cca1ca263dc0f5226931e603481af01c131de1be871098eb1b3c2c8872c98e310a403c87530fe212e2637c1b1029531b607c8037809600da634c3831e6d319e2ac884498cb058c227434f80d20d3a3ecc35901c11f1e0d9878e8187072411c80c303d51ea626287b48f2b0e241f5400b8f2a002c7dc47a180b60f72005c79500163e9a3cdc2870bda19623c7c2ab20b9002e3ca800b1e6d09d63a4876b0eb909ce13a82730e211d863db88608d1b0e541ee40738e1a19da01bc1692239002e3d0803700160de41128fda80171e840e58073006e1a340058c648d1b03ac14280910d191c5e183807e80ef15dc388400b80e61e8401b807706f205340d280eb0016356c3d487c71ecd07ee83381fa8c5f43f41c94533894e04d61ca840280ef03ac09a91a3049a01da09ac5330c5e04d402980f303960a1476d87170fb118be09a805302ce03cc0e582850c5e1c5e3a4879b18d208e2317c0eb0fb201fc77784291dd904d609a8f67026a059c0b08ec10e2e3bfa299c1a506f214cc029800b1ab61e3a299c3791ece04d60758285049e14ca039c7a1006e01cc3b08c6d0396024409a862f1b7504d60a680f7026a1e7e026911c8e6b1cd43cf476180e600dc3b08c6698db039c632c3791d3901ce632807298d309340554c6786f23822632c03701de0de47ec45838d9e1ca2039c7a100e6160a317c2510c5d316e0d789e18212052a2c1c1cb050a160c6dd825104721e7c8a39185040e0b644f0893d1b9e1d760ca81032301160e09a80bd039602443ae862e84f70aac25380e0826b072c2c1813484ef09ec386827680e71e8403981cb0122468c126862e8f53072c142824f0f5101ce3d0807318b5318e8c287ee98b703cc631824d049e316c6f04c63839604d614287a880e701cc09a4c61a0d2174a09ac7a103960a1411c879f228e04d40248edb020230bc78581952301317e3d9853880ef0a1404882af0c5e1eb4003918300ed23be3a887af055d14ce0e4803d047214cc03b480d8122093c0e4862e8f53452c11c439b87360e6435447a19f1a1e561bc80368e631b3c2c88728860f1d243b59180847707a4061c78d0f3d00de01380c3047600dc183462981ee0fa60b2804b223900de11d8629006e08741118f591f4e02f46fc4037804e030c11d86291e5600dc74483e91f4e1e5439880e7223e1ea4143913a8f2b0a1c16c8207038e1cc67ac81890e7e3b321f4cfad032e0b6417f8f0702061cc46fc822305b2039c143819702061cc46fc90ff029e3b343ca81c71eb2015c0e283e901ce0b641578c590f591e5610387718f2a41bc09e4731850e02f43b88f588c5308ec1438037004e030c16c81cb0e6218a4734825104721e7c8c28207043a088c78d8f37017a375a314c1cb050e18a43cf87a1230a480c103821d0446315c7098f6d009a30ba39fc10920c51cc611d81cb050e00dc01380c305b20bfc3988f3f1cd23be4128873f0472375c3cf82230e6b46141c9473183960a1c314879f228e461410382230e6a1cc47094735844608740cb87350e32373a39ac0bd0e6a3bfa314c23d04720c641288ea4806f08ec01380c3006e0c1a1a8c15d024d0c1e16c8fa11f7a3cc47dc8027060e0bac4064307832e3e8418c828f039608f43cf91470e323c2201bc3070476009c06183511e5637e40758223050e18a44778287044603ac31481a31a6e0b640138037038e3d643e3c0530f1d00de69b81a30f8e3b341118287040e43dc3a8803702aa3eca3e3c0510f8d00de07582231a6e01dc01b87c68c533eb40cb82d91e0e43fc0a6814f1d9a18a41688c5d8dae0c221a8c23b060e009c1a880c289571b5c180435183960a1c16c83511c26088c1c9879121ee45b43a88239049a468c77087d902aa3faa1a8c2d9004e0d440d18c5d043a088c6f084ab18ee014c0b087c698bb03cc0e5828707261e448b6823d04720c64126824f1e36316e02980aa86a3072c14383510446375c6e78319032e040c11e879f18b3451c09e435183960a1c1c9879121ee45b411e8239063209346eb8ef9234603ac0cd9151029e3ae2183c049004e030c8298c2f05ff0bfc34d83068477009c06182d91e423e647bd8f8106320a3c1a88e7d04a208ec3d0920318ad1c66081813c86a33e647bd802701860b647908197063203cc14787190f42480c1a84c53893a481a317c2850c5d05ce04681728f2f018c3cb47218dd61c82260c4c121391cce03287328a0f141c28444b180c612c259cc09123bd21c60768b3890db0a4c629486b892a455a434c6eb22e52196375902890c71bdc849452f811a14ba42fc6f12349))))) (q (q (q (ReplayFast.packedGroup 6 0x2342732c177122d227e73281f3113d399604a809704aa093c7324e6d9cda09447b04ee18f7e230276dc88503ce231a75bc2330ec1398e04d80950905397604d80970b1a1542704c0d1019e026c3798373004d36be04a8099012e05dc050889f1cca093c7314cfb8ac21aac2898867108a1fdc67d4cdb8c7e246a4abcf571dfa0b7c7a3494f897e138a3dfc09b012e15bc3df48e5992e2372454c87d023e22fa452c5bb0466110c31b489f812a026404b8e611e2e094478c47bf898e154a3ddc01d005a07ca173c0cf0056052c17387bb0622234a3ddc0d1019e22d4173889f1b5e0dcc75486cf0dce239449d82c70abe05dc18f87bf10121eec33e86c30a76253c2bd865f0e511eee45a889f05ce033c37388e5058e03446d783731d521eec49d489f916a033c015814b05ce229444f81770686216c472834912ae1b3c454872a8ec31bc404c80970642336c3b04dd38682025400e8099005a41ec65accb504fd22a632988e5058e034404a8099005a2fe410d894f12a616f44548939115e0d044a6c64b04f924e631f8233064218cc49bc8390f7922a604c8097057e226c45482011e3922a6457823312a5229601580cf02963aa442d88e50692255a44fc93b10b70c4437347419096209c2e742e79ba622d4067802b0e820b9c2ab814b127a216c4528937113e0d2445888a90132025c0b08f26926f05dc72e489f8d561bc444f8ea50dfa1f0419088a984663b4a452c3430132025c3678ea917f22294444889f11c2238c46e8619046605dc79748a5805a0344367834317f2086c7548099114a0c640bb88951d6e24da452c02d01a21b3c1a18bf9043622944a68097113218641008f22914b00ac36783430e5a13fc63a8099012e1de43748e09087224e4454851d11493b6641c86329ba7374c3a04ed391c60d244aa4e5d9d9a39746f74ecd927e0d2446e4e5d8136325c2b78e5d0692251c28989329d8f16fc3544ec1803a00b40fc4ce999d218ca75bc61904023df26e9c70f0e16025404c91e4927308cc79342e7819e034445a87411b5e0dcc6e982e68f6305dc49c42e790b63aa42ab81330d561bc440f86fd0f621f0418f817705ce2372754c09b012e13342cd85549ce31bc440f4dd38e821c3c38580950132374c13e8df9913a18fc4684dd386f636be49e802b0dd2025404b8df885cf1af4173487b8de236ba3ddc1330f75216e16388b28e83033c0158e93116a052c099893d1a321d0446e82c710f60d0c0df8e710d7a216a43dc0cf00563a4c46e8d190296374c1a4893f18ea24d4738887b1bdf025404c83191d1a06247674dd3812a374c0df8e711dc606247544dd3812e3d040df8e708e83033c015814b037e00ac49e8d19116a025404b86e90e8239746f7474191861af4163817702661d0443dc09700561de437480cf1a32052c0a6809b012a022c1a18349068a0d1c70485130a3a21ec49986cf0e5a13fc6e98f371cce3adc79a803b01ca01e424990e69c4b0d0c712485b85ce21243a2c74510b51eee0bb8741863e1d043dd4eb9805600740974ea58c7e238a750c57d0a753a4e04d80971d1313342a94e7d807201e48f1852e9ce3248c28989349cd324b428989409cbb236c28988de9c4b026404b8f3b1f520c647e347438e86138a709cd3b09c1382604a80971bdd37e67998e9903123b626f7cedd1bc33cec0c48ea09baf0a840ec82149b9f109411685cd140d370e14d8da49423287450883b1140136c6375863f0caa434a6d7c63f046621843db831c9b5b077c0f086a89b4f024414291b69b4b074410a4da18be20fc26cfc45908be15c46784d9d812612543f14d9b845e3e526ccc293033e45922c2c5a90b09365e0d5832f02fd365635f871e9b2703ec0d280e09b1f03ec6c6c1a701c11e7e07b879e90df21bc4274d8ba06a1b726c0c0691b0136262dd85d29b0f1aac8e3901c996332c41f54d859ca2054c71c4d8180da14326bec4a70e5135ee0798e4e901b18b44064d778a6a11226bad217096935ce40e88669ae318b432d4d6f81320a8c0704d6d854e084a6b5c0ff020638ea6b4c0612211359e02d80349ac7072412a91dc9abb171436a86a8857b0af41a08651014e09f26a2c49f1a89356e1978b8e9ab318cc6abc34304620cca6a8c355059a0cca6a7c5b90ba1353630f86da9a9315cc2764131821605fa095c131003e04aa6a3c4c709d935161ce84029a87209441b4d3f8c8e19da1f2c6470e210f6e1ed802307c934f602a8475072e0f7269dc7f710cd34e62be85590b5934de2b784c709dd34d63f988230b9e1a142704d33898e13ca698c3d309e534ae43088330c6934a636b850e9a4b1b5c1814d23879a348626284f09a3f03ec2da81a720bd347642588390c6d0e6635185df0bba016c1cc83dc9a3715cc68cc4c509dd345e1e985e29a231b5c0a283028feb1fd43dd4d0f86860cd2686c78510cd342e36b81450a11341e84d88489a070f3484c4cff8b8600d267ec6b9109133ee42984e30cfa212267ac5c30b8200d2679c4c70a9933c6266854e99df0ae46ce4ced867e1c42675c66701c133a641c884a99cf1b3c672c35b19c7166c3964ce1a38e1b6a66fc2bf0ce533761528cd983a6091266bd1c71091335640288531091333e2dd8636999b0a8c19791ac9997018c3ee916121ee45940078208999302548b34cc7803e) (ReplayFast.packedGroup 6 0x37242088dc09973005c0038cb89e17191c2ee4f0987761f3c3a545d58c861752783c413083e3f2a782c06d00d2142a700c21d043e3802781c6c900da01a4262850a8ee31dc41064e03843a380a77fc4191de137761128ddc9dfb088c10f8f5e9df3005c1f94ef78b7e182a65ac70919693bd601082129ddf1d3c3ed841307d6002403c4eed850e1e5a399c73304113b9e1258245059a3b8e19f83349dc30e2420483ea9db7071c769c29504113b3683584029d97129c2014d5f854e357a764c0cd01961c9c3354eb988ea3ade1cb84569d4b1b4439545498a92433274cd0c304253a4629a81789d0f067c14b92208e33065438c4e8581e602aa73cc4cf074a1aa2736c021024d39a602c843907bd399e0cd813c9ccb03c40424e6387b2015c2f14e5d89460e9422c4e5b909620e43184e599072201a6a8c33d1aa1389621e86309c1325cc08f8afc9bf301ac10a802d01c137be2af86ef058e05dc85747818f020632471c0a111c5374637b833d0e21336e32f86cd0e51323635d86da97f313144abc6d70d51246e320891a92ab012c043494b876625062dd85ce92671b5c284492d8da20d843964923899a15346a2850e92370ec430e85ce921f06946b748f98d721b6a26dc68509b6174a47bc5bf0bb911ce32280a110961f9c23948f58dae1412473c5590afa14e2472c3c107a200d2471c1910f061392222c01f0889238602a80b291bf3de47c6862d1f2d23561008f94914316fc44bc3fb0c150dfe45a809c868b323403d409d813a0d1447d86ab11aa228444b82e71116239c04e834511f6235444580d1005a084c1bf88a105ce033c04a834711d2028472d8ea31cf6186430f82df11ee23d474c864706e6237632f866e91b71aac28e856519ad23663668bf891af0d0c39548a58ac21abc44ec2c7069221ea04ec345013a234a2eac1e70ba91ec631e88a48ec316e435687468b5f00b4109434586fe1b9a12bcd730b5902761bf809b113a027412b88df068a239446d85691d4a1aac37881770dfa1e1c2d783478aea37421a2c7bf11ba05dc04c809711ae3c9a12bc2e706fe22741a28ee10d56034404a8099005a025c2af8177058e1bc47938e671dee095c37e87c1063e0b7c1098f1e868b227404e837f068a1aac1a387b1124e1d842b58dd112291d86119863f058e21ec3b0834902ee24cc72e89228f6308cc31f82c7012a00ac00e80990ad21d843d88e8503123b240df81288f630b1c31f82330ad21d840bb86ab10f60d244a38ea912690d1e04e8941125a22741bf83450136025404b85691ba2246c32280a11cce1ec472e855112aa3b4c1a3434586fe227404e88d90ada15d447082c70d5608cc31f85570de221ec37e876106861e9c1a28e6491c3227404e837f11b215d42b6891b0f6223e246cc55711b215c449a817712820b1c31f8eb691b30dfc48c80a1012a026404b8e8512ae399a44ac7f709c122263228cda813b227435586f10132025c2b28889013a3a9446d86fd0f7e1e1c46e8177098a225479688d78466238a44ac5650a3a235c3da85af91b202840c6409d911222741bf82e701390d1e2bd8868813b1aac2b286f1013a190c37e87c1058e1af42d383470f7e16bc3d8831f1c4a147444a45af8de2190c4308833058e08cc2dd887b0ec218cc1a181770ca6326476643478de2190c37e87a710c2026c04b892d046616ec43d87610e7a0d0c0bb84bd1246330c2a98915068b14c405082ad04b9027635e85650b4e1aac378809b012a022c04c809711c2219c40f881d10a24104424851d112a0b1c2b2823310f63c9c7828e851f4e0d1c1a2809d2216122c24a85ae912b025404b8e69121e1efc26287b10f6a225473348e18136025431c86450c7e336c4a5892d0aee0f4c24248898aca227435586f106fe144c44488e10d7a2124428881f0c7e190c4a54de18ca61c7a470c513012a025c7528de119f5222628985650d561bc44448def01321aac3788ea511c61bf411987a71f56188c30c88d711c2191c2df85df0bba07941e5825f014223626f7d01d10a237e440f48898aca144c35586f11bde207c428901d111137be31f889891f3026c04a80971cce3cdc2338f3886ff0dfc47c4de7868631d26e8c6491cc5253631e88ac91f322d444e48f38ad6157c48b48ed812a007404c802d03f209fa45ac341012a026415f894c86ff0dfc45a48e791e615944738851103e1bb447c48e78d7a407480f86dd0a26239c30c88ed11ee131444fc6d304a5225e31f88f8912b028448d437f907a234c173837f113e379c00e838306f2414c6e88177112a15bc2b68eb91126225c72c85131bdd379e016824d003a07cc6f380d1005a084c04c8f4707063d4c1128f5c9bcf03440168213013238247368de704520e0c7bb4e6d81320e0c7434e09803a414a432c6ab0692219244fc383113d252630c861f1291255e11985570de21aac47187b10d7a15bc2b685711cd2246c3228cd6913f093404a801d005a0de444f831912ae07cc736489f849a0074016889e86ff0b9c704837e9ba3034401682130132025c77a8f1d1e4a3ca46e882df1cf13a1e10f821d1be939e611188889cb3025404c8ecb03123a1a4abc255049e3a421bfc37f06f20344016821311663b8c126801d005a07cc04a809912ae3b6c35987110c9a22ec0508e791cb20b7c7434ee38466)) (q (ReplayFast.packedGroup 6 0x2502894c10b024d449e35586ad164103660188023025900a601480d8999f18ec6675123828a1432890c61f1489036606c845ea2331b4c30746c98d921412889c7f71051428625182a5214144361d283970bb9442e0f081d30bbd442622f9107894619ba850c24b0066117a66ac6b90a2633544734875a14221d2882c4d10069440e2898517179543fe35186970a0943f61e588f6a1f306a40888180a1e7144c66b50938dd6424a81ecc4d18621bac81e88e6a1e31b1c3024e79874600c435886f70d92143c73c82cd029543be2de8d1c91cf12fc47350ed8d9e31f2873c03505aa438e26886a8909b1b1463e47ab8f562132870c4d1028e34a286cc6a3028e046a869c14721a3134408d50cf8ca619ba1c7c0ef071d1b7e08f86dea19b1cb43458710a1970afc33b50c9894619ca863c51309cd42f63588710a16f33bc14050af87ae42960f885e2a1470f2c21b50a190a6470a84ec801106d426e35586af160542660d080e0a127207c42891c2a123185c61a4d1d8dda347245bc6eb103e214447c401b803622da846c5110a262f52845c6b9206d420642886daa0ff2bf458090618d5a40fa82ec1d90542092a82bc0cb0192092c017817ea09b1b14396504b821604ba823c2990ced32a61a4885f19521c7a81fc6ed0c7640fa820c24b054a19ca81fc5bb1a3940ee37586b919ad40e68e386e0a05b1ae435e8ac6a0571bc43768ad09a571bb469550298a22144c57250238dd61bb4596501f8a2614544bc48e38ad2238a239c56b08e508de0cb8236824301140904f578c8e3d5a6cfc4a31b3d32d63828cb49ddf03b47775019899a342a46ac61911a93fae07782b49b33018c6cc4585891e1612435c19d10d532f61478cbc9b1318ec6c4478f812a1e3a79cc0411e713a460cc8e90929718ec4a54bf98d6a2fe26d0c49b1b41364e14e8d929fbb192433b4b39851e2ce26eac48b1ba90c8e0d683229abf06bc6af452f81ca14ba421c33d10853f2e35590408a9306b42a442678546099a4a6c645129939960248e64993706b464d4fc5872e13ca7dec02100463ee61228fb381be11627d6c5bd0c6d3e9e2f887329f43153c353907c9f3b1c2c2da4f9981960334122803308b13e0625482a501c13df6375884a9ef71a6c1994f7783a2084a7b6c2cd06013d9e47a893c9ec30d847524f5985360862090c4df0241360e017801f03f132c66c18003002232c27abc70b0c9234641ed4f5383a2085a65cc0eb0e6732e43994f4d895206cc39385a49e631b3c266859b0a093cb62cd8cf09e3b015c0974d89876a3622769c57309dd265e2af89969b831b542df86048f571eac840484d8f5638b44268e328f571eac6e04e27876a0ecc4ff4549823215223c7c06701e21e3a653c0f1194d04a6025810902b604a270fc4c70a9d38460d681309bff157c85e4df78d520e6c6fac5c7006937b635c90d90e3937561c5846308912e4e0ec8b929b9b008c0934dc98da618126dcc29b042935ce02a80aa9a7b106c236804301d212341c48ee10fae45843e787ef077214542594ca38c82173a639c5b90c221b744288823108e1be42e749438be23b4a0f5c7590f1a07aa492c57709e524862ad84bf09c123ae1bb86768fab1c7481388488c1b071c7964353823a346a194cd730b610c8e2a5818084cf0c8c133432583e6178a188c5710301006e78e801a84d703fc8c040d7833a460200dcf31003503562b884828037019c036860d1c0e01b40338e2300ce01b40348dcd080a035406380290036054447584d70a22137c28b8e1707ba035c2ba81c30622250a06bcdc900ce01b463987d50e22019c03680691b9a03fc0358ded01b2035c06a80251e9a46043b6877322da14dc87b826b1baa05fc1928315065238446fb829305be0d4c0e5823d041a1c4c32a85e70cd6389a135c06700da01a46e6801b00d637b4063808f031236e469e80ab1c3e38841358271091637fc6fa80ef221523ae033806d023a0354012892511d606046ea48eb80ce01b408e8925194636e463987d5018e006c05680ab1ea61944793892102ee33b44754f5380da019c23d8e210836385a651c06700da328c0c48dd4924b01b40348d370a1a162441e89250a3a24ba192c0d5004a0c927a6c06700da01a46e680d5004a066c0ca8e111baa0c96192817e9e8f1a8c2794f418aee13d26fac287051a37d279fc6d30a1d3ce612c80a29e6f160440b8774896f18ac3f884b69e671a6c2874f1d80da019c3d590811e3a103c71647ab882e1eaa78ec06d00ce420471947ab88261064809460d8f563ccc20b84130c1a3c747ee4f3583961e5a799c7ab1e6301b46e04f2f851a45aa3d5c60d1e3a1eaa437c86f23853c760b38f1c8f5701b40338e071c1a103c705478b8f161eaa796c21d1dd93bfe2628d488dc71b14371494f8ab6253a6e4c02900360f8432683dc9b8b15dc63f4dc19b8210a421590089b83401421690068c1b371403680670c1a37026e2cdc508263bfa6e2c0671b923712795c5bb0c761742794c5bf0bbd380e35186970a1537ce7018df29dd316e42e7460d9dd610b477446098c1a1a5c3044f278aee3462792c40d1f9d0f9635983e49a6313142bb8d309e471ae438e4f2181b200a478b4f1d804a006c0934f1b871a112278cc1952215328e06a8ca29e2f192422c4f119e0e381a6e4c06d00ce) (q (ReplayFast.packedGroup 6 0x355e1da8e1291cf195435f871c90ef12fc70942c5897e16ec35c86ed0d5e239c2be8805100e2024400883910ee0b146678d57216945fe0f39036a2b72c1c5758513076a456a8becb0919aa2c4a8bdc55b0ace15845f8510b8c3e27426d8c18d219645d48658db1031a442a8a6c0330489442e2b486af087a2c348118b2d163e29648858643229a218458b87b311cd453619e809b0aea45346e880df01ba4324349837b215a0ccc0c09179805e09128b9c11f12f5453622f8023197607040555141a2e245026d8c569087a36c40c691730ad2432c8bc86ed0d5e10f443087b322ea45328bccac122eb0c948845173a20e1d6a8aac69b0d4a18128a6cb091646239c58990cd8aea16d20c6c18d0c721c1438586470c9243348b99155229a2c0466d86ed15d22bf457f8ab9160615ac8ab50cf8f4a20e413090cf0c6145ce0c6864b0c9243348a886470c7210f48118ae916022c1457e856b12362c0c3238afd0d5a2c0421e8e5b0caa2cd457f491b8b761ab45278ae9014215ac422884b104a1f9c48d847115b20ea421950cd831a19248a88f3121993c863248f210c961c3404d872f1ef6128c3338f9901c1453637b86c5209a213439484591cba0e8c2a7832d0d5143360c6843d219a1924323864b221715a4811910aa19b1bb40c6864922a2191c31c843d219a45348b99174a2ef008462751758c9215a48ba883d15e945d6357913f939a079c89f514d95de02842b386af10961f9c8a650cd831a192c3248647087a295452683b5219a45d459a8a5aa2eb0634325843d062a18e4323864914aa29342b3809ea2e7159c7d050cd8c96191c52a85bb0c92293431c913714ae18c441b8825194618544d7503f9056213a0c6d0cd031933fe2dc86bb234d2b0631d863f14a9231635d8ac084bb144c58a418d831a15c4578825c917b17942ef83d719fd097612e818d0ae2114c462809b117a40fa7dcc1e7139d23160c685711f7210f40c6825d0ae2114c04d88bd16022bf457d909b1ba215943488e5b0a9e194c4625171a3d619da8b7d1f90ced45ae16686d5060909760c6857115e209728b4c4cd11e93b1e36b8ec69c271abc709425d831a432c12e503f867a37440e08693037242a4070867306ae45a212ec4530136097446785711ba21a442a7817b21523f7231ac6af0a2e187445b425da04640fc12e8634a2d30a94199425d8ad21abc21e825c918b05ec85486728c6b10f42b486af0ae2114c04d8b23118a295455f863f0d820cf46e886910d26153c0bd881f109642a443988390ce2194c31a8d570e3d40fe2b48571087a45a4357903f046235424a5c61d129545a681185690d5e1bdc5918a550c7e354419e8355217a37445c98b210d163db435c830b19ae146c4b95137a26e29728b3c6c50e510636866818ca2af1b0c35686112391433619e90cca29f20f4595514d88e20ea41d7843315bd41fe35d9156831b0634600c56920fd06360c68b01219630040c6843d15fa1ab412e50cf8ca63ef615686749f430ed431e86af10ce211481f87e9104a11c412a8d88831b432c0c6843d204630048854de1909620e43d34db18d5e0972695c63b22990636865818d18030c948838458864b00cc011832495e31acc6e847a78b7a1954318423b8c7e18f4526418d98024544865843d031a08ec3878545066e41f41a186a5059a4574357825d0dda2c8c5908a55157e36c4360881f163a21cc6f090f084bb433c72d423b831a432c37b915d0dda1abc21e88670fd20cf485e8b2115ea296c1da80a108e10636600915121960c5421e818d0e1e151419b907d06861a6c352915d04761e9c04fc6af013e40fa11dc6ed0d5e2c8c52a86b9103e36c44398b1d04761c7a0c6cc0122a2432c18a843d04ba0cf46e88fa102de0634347868b22ba027c3d3c6af15ee2bc472d823b8ca618120c6d15d0dda1abc5778a5501421bf43c3818c813f0ed42dd86ed0d5e219c4228e5b0fd2209414884711b12328c050809f0392358c30f823a84bb457437686af207e34ac37e8aef14aa194c3d380a104ba0ab43394c0198023ef483fc56b15d13ef62b48c009f731ac46e84c01887a432c1188fb91f7a300483f50ef855a19da600d0cb1f723ef45c9823122a210f48774aa5867a0b341aa8334951f2a943218641151d2a9655286451801453631f863d151543be81190ef2215446630f89aea1df1abc8a6914f207e194c2db911921dd411e8238244a2171abc8854fb9805e00c47dc510b94b22c7c5798645076a028443387e908e13ef67de910b00660c961d283970649442e22c910b20d52f9e2b485650ad62f9a8b1c0530159457e2b58bea991b1844646515d8c7a18ec577515b994640d447c4af195de2bc432a8e5aa1e71ae4879515989aa05f42a750cd8dee0d6c866872d0a8a210e34d8842a2af184436e515586d61b4439650ef95de2c7c58e863d21dd34ee69d84e69abb1bdc1668d5ca2a7187c4ec514da29a34aa8a8c39d093e11628a7cd1d229b18f48308aeea29710cc0278438a283128c3354f7b9ef61cb2799cf3320f944fe30f913d8dda16ec31d913ba0d2174272dc6ed0b7618ec72d51398b7e44d636986a899db1bdc6764f679ece1432899c6f3226528e6311861714713f1604d8035024e3f124c3c987178e148c4d149878a3a14844c351338d9e1aa2897c837104a) (ReplayFast.packedGroup 6 0x191431e8a98950b2fac31f8a84847708ec8ad8a58a33b051462e4cd586aa33528ccc02100660f72763c67d1c253a863598ec697fb2e842b18bb090ef1bb443b4aa1897e3a82544caa10c7a18fc5444aa197fa19145505189a312185c30c8a008a3314644c5518b8a26145c28d8984a3132ed43118a1ea2fb1af435d8b56a05342242824bcd8d821c7a28cc5150a322f3260bcc170a3a2eea5b1cc170a4226825a9cb630a222d1a4d3c9a715ca2c642888b02934f269c814851d15b1269e56e851715f5267e5a98517167d262e4d3898b0a22267a863c561218d45ee169833296d71ae435e86bb16d545d6290851d12d1457637786ed161940e63559038a2b719145795159866a0cdc04c82d2a1fb025c04c833685a70b4c16a8034a05f0cdc19a80990d3640ba421c8431e0543ce14c8244a05f0d6c85683371f8b0a943954f2186662e643544f0386b61cb2766c8610f6640ba6fbc3d31b2b0e5c22c4d598d661bdc16985c30d513026604863d0c7e2a4a604caaf0c8a30226a3c5bd0caa35646ca4cd58dae3db261bc5c30b7e3b32619c64d21f930ae83381f290ef1bac3778c328f6b1bbc43b47878dee00d41698df6813f0e5c22e4029805245d43ad84a319be45d4014845d00661d6c1d1803101ba422419e8181229a1a6c2824029813e1ad42b78787013e00a42638c370052027c26387b5166a30aa014c09f0ade131c2a7817b02de00a435a843d22ea374431c864b0c8e3c84579891b14b2449c81190f28d93192c67643278c8e1792014c029013e0c9c84490f108ba0e8c3644327813e131c0148327186f45443644327813e00a4263856f0a9e1ad437b86490e220c9c3da915910d20f5426386b501363c0c61b86c71bed30de2638c2b9a8a1b22434c56f1a8d0e9614d86708053027c014818f8ae616d2014c18f22ea1d6c876818f22ea11741d283a300661d6c25180df0052422404f86b5087a2c3c57a8b19165e18f42be8c3719aa2c9a3d3c6d50b8e1aa2307c5650abe30aa014c18f22ea1d6c876818f22ea11741d18023006200cc014809f1f8a1d6c06f845d0066128c66f82451aa236c48ae833d074a00c406e9089013610f489f8181215a183c1a1917b22b61e9c58a8b0b0afa21a28adca5d165218448ad517b96461e9c58e415780ea055a8bad0f1013d35765c9833298631a8c34c8d5c8c1f453434d860f18622e4c1538336a29b41f419a82a3048944fe2b2855f160d3f162b981bf1f894466385866ea1e31ad432485771ba1433e3558cd68b5712bc2d54d5d841e183a670c6ab19c133566ae8cd48fcf109c21084151fe5063e376809f0d6a10f4263856f0a9e05bc6e886390c96191c324818f224e2bd452d856b21e51e1e7ce8dd0831f453404f84c70ade153c0bd86b51ba23c8432486470c9618e40b786ed087a063c86787872232027c35a856f1ba2192c3238649087a1bb4263854f02de18e48a6818f0d7213b41d48d568f0f10f404f86ed098e15bc2a7816f0d6a374431c864b0c8e19248a6818f0d56212c37e87e70f0e43c489f50cf8b761aac324864b0c721bb457b8a5d0142212c8ad87e708e21734867515b8d5644f40f389dc831f1aac81e818f15dd40d681a86da831f212c37e87e70f0e063a8a6c09f0ade1ad46e886491f3a246a790c35b1e41442e32388f6a1eb170c0f785dea1e7219c05087850fd2063a878c0a1031f11c40c783a9023a13ca81ecaef01422952687c56516312fee2b2856b17f530a636a8df6923715942b58aec909b15ac57746358ade131c02d805709e50c9685a816f1a1d06363238324813f027c5808635109a19240c680292112026c614891b0cde45c4251845f00660e9481e491b8c9219bc251866b08be00c488546358c6a213648d809f031a422421e875b08ba128c42683a5072e43c4897843321e51e9e32a87a721ea3652879cafd15fe43cc3098ad8a25f191c33750f3960a2bf4574915d15fe2b643d383b1225d246e0c6891b0c8e36c431a91749b63191c6d8491b9236063431a8c290052422404d8f330946117c0198031074a43cc885c33d01b60d5c1528181066d43ce324866b207b09146a886770586313c81e869b0c1540f619e80e1048a0d641994f338c9219ba73cc63f103d246e04f818d211210f43ad84a319be1bb45818afd22ba246a66fc64b19bd30362af8565181936c6886845c9b170b3419d4d578c76362c4a04cd58da630c261bc7a721ea239a04fcc29013d30b6321881e985306341ad8c290e5e18d4616489587662504414c895105130b6251875a98530cf41ad872f1ef6128c333914d08bd18d632490ca858b41a44a0409f831a42246d8870d0c9619243ad845d01be00cc122809f074600c406e8d51037e06040a58f32813f06346d8809f0c9211743ad908901ba30b204fc18d1b6219248bd845d072e191c3258639211210f404f8d571852335461f8c370c6a10cc5e5409f887a06346d886390e1a192c3238649058a027a618c2130c1d0b16376917b18620b1457a8fa114b50b162dd86ed22f639e481e82c51f422bb281ed10b22b539e652982c514a130c68be8b20813f10f48bd8315165e2bdc04f8b22985b216c73c4c298dd646243578a9d185a30c4614864321e5355e5479189186631246268c4118121bbc25f85131aad33563578cd5207946262ad85611851)))) (q (q (ReplayFast.packedGroup 6 0x188c5468a8b14ea46561fd86d30b7e442c8ad83d1232a182a95ec5c507fe182a95dc4a108ad4ae6353869b0a112e565ca834916bd4ade268850aa56b157c40f52b38d5615ac849528f8b76209c41c928f0ba140a68329028a563016c6834ed98d5a3b62957c5f10bda3f5265cc28719710b7602f82dca55b430c10b52ab8132025413b8882a553067413552a789323b82952c493071a0faa951c11106454a860d1816103854a7e0ce813c9c3f15bc70f529d81d601ea94dc7d107754a662b1881ea52f190484942e5858e0b9294ac3cd1e154a4e2bb84eca52315bc2a647438e861b6a947d1e703ca08c413c528d8c8e0f3447b528b836637441b94ee7854a36b4773521d8c0248d2777c48d1ddd3fae1458fea997b065c65e52098c7648728f3c63b23cd464e2bb9208981b15a460650af8ca242ba4a0c63b1281345e3268d168f1f06cc3c74f3981ce3ce28a2c56d232543d632790f4973b1bac5ce41878dde061a629c29718a531ce3568c72890301848a2447f89021c2c23f5289883e00fc03c5287811e3c62616c6ad185934ee3578d3aa50b157442252838ae60e82940c64711b949fe3868672a2df01641ee4fc58e560a947e28337022e0602881c1c106c933ae3328cea9e1b114c2a647838abe12fc08f84e30f0637fa76ec29f1b1d0d961b2836301c138368b7866e982716248818bb70a3a304a0a7cedd1c1a053c786527d8afa215293dc04f010d121604a809b090949e60a3850b189a142293bc1470609438e91b90e2a4eb051468592738d4e3492938c4010cc23722937c6630ce949b6154867081e31a6434d811a815f03c40574f758b820f1c2ee48818bca177c2e083dc8f6b156c3da487f91021474290887e91032204291890c9ee31a9434b83028bff17fc3544bfd97fa15842b38ba496a71b54305499f933e2d4a7b7cf6f1ee23dd2935c45d004d49a62e18beaa39f1b5c8e752679ee638cc10f8f9e857309fc14082b90495498e0f981d1217d464e2c48cf0a0033dac75182551f553ff64e5851d13a52e7637886ed17392e06322863f17013f9e04b809920f93e8e7fe8fe686531914257856306513d6e91786749a0f026c6834e9583660cd2746c6f524c539d673a8fa31d2a09547b14e759cea093c12c8e8c9ceb39d41288f5a9ee31c6c7b84793a3261e4a7fecffd0e364002932c6230c2e290a931d23712ad498614c824692af13344ab525f831a116292ec2330639496e02d85dca3134624289851717921864502525983a609228eec6a503aa477292bcaa5062548fe0d481110295331e0178cc69a0f0e5c01a4b878d72341a5b9d23f16e6145c5c3523f8a2648fa45bc6ab116d495615f8280a4a748bc33952518546092a91dd23b14b5490e6aa8026933f267c28e9242a49f1914509524d828a42fc692924b854e0852924cd45236a1412923c2ab0cd531362528402956331345585245a36a154a921cb3b167e144c5a352418daa48dc3544efd97ba18645074dfd9bfa377c77e8f4aa47f14745b7523d944a2484517523b95a608cc5954c4d989a08cc5cf5239882210ac70340c3807a087c06150e38dae438a66bc6ab16d6335a91bc2cf246d48be06580cd0cd537f69178dfca46f0b4401a523585520852919d233130614845d852338a36144c4c250278d72409a918cfb71fe20c647a247d58d721f528ebc5631829291630c8a44982b12bc2d8498b9f223da410f8e0c8a3314644c591d7182948be114821d1bd548b67078fbb04463e52915c8e5244f1b5c26882d10d51305e30b89ca97c72f8c9138c16a17f1b5c85f4c43828a0bfa5a9cb5316b12f8e5f18c270a22310a913c5170a262f3a6fecf7f1dfa37f2658c0651961489602c812c821f043408786a8a0b7416c7bf82271bf9416e112822f1bd521d643a8f228fb30d5c3ec4451a0b632ec2289064a4471b4c30352218a1631bc282521f8872452c88e521d8b7618c290dc6d50c0d309637586ed1849484e1da9212a433164466d521586b631d27dccfb9149d471e8e388608fdb1d543f6521387662eb2908c5950e5d3f161b68fc5066548362de86329cb318c472c853c9d9b1bb42ae8ecca4171b4c3548df58b8a37d2904c649079211f2903c61f146d48161e184f2a4031a1c29d432590a2213c4019025064a14ea8bfc5bb0c7645fa8d8c57b236147fe31c8dd083f7016c0fd517f8c3e45fa8fec3fb086547ee2668cc2a3f3192424351f781de12d28f9c61f13c547ae077828b21d547a6308861f1465444e41a843d199d36268898d8898bf317c4104fa18dda3e826aec2cd1aba3db27d0c4431f4142f632490bca3cf16ec31942c58dda0b1276cc84b0b763b628f2c2010be934ae72c8630912b144444a4a8f9a562a3a8f0c677089e10da89ec6ad2279477e284850b094a169274cc2a91d3147762ee91d980b607ca790c6f71e41409e42490270e3d475e28f8bb8a2cf194c2bd9166a0771aac81d51d189421d6a8e7c4cf0d51472e21e83a908f9471e3d9853aa38b23942ee430f861e1b9286ac05b21aa0f728dfc2ed06651c7640f88730e3940be1ad902ea3771bac3768c4ca36b128422c51b38b7e467a8d8c6530e5146be332866e912f1b4c44b51ad8552084a8d3c3fb087146960e990f2a3430c2c688519f87f637228adc6471e512fae32385de95331b3c7814a85950a) (ReplayFast.packedGroup 6 0x221688c8885118d4cb604d8099012e0cdc19d870f0d4e154a242c64d0909138e25f811f09c524d61198d1c910b187c44249278ad215ac2b28915068e249a479c5650abe23cc1a38934890b15dc1e9848491e31bbc37888f09233148481d4917a65a24642ac8916a65b15742b18934a65722244a68a8aa65315ec4965327879a31fa695c4430c7a34ac29c5325813602541e5847e89030a3c2405323812e4512990c33d1fcd4c7e1b08c749cb71ab472d4f49844e08bc1168f48a63b1d6498dd161254937761668fe69b5f456c00e8d8b805a22d40f9493f83e61a942ef491f9c7a173472448fd91fa24fc48f8daf11610dae04c809706d6362a6edcddd1bb54b4606880d30cd5456607484670969446641e88d2a16f0dfc852c099012e0cf419b4fb9899a155245ec64d11793d1e387870d0796121c2f291c11fb935e632685dc9aa715dc1e98f471a2d3346376863d0ad6207a65ac03109a6330c968854c929718744a54c738de61c42608c03502fa4562511c64f07b242924d2c27f01ea02b2498c59b0b0522a62b2881e90df44642da4325864a2c0a26cc35b06c20dfa192c3b515e906f63498709005a026400e80951fce32d404e4069837a35941c1806902d61364192814d037a32046688d53007603ac03c87490ed64c5c1bc8d7889b3136435886b5080a269a29dc0ff027110d627f843489bb12341f844d9837e01a2192c06902c206f46b243179642276c0f38a5a80d301a40de83170a3624c429088a90d661c2435a870509b231443cf80f7064a13747048c111446037c85b86b51f71137635a8afa89b306f4034815519010c963cf8d08862f047c4d2406980d21ac44bc4069837a1acc34987090d621ad44b6901f12e625c426f84d909ba145c98d896912f64c7435c857b0b1225bc0348975238621bc6398851064a200c4b383170a754c7638385b48e771cec952531b8e0e0e8287dd0fb0b9d288e3838a2301c14c662469049a0924a9298bc19b04d54a260769288858b18ec162508d99d61cc263ec5a118f930e660d908d18713c1628b8f04978f2f1c8468bb2a62b4a3c53b53138e0a19bc8b889310d161a4482f80e1094e1412782c51d181d224649888909a3f45c433b858f1b1d307e3298f2298231a2c34881a703461422511c58f0b69267660885211339269635886b516052526289851b134922a635a88a892631a2c3488f04925f3f9c173492b8e0a19bc494c4a70871224638387051121224e74a866e9123347c33b41bd912206f444985170d66272c4ea80690c22275a449c1bd0d62276a0dec1bd0c2a187c3108893125201a6345868f07f6181434885050952142c0d8860b0e0a198c98a806892531ac459348938d622b922d7c6630ce106f644886b30d6206f428b8b20837b1acc3588b210d6618642d7889315be01b4448851b0c321acc35886b50e0a0fec41889ab129206f42c9905e91271c1c35986b10d6a224c1fd85b51061224e3598ade8b5f1acc56f86910d16224c285406980d21ad407085af028a22a2449c439229630ba448c6b30d1e1a2c35886b50e0a1a4444888931256306c49486190c4630645d99313262d224e347868b0d621ad438286910c2a187c3108c1f125e24c498c8bb891231acc347868b0d621ad43828691112228744498a230c3a18445008a1f26330fec98bc50b0c0a14140d884a90cc6038498ac67701f210e2989c6b30d6a2ecc1fd8c18a1d303bc87453118daa0c2272cc63d0886157472c51e58d8647927acd2c11eb219c2987cf951e1e0b7c7e4530d834e068442145478662326c79043a38746151c22f50819c22153246bc65311ad34d669a9080867308fc19c530b80a202ca97cd2f91a314c261fd8604a1c70d8446c4f858c9e177a7a8c0f703853c562bb83d309d93b7687180349d2b12a476e47458d9e168c39642e586921af430c82e50e8a470a6f9c1ad1d2937962b8854c85cb0804172478b8f1637cc6f2478b8f16088c10f8f648f173d441148f84855f06540cc8f1483d303ac14281c9007a093c11482af0f1607a2983c0eb045e4b32982c1b506c23a940dd8ceaa6071314980c6d7028a142a97fc6b50dea15bc38852fd8afa3c8a921c56d030102be02480aea06b490c1cb802686a3131468c835109d9342e2628d0a98bf156c25f85bb076a328c2218c5e9297252c28b9034a5f7346c2b992f980b213b297bc349058e0c7297ac14502d94bce357896ca5e319342f24d6d83a20bec6b64fa789363e9a784c03f071611a478492ef81ca01ea976c2a504953d7e7af8f6b1f7608747ca4f5f9ebe08ac1108f7e9ebf3d7c1128f4aa5d70d9439652e98d5e15a440f52e783ce2c82615c04d185507ae020825903d63ce22d7c5af01c14b96117807ea5c700f403c52e18432085417990c2a5bf00bc09352dd821e049a1a8c10900b20d42121cdad04854b6e2508eb6a5b314b40c052d7871a124c1f652d5807201e2967c01f259d4b4e163831ea5a306b40bf50e9851643a47f552cf80620f7a966c28505694b2e02681f903e6193c2ee52c983b20a8410952c79eee0134065911ca10b012c8424edb809604b2418cc351832144c62246258bda3b6c3cc88310c494b1600880170f2d4b0e1cb91b48f8b192c3e252c185520862477c0eb11de01ea545ca8b13694afe24584b4951720f454886190c3e)) (q (ReplayFast.packedGroup 6 0x12643b881491c711dc60c980db042a084c90e85e705b2392c72a813b082a19763ba91f507e1196e0d18d848023004472083f30bce375a32cd2c9012239022bfc2d9042509ee036888301c235bc153829d1c8238fc7218091039609ec0758eed0afe10ac727465781da0b72312c0fb1c850d3e0cd9354852303ec1a74221891a1fbc8b08ee0820b04149a18e4a820b39540828e45017a38f411581dd8706390a082c1dd04424d0408241dd9caa088403380f703ba394c0d38883094a038415484bb0ce9077671c865d0cae179c11086591c8e395c38d857b0336394431281dd102616120eec2211bae390432e8e57093a1964723871b102a077424f82911c99077640a85370442375c72080910cba395c24e86591c8e1c6c14b819b00c2395444180f703ba12ec10b8e4305b23a1c32d823323d6393a32ec221094e077490e46579cae088432c8e471c72066c728849d04421964723871b052e197441d88110b0b161472746258442196407b80db01ba077410a821307f64ae4044816b1a49088671f8e5501ee195c72b87711c864d142278089223a38f4202804f044218923b8d3452686392c72a822501ee02243cf8405086238f4312c91f0c49195e71f8e5501ee4d1c9a18e4b0cae4d14044879f0862247c193934a8cb3391415382ed1dea414a32bc4a701ee019c04c890f054a391c070834f0526068471c8e3b05be1c643b990f7266e071c9ac820684f7220c2f785ed1c9609ec72b4497863205e21c7ce57092203bc2f3828301be0fec24b8e3900c2066c25b8e3f054239046d388150cb21974316871b1c9a394c1c79088896f066c03082df096e45948a191850026083225bc00d001e1dc224bc3ff24590e3e1ff849709fe38e48da85e70a9638ec25b8e431ca202441418461071e393a25bc28305360a7471f8e4703960b7c32b438f832a0184077838f096e147c9434657841a440438c44979cae126c24e84971c96394c7268e5107f645448448f270b12166c59a8be30cae304c5ef8c3f0a22308a9b1ce3905f6391a171c2e301ee36d2171c6011c963954071803d083208b403d875101f61ebc721828505c54d86727848d091e365c725533fa4663912652c19d033238e471d8ca5267e36d24efd11521d62df44ef8e4b0bce4d7e99783f0a6bb36b4125512b9c8a44ac71e535b8bda39529acc2211ca94d5e03380f901c14d56048828f22c9359e1cd8d66a6a739141788e38a6a30fb49a7c5ef1ca94cfe3648e4301de08a401e807b0e92445499f8e3f0f924d4299fc6c91c8603bc114803d00f61d443d78749222a4cfc2f3934f26a3395c25192a51c994d3e721822901de0a2c6eb82b1049e390299fc7151c9a128c99f8e56a69b03dc6bd8db50d9208a401e93488bc30ddc72241dd805a074407b81d90042021472a81dd0862178448f934b0976008407b81b522394d2e7208e3d1c8609dc127822b13794d26076807aa68f0e0c722534381ee0f9c9a1843301124d160b58e44a687013c8298e448d93103c7284545854a128c22c875b0066151412586c904894d061788e44a67f104c24d83f0a2ef45dc04243a389420e8a875c2ed1c893cd6218888c9ab7024479a4caf844a39525c7c5f1093645848c283ed002e250a3e4c0ef052a088c2098fa68f37069c729460d8a9642222bfc0b90bda089479787990f921834316857f1c9918363cd82678922393a0e2c28700c61e5c30690eb038a072c71e824d1c82099c6ad8b8f065645321a2c5ed068a32ba2bfc2251c9e17ac7259089267e15fc723533f833e065c729854b1c7515fe72785eb1c960a1c2bf8e3b032a066499ece391b2f13fc729457f8bda02fc2a58e53033a38e40888d971c823cbc3cc87f10f9212e42bf865c868b000c0078344a41f38e46c2920ea6771ba47225339845238f22f5c5eb1fd608bc1158db5266f391405e8e3c8bd717ac208848d0f5a45841f853359ca2105472a53339c8a058c998cdb5265f105c728532b8e4e491a991c48d1c9d1ba637481111c76065c1bc8e46a4670ddc7234c659caa088471e8c651c8948b614b8491080613fc2f38e531ca21c6c0cf865d0b0a204441d51fb82c639128c5c5f10712126c1f94d6199d619ca206c40d1c36104c7fc440d880e103471549998dda358228cc5192466462c291851d1331474e3218641152544d628d8521181d446627b84fd2185416e2478c709e9348dc6924ecd828605b273ec149126537a64b1811f149d358637786f1172101a60348d609bbf1acc1a54481812212026edc0e51cf935fe02c812e9ae301440974caf852a089c6bf4a019402144c5024c7181da31c2034c069195d24fe8e984b485230a446b84935802a0faa479c8f31ed63e5410f8e0e91e723cc11382211bbd23ce7a5822d1bd522fe82d922c8a8706b42a18182913347740fa478b822e05fa365c78b0d963d246ed46cb8f1608ac11682211bd10c3e365830e911f03e4446c04f0109222e20e9004910b18f47664883916a2214441801d005a07cc8ad88ca91072214323801d005a22d4441893f2641220e44291190c3222d44418899117e185c4469325111e110c31e85bd11e61aac49a888a922b131489a48f38a5a23ca45fd1190d56026c04b88c10f7e47ec99188b526563aa426685550af622fc46190230a26095c2b18561122947ee04b809b23f5) (q (ReplayFast.packedGroup 6 0x44471d829d1c8e0a64720831902260cec329908f0e5e394c72a871b0bda2e6a0bcc1111c76061c0e28e43053a391c14c8e4106320a6c71f81cb0172037c14a80fd006245b488d823d02f218b416d41c5822a044c0178c89190e071471f820b1c96180c0a382168417071471f890f041636d41488e45022238ec0898115052a00bc1788669042d0a461178e548417061c065801f10750716657890f038a394c24e820b123d089677c8942841702e432d83451ca9071659a890f123e02e403181111c76023c14a916509fe392c9978b8e8173061c06f80cb022238ec14a8025005602e40cc81971ca6391c3e381051b260a9c72b8db51c8638fc11184ff1c964cbc7d34187822238ec2238e4b030e06646cb4187805600940c983ed01c235ec1058e570522390c248822501c6061c72382e31c7e044471d808f038a082c72b82e326b638fa223c20b1cae0894015802503260fb407082e31c7e0a5407181051af61b247d38db48417111c112802b004a064c1f680e101c6061c72382e31c7e04540898111052a00c46448c87248e179c2fe8e4b1caa125c7268d9908be116478b854108c24a2c72782d9091a104425a8c630415125e112802b004a064c1f680e101c60b8c71f8295092604146bd86c90e6636d2223c02b004a064c1f680e101c6061c72382e31c7e018c0888e3b011e045414a80310e261c9c72981991b32393424a8535020e20442c3422580560fb41718e3f044a39521f6c1871c8e0b8c71f83ed195e178472143ed98a6125c72081111c7604541f68e4b094a127c2538e530aaa39348988e5687db393c1718e3f18a6125c720848900c6044471d808f052a0fb472b84a90946394c72681990d92111a1f6c1cb0912044471d8295128617c43cc8d5b23ea06641f68e53071a12847264497830e391c24b8e4505de1ba224bc497094200bc014824a87db122436483ec892f044471d808f052a12241718e3f00c6041c3be84971cae45948b080fd005e393412583151d22394c2528e4b0be20e3499a83ec892f03f401784a90946394c72687391d21061e0888e3b022603f401783430b0a357c3be81870952128c6d08e52830f357c3be858518a6044471d834305c638fc08a8113005600bc6448c87030e179c2fe8e4b1caa089461f8197052a03f401883191ab60b860bc849305b714b411bc45f1c9908960c98225044e390c9ab8db4830f357c3be81111c76065c1a1811301fa00c40178e87030e393443590651c8214b424b4187806216147438c53022238ec0478295032e0b8c71f80630226045469291b70f46357c901877d068603f40178c89190a321c435866b1c821c4c39181cb063232f459c86a9046e05e417082db0b6e18fc0c34e87822238ec0188113022a357c3be834301fa00bc7298d991b4339347488319187d366622f84590ae2153a692cd251ca612546cf8e4c9ad74c8c7254d5f98a6044471d819705c638fc031808f052a4d840834d259c9e123427f8e4a8b0b1614629c1a51c9d30fe4358e408b0b395c0888e3b032e0b8c71f8063011e0a5459a810722ca20448b081410b0a392c8c58da11c92101493d93308b0b044471d819709fe394c728871b0b092cd60898111093a126c729908f1c9521ae1258ee304890b8e9a082e28c0717ec30186a88e730c541254669990e32242ff8e570936179c0478e5508324cec39c42fd805e0852171c02f04250a5614a8283005e084c14a82e31cae0a5c409413d90d604f2171c295050603f401782e3094e12a42518e4f1c96394c726866904360b6436482fd1c724a7c435d07125490bf60178295050619a410d8c89190e044408a82fd05f6391c7738b348cd30b8c2538e4b094639341c684a91ca6393c14a80c101fa00c400f80250056322464385e71caa10441f687d7223619a418a82d31d2217fc08c8e3a8cd30b8c33485e7094639342548e53094e392c14a828301fa00bc0c9824b1c820a3c72383731abe0b644358e3885c70a541418025005600bc0c980e1187e092c720828f1c8e0854171912a987f00ac1418025052a00c400f802f1912321c16984d1042a17fe2fc85fe8ef73b8c5c9833a852b0a0c012802b005e064c71f8287051a390c720829519de091214ace3f051a3904141802f04960a5472b84a31c9a129c725838d0952394c727828d1c820a4c72380c101fa0c541978e3b1d221dec8b086c926a130c60cf86e905de391a611c5a920b5304e1678c310f4d2cd61478e408f37088c94e465b9c9e076e2158e548327393c0c9848f0f35064e72781a5032506be1138e54834b03b448f4193923e064c0ed8e3f05260694723419383b638fc728865b1caa089c0d7800303251e562038794835f076c71f8227034e394c216807f0e92460c3b58d99035e391a0c9c65b03b638fc0318193225a023c71d81a903562cd21a2c227052a0d1259ad20f1c8d256e3858676921f03ac48f41af832606bc0d5890f1c71247e0828db483b7068c0ed4815891e393a0edc10503b5204e8758e4683b738e46da865b03b51dc62168e5483b7069472381a71ca6068471d80db03b6085410987710bce0b6472b8c550ee6205462941db834a391c0d08e3b1026076c0ec8e4106760c640da895a921f35ac8c0483ba3f64472409c1051caa36d411781dd83ba39123b8ce510f36487472580db0426) (ReplayFast.packedGroup 6 0x39342548e530d920e340498065034a12240e881d91c7a3904142911101e23292083ce43121e129c24f8e571c9a08540e881d91c7a3904115880c81e306740cf9362811f064c252808f053603ec6fc408f9ca210a46448c871c8613fc88c8e391b0a0a443a4876b042e085416c82a70276066c7234071807a038c03d82290c49018e1118287121e001c0c99183230a01fc171814d1b0a0b640a54025921e12e2008ce390336483a003c031000e392c0388e3b0022122424c84931ca639342a5845e8023393c0038e4b011e38fc364802b004a018c72b80111ca63a5472180f1020a36d49a78cb881e3018c72b808f1c7e004472980250056041474a8db50446390a031c0f11c86018c71c808f1c7e314c14a80071c9617c408340f1800e392c0478e3f020a36d43e48e4e811f04146da80f10bce018c71c8061011e0a6c721890f052a0a847208091054e391c0cd916522c2001c9af8e4a81e3023c14d8e43121e018c71c82a71c8e066c1508e4101220712047ce4f000e392c0318e3901fa00bc0828db508260bf42f383f10fb641bc10982d91cce204a008c02f011e38fc00882a70afe023c71f801100c638e40ce80711c760a5407e8c5322860244720832f20b9004672380071c9603f40318e3901e24a7c3ba91f5228e023c71f819d00c20a54629914326aa0042078c08f1c7e0b6403180070af601c471d8119005e3cfc10b408f98a6001c72580f11cae17c40478e4300c638e414a8107896e4cfa078c08f1c86018c71c819d052a03f414f8c5301e2061c8a140f180e238ec018802f0122024c72080f11c99023e48f890f00c638e40ce80071c960a54111934f011d03c6251824b02fa117a047cccb258a0fca038c0071c96018c71c8061052a023c0ca80f11c7e082c721811b121e179c0388e5309323c64315814d23ea0fc41f98405002e0e243cb8e49044649ec6da4071800e392c99181791cae06bc72387270056082c7218071004a064c031816f0062007c08382d906e60b4c8684107811e018c71c81950416390c4878106835f082c0d78e42841705e472b80250056064c14f8c53191e05e472b80631c72065404780071c96018414a8489094618ac7268e4f23ea089208dc1791cae018c71c8195011e001c7258061052a390c487820b0c5647d408d84a31c9a393c112c38d0d920faa08dc0631c72064c0bc8e571c8601c408d80f11c7e0b7c723932b1ca600ac01280e1121e065414a808f00c2082c3158817006248bc38985870a5a14d411b420b80c638e40788e3f02360b7c7238e4300e205e472b80071c9600940158193091212640708ec91ca5046e0038e4b2646390c487811a835f243c0788e3f00c638e443680071ad501c648781791cae03c471f80631c7206540038e4b01fa00c406f82ab054a391c72082df063201c4170811a82f3314c0038e4b093603c471f85f100c638e40ca808f00c20a548db862b21ee47d40bc8e43195e08920bcc0631c7203c471f8179030f391416f923282f3001c0d78e4a81e300bc0788179121e36e4721417982de03c40bc802f030e046a0bcc0071c96018c017849b1cae0aa40bc821a835f126c08dc0631c72023c0ca810781fa0a548a140f1800e392c9918063000e05bc07882a918a638e40ca808f00c20a54083906f04161c62078c0f122aa1814351811a800f06bc71f80631c720a6400341af820a36d40d7800705b2018c71c8061005e313c96482131caa390c72082a7121e08bc723819b1b4e1ebc96641af835e247a113ce4f091e394a0d7c063035e361414e41af8912001c16c802b005e064c0d780cb1caa08bc1138e43097638fa0d7c213035d0a7614e80bb0cb601fa14ec0bf00c638e407e8306835f06bc71f429985be08f6723820d86f23912003c0631c720a5407e80070912129424f8e531c9a393c0ce8093034a450a003ce4f00620a7420185e700c60a540d28e51020a36d416d82991b0a10a4721877320de08f487b874f1c7e01e4003820c85b73944031829920de3614214874f05210a760318405053a41bc3a781051b6a0b6c71f823d1c86361414840b981723922148c90f25ca395211ec02f05220a6c11e42db820a36d414e906f0e9e1dcc87b8405052a0b8c16d8e4301760a4216dc405052a06bc16d807a85c7088c3cd82db800e081a14ec1051b6a0a660318e3901fa361409c429180c638e4030829501fa0a4414e82991c8e39040cd809118b2314c8b24291804a00ac0c98c8e847b099c72b86010429082e017857e838b0a5407e802f2286061e16c821682f30b4486841619b6a02e66598e5480e31dfc29b8c5680c70a5407e8031022238ec0478187017201c472b829f05560a941548e431c8e390471f890f0632018c0b08e4b09fe394c6cf8e4d1d2212548874161830e01c472b82a91c7e05841528e4103960a5400f80cb053e390c0bc934f041105e6111883b1b6905860c380711cae0aa471f8063022238ec1558e47054a390418c829f1c86243c05c80df011e0a5407e80310f22461488d82e122c901c60c381c51c860a6414d8e411c7e05e43c880710bce3cbc63281af1b6901c60bc8791030e0714721829b1c7e018c0888e3b053a391c14c8e410632072c089833b0172023c14a8b3523da082c72585f1128631947228db500e205844bf420b830e0714721829b1c7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42fa1a2c6a505a20b3c4728f0a860f05842e490a71cd90bf61b2874519d50bce1e592f085d70e1474a872a85d342d443987b91006480418f41af894206ba171c17f030a06b42a642e185c2285450882e1075e281a170ce2714210b7e07980b085b7121c2b8845f08fd0ade0ae8b370e8a052a15ac4951aed0a8642286810b9d0a76319893706390a661a0864b25fd0a568408e88852334346ff428b821606840c0427b81e609de02880ac84cf283c30f8bd6849f144c670423d865e152211bc04d010d08be0d988d88457490c63942278aee42f2112c6492061086e31d8ed8841b2a946a883550222375c184420b8c96432a104c3d512490776340903683b717141ff860483b3015c026816c838b194413b82810e1e0cfc8508482835f0e5c22f41a597264c420c9c64b0ced05860188dcc829f047c57c413d9292267208dc09b09423632003c0071d2e39dc1278e8e820f1c341c2410583423d42078c14f01e23acc0aa8dca81e3054c0a88dbe818f0afc1c240b99c6238d438d8e14811f103420f8e22810301ac031407b898a3c52038c64f0bc5009634b86991a05004e11992f68023481c61d400f8d4a1a5c180400d891e067c3f1400982160602003c0071f4a09547b2400784b209447ae400583a2370c0fa91d92215000e001800501f6390c1448e47050a39041458e57050e38fc06081051b6a001c4ef8748800f001407d8e43000e392c00182891c8e0a1c71f934d2255001e00182891c8e0a14720828b1cae0a1c71f90eb16f9000e004800501c604146da8003000e35ec0068e3f002208f2003d3471c8604146da82231c7e4d1c7218003020a36d40039338801b4c8c72581051b6a123c2488e531cae1804047400783a20014065821504ce393c72b848d0c02392a001c20d000a189400181051b6a001c114822300e238f40e88e3e800f001407181051b6a017c0048e391c8e066c0039165230a451c0068e3f05be02040098e66801b000c0828db5001a00f471e81d1000a032c109400d8006002471c8e47033604146da805f000a038c00387e30e92032c6bd8f7700f638f2003c0031c8e002471c80050196031c00380910126003c7208e4d001a38f40e992b11c9201c40128749223e02047bb8e3e81030b7c1034071800a032c0828db50446084c71f4025800a04146da81c51af5003600180091c72391c0828db50452003471f82df110d003632c80039c8e009471f8071010239247278007012239040ec80931c9a001406392b11c7a003400182d9001238e49a38e4300f61d243b58e6680f704146da8229000a038c0ed807a81030014312800501c604146da80810ea21ebc72a822f05690206082816080e3002471c819b000a038c0828db500be1f8c3a48e4f268e01c405c8e4280e3002471c819b020a36d400280e3018e03140038c89190e4d1c7218e4505d20bcc0318e3d007a08a40ed82dc80c707446b34025800a002471c81ff1c8e038c00381930dae21b41848e3b059a05fa004c00501f639440828db50ee2002472584ff1ca639440828db51c86009471f800501c6018c3f78e4f091e16a425c40099c86009471f8287020a36d411180090e92445488f9335269e082400b83ee801304146da8e43004a38fc111800501c6001c0c9800902960534999807e801304146da8e43004a38fc111800501c6031c06280071912321c16c86d70012394c27c8e51082e01c403d807f1c7a00fc0d290671ace3922004c287020a36d41118005093235ec364818705c600246498798804b001c0408e44800b041c725820b000a12940788e52800b06bc723820b0236041c725806d020a36d40ee80051c7e088c0c980251c7206540ce8e3b1ca6025c3e3813d1cad0096727811b020e392c0028e3f03ba04146da84ff1ca2394c21485a900c61fbc01241af8416041c0d78e4a8417393c08d81071c9601b40ee80051c7e0a1c0828db50446243c0c9821b1c8202641058e49007e107c0e282dd0ea2024c3d78e4d093e03841528feb1cad082e10d8e410132393c08d81071c9601b40ee80051c7e0a1c0828db5121e017c0c98395041645940498e4d093e35bc0708e47054a395c1c780051c7e4d6c464420b8436390404c8e4f020e392c03681dd0326082c11284031ade038472382a5071d08960828db500be077448780051c7e0a1c0838e4b093e393411184a51ca636748c3421b9c9e046c0838e4b03ba001471f8287020a36d4111890f00be02446ad91650bce460c0e28e49072a082c76590e91cad082e0828db503ba001471f840500c5071601f841f269106be0cd819f267906960038193029a052c1758e44827b09ec72a411b9c9e205472981dd000a38fc143890f020a36d4111811b0022391c0838e4b00da12442458e571c9a026c3e3411b820e392c27f8226820f393c0ee80051c7e0a1c0828db50446243c209848d269e1cca002c00505523ef40ee4005800a393a078c1a51c89001603581dd055a04146da81931caa220c117842b01c206bc0838e4b0bd6395c08d84a90946086c7298e4d05b203c49a9813d254a00148fa8753030d06be72a81dd055a06bc72586010ce906be2f381051b6a0774117890f0bd6395c2518e4d0e2a1f743d79307056e39041268b92834b30c40ce8e38830f104c9a44179a186085209dc04f2239046e1568e570946) (ReplayFast.packedGroup 6 0x4ac02c886886eb0dd438843298a964192047c08f081a105c20784091c31023e04783290846106c71043299fe610a470b408f811e3fd2186cf111fa509862b183b50a2634d2129c5611d8e093a102c59b0ade3cc48a88cf282e3453c0b88b1f040a408c355830d0416098435185bf0d2e161432382530a0a129c706426194b2191c2ef85ab03ca2bcc11d90ef04c10c3632c8b17040a2cb40b88b1f0c8e1acc186877d15c614742fb8b0d065229641a087110ae22bcc5c38c1486532b8c2fb8b0d040a094c36c832915c6196458b85710ade2bcc58084af0d910ca61028b2d06522b0c36085850ca605c458f86470d6637446788ad102de32a2194c659162e081481190bb16561aac2d68af30ee22b8c28e842f06522962217d0bb16561dc457185f7161a081432c8b170efa16b457984af099a14741298299182a2c0447a881b075e0f9c3f08715085d1dc610588d1119e05c458f83450b5a2bcc1028b2d21762cac12986ab0b0a194c32c8b1720461acc1868a590b9221cc97e8b0d0dae13344ab8b991cba35447dc8625993a14222d6c171163e42ec59586470b5a2c342fb8ae3041618922fbc659162e0814596857d0bed16b61028171163e42ec59582530b0a191c359830d119e23442b883e51ba20d047a385ac8bef14742c28653040a2cb438a8dec8b5b133436b86b319e2153464e818d1a52248c2fb910b22b6016c920458582e244bc58f44bb842a370c2e185de840b05c458f8205225d0c761618d3e840b199446888cf02e22c7c32382fd04070b0c33b41718efa196458b86ad02e21dc4571883d1656144c58087a915e619041028203103e214418e865f20fe2c9218ec77d0d5a196458b81710ee22b8c41e8b2b0a262c043d48af30c82081410188610f6e32647b0893106860d6c5618b0d09762b42102c1710ee22b8c41e8b2b0cb22c5c2898b010f522bcc32086ad0efa408c40f8851165a470c41e9153165505c641e8b2b0efa233c46887990d9e31f410182050b4642a40b88a59185a21446468b250cbe19d2102c79904061b3c63e883d16561df446788d1125a336c781872d25d62b0c5928ad106861af43088c8d0f220b1c670885114b219043dc8af3063a08c415e42038d9e4574672902a82e3093466f883d16561e643cd8ac30d7a1b3c63e8659162e1df446688cf11a2194c32f82fd164a038c2dc8611191a214442b88590f7220bc40e85f50be616b41028203093215ec781872d15a20d0c96982c702e2161418e479b8cb22c5c41e8b2b0efa24b47b0857b0cbe16b4592881b10a632323ccc83d16561df48118b2d0d7227646a68851185a082c52c47918c22190c67047718cb22c5c28e851f0ee22caa129c57b165a1ae4129477f82de154a129c659162e2cb43c8897710b62cac355877d0efe14742898ae316021ea457982530da600945928b1f0c224a5a129c79112ee216c595877d0efe196458b851d15c6144c58084c50f2e2cb43cc879b15860c3426286b510b62cac4ec8253164a4ab446a4253898a216c59588cf11a2094c1fd928d02822c7c6fa8dc90c3e194c43a479b898a1e5c3d48af310b6196446788d10f362c9412983fb036205040ae8df51b9234dc8cd479b96561aac32c8b17165a408c4ec8619238621d442886530b92337c52c47998f2225dc42d8b2b0efa1dfc32c8b170a3a2b8c2898b01098a1e5c18686b5119e234498183f5246e0c2c0a282530a6d1e5e09283cf09e11dfe3c88977165a408c42d877f16551e463be8b2d2046196458b883d165614843bfc7d50ca6433c31c866e8efb19642b28b168ee3216c4bb41e3841e078a3a1c55f02ee471a39cc3fb0da61314282471b823e1d0a374c6ab21251b7e3288cec8cb3453c36f8ae30e72408c32c85570ae615d42b68b0115e62c3428b83af097e384c105823a8cb31b7c57186e90cb21c5631189d88dd31b7c57185230e2919661868739165a408c37486ab0cb223e4429871b219a2bca39cc8d1119e1cce0e081b921191c6e230856b108a08ec32090790d662c7a374c70b0cb216d236fc6591f3a20f45958659119e23442da85730ada1ba45808b0d165a336c59286bb0cee19bc07d8ceb036e1b7c4bb4715837e25da374c83d0cb216d42b68b0d0ae62c0433b866f22e203ec59586b9119e234436f8977036e0384253843902be1432186c6f70dea46a41868ad102ee2c32364cae3075e2cac355902308e5196632c88cf11a2347a334c23b219d196e1e9910a8cb3164459690230c8e2c7c356864915e618e42bd88cf11a2069c2c4858f161a1574854883d165618b640f8873183e19d2315c597038233aa047c08f2009189635985ab05e60f2c351869d0d2e170c615843703e6014c243847f0ae24222063c341018d17c6369850a8bdb12ac0a545eb8b7a19542fa4261814215ac81982608bc31ab43578bb28b9f044c16b45c98c8a22a22d5c3cb1e15161e44986768b0b02448c6457f898e1efc37a86b51a3616248a28c9725f6042c6c083970a0e24f464e8f67059a30a46a245418a160424910453786060c141538178897705dc96942eb85d61cb225bc355059a344224ec6bd092f1aac8e4448986b60bac78144478b3640620ecc14521ae076491b926287e7310c862923487df123425a43ed8a4233f21eac65524190e3e00786068713158c2d543738616)) (q (ReplayFast.packedGroup 6 0x746c786010cea21d41bd927484df1c14337426d994e465c2ba87648423025c84c41f787c20f743268f28800b0134002815181ee021209cc40b111504567ff9009080e404a07ec33f066501ae36b850b1c061a7c3538061a39e3b72002c00503a201840e8806a81bf234427840638dea1aa426a8062817b227c267910480c7134c01a4061809a07e42df92ca800b0184026911d019636940e880df009a018488e80cb1b4a001403381d111064b1c05e844f0daa46446ef922700c5037e2df81f8817b0b445be406183a20184035cdb9246a19d2030c04d03a2019c002888300d6018421880bd167223942fc8ddf244e1a7c2f840bd83a237040fc4061886201ac0e8806700c101ae002888308620744026806700d6084c7a982a9017a0d2a035c1f9027e2392030d0210be1001602681d103f2037c3148061000a025c04a806b1d6a3bec0c48e5e80d70134062911d055205147bb40058782037c1548f7703a248d42fc800500d601840268ddf00ce239407e8d6d022a009c92040fd91ca48d42fc8cd3244d037e0268ddf03a2019c07e81f7042a492c06880df206a07e42ec922a81fb07447a98431009a07e405ec5d91b9101ae0e8804d00d603f410980df03f20e5c05e40fd872e074402681f7042a037c0fc80bd87961162035c397009a019c0e88d070136377c1548f77232248dc59583cb167100160e8804d00ce370c86d829b000a07e40fb826f07820f2c05e806b0946355205ec04d00c2436c31481d103f200146e181f70bf209b46ef8067185e116c75a8e5f170e062477d40618c5210c420281d101fa4b2486d8213258e43747a982a9029a018405e8fd480c3179c0308139091a115c1f8916102a23b4476b82af1dc9054698b80bd1f9104e67788fef202a4c5c24d865c81fb18a42188405009a377c0e8806705b203f47789013200e368c0a8853b03f21dd41e085db079647d4952900f0136341c48f8b2b1b823ecc10a40fd85b210c420281d1009a019c1088db91bae0854925923501a2032c06f911d029a07e41e083cb11ca116407e8139201a3efc7d88fe9092203bc0cd8480827304e424680610eea451c8fa92a51f6a3f047f682af81de0d3a108c4050bce084415784578eea47d426e42af83ee17e416c8629009a377c0e880670e321e7c0a681f90a7632dc5c38eba842307dc2fc82110bce0b643148431080a01346ef81d100ce36448048eeb01ee02f40a881f90782176c1e582af170e3d0c035819518aa1dd43f891f52006122c2e2406b8136128c22b891f00d5171607f900902a2019c8018b37201612a43c781a7199217140748eac8f1f1e3c8ac8eac966f054459b4b878782025c472811924810abe1e583c102a2364436a813301322c9448f88e52482400c181811909161f1c7a182af20162cde29a85a90cb1171626e8fb11fd2400c245848083ef1b543148431009a370459b860503ee1c2c32886a30b8a13bc1f14b7d91ca07e259bcb37167301341a54b379b8210c447b4b35834e16d2596c05303f108e637586f1173d072e0e5828d04711c5e0a9871680d701ac01a8215042613547504b2b894648d475b84d50bfd2c9625184588f1702647c0432d83560cb43c540778d6a01da58fc35b162f0cf4199497f92fe41624fed2e713f92c364ee8b0183ce2972027c04f07c527b6266850893cf41c43ae488793ce27b428989e28ecf221c3b392a495e7440c0834aa78aea120e33b848301ea11f24bbc64f12ee43d447245498a9238442a184ee88fb120c6b9847c95232a446018645154d2a46321864115211e0e78a86a31a2d145628a87828a1f06140c190f9023200c406e84030a1d2b8e35682c4907f01ec4d3431f8f72200c18f8687107d2b460d6818285231bc414841578a3e055a561c4c515852356367839511aa100a561c4ed2606342c1ca8c4c9543131468c930311a20e542764a5981ee07324fbc9f715c2188c4eb4a398d76186436e493781d224da508c5bd23c90ba62be82e893ef186460b49df8b2639f24bbc9770bb927660188023025d267635290d892ff3134701497799ea07c42f24957a1ea4712174c1770abe0ba24a1c0d1246e250a4a4d0971afd250e36b91251e91053e0a7896e926f119c2458172823f25e408f8b028b634ba440c84af0a2216c2491c78b215605fa235c4cd08d5247e35282d1238924564fb863b13f511ae235854c921f16248664625899a166c79686cf0c49141e96784f285270a4c1478f7888d713346788c9d0a0d1196634914481871a6c34986a10d4e4d72005c6450c8218f4005846b08ca3a2c7538dbd1cfe39cc14980c291ab16846be42e385c6154a468c123024a00d2467d0fd2159138e2ad84e28bd71afc2f5420d85a2083215bc109056d233635a89149193115465a40eb81d64b9244ac49123ed224e1118d9a910f124c78d4795891a1e520edc6d303b521d607c917690db15dc902483b82b6421240dc6491921205607292d48f8b0afc3e2481380724bba408c6d3257920360a892a88f33192c3cc47e18d9e31f23eec4c525f51f2634e869526110db61b68fc48f4f156c7d047a38ac222523cdc6f512ad1e661a092548f230cf4817477d8b8230da3b8c55b15411c5616787a68d93187451c46599e6e09aa2fbc0f3197d16b63558b0e8b0b13149488180885f015c85c440d824e) (q (ReplayFast.packedGroup 6 0x6600c874586b61b3c54c8c990e8a166c1ad90a5067a161c10587050f22151c0c082d5163d20b6161882c90b70b0c17ec7e105f920b61db86c52421163664d818105aa3c82115c58d04551e2e07a80b08037006c3c5421180360842035c01b00d5018e00d80628913006c24440618036018206fc01b01bd02f600d80bc88af006c22b482b80362a82217c01b085d208600d88d0900f006c4bb480580362bca400c01b12851fd600d895683b3006c0ec462b803618aa175c01b05d5161e00d8586868b006c1a2411b8036046a3efc01b1be91f6600d920a85fb006c17e47c78036359a3dac01b25611ec600d8f488f0f006c6b04761803649023a3c01b18211cf600d8cf48e67006c98246cd803645ea1b2c01b06c91b1600d8cea8d87006c74a46b78036341a33ec01b1d19189600d87d88beb006c91b42d380360b4a2f4c01b0f0d178600d88bc8a73006c472451580361f7a271c01b1b1d135600d8d6e89a7006c6c944c3803633ba228c01b1991111e00d87c6876f006c85443638036417a070c01b01c100d600d803480db006c80d4019803201b436286b10de60edc2b884cd0b36413466d83630aaa454479843b78c4a00621b1c1ab02fe1354491406d803201b4162c5710c4901b600d8ac9003217842a2806d12122ecc5d08bb90c8215ac4258bb70d9e166c3f0893125d6336c32982c3176a189410d86110e161c3c119931480db00642b483b715be166c66d85450bc20eb4422885300da178434c8bdf0c9a0b12036c54500da0d8c8c4849c80db32345d48bc91412187c03643b7803215b431243ad8c8218ec5d543ab8ca241ea1d0ce130cfa433a1b1c519088e267a18dc59b1259071e2b683a080db159c1da806d0cf619f44148ca280332b645648019038e42ec2f08adf0c92237456d824706c6272c25f854506362b821b1cb3f0a2a216c4be431b8b720b1c36182010c2a37bc8b38cc0838f2b6400d80190c92071c3f083630a26244418d43638036091c3f08649121a0c6e10182fc838f082c2f08545038e303418d8bbf178a29e4321884510a632345e0865f1ec2407459e431b95ca17841058ac9038e303425f8adf05920c6a0e3cadb00322b241b18ab5037e25a46f381c686c7006c1a3892d0c563d8218dc54506364ca43a1431b8a8a21143a188530af6323466d8b4317b216ec26142a384964bb4151872a859715d432490cd08a203cc742847d00464192164c6430c7629fa123c5750741071e0bb84e30fea4b4a00cc6e30bc2071c5d08ba3097e2e9c5b685450032336c2bd8bab0c761d0a00ccbad097e156c5d3890111fe15145d485b90c221aec5d5863b227a0b1443388610ec228f418d8047075a202441582cb0592194c00c853f0be647d495241c787b617843da84d3038e197c66d88d91ec20d0c8e8824717862ebc59e8567058e337c43d8a78848f23641a1865f1ec215741238bb716760b1c1d542478aba336c2bd865f097e091c5ef84430a72201c66f8839166d091e25f83b50aba23641b18cdb0af6197c7b08545076e187c66f82471416110c2dd85391f5e20141198a6109870b1c35e8800876f197c7b086cd16562d1435e806d1481071e00d84d3038e242c5d78bc51782184435d806d0e662ef20e3c4d30bc215742f48bb717722ed430886bb038e3d8459d82c719320d0c1d5c87b19be29da0e3cbb70b76110c48289070c82194c154920907560edc41b8825105a353c2f985f5038e1adc261801923ea0fac24c81771cb11ade2ae85450e8e34aa2f4c545097e29ec5ef8bdb0b761adc39e86530bd23d8466f8b4715020b1c84e87b08e7b16ec221855d0a8a34ac904857b106e24b45a382c70d86200235bc5bb097e0ed42a289411656208435b86d10e7a0b1c5a34a7b8c6212fc53d86cf165529ee1da86410a8a2f642dc86bb21f601b41638bcb263e2d12318c61f0c222822269c5e1177e2ecc2ae8bd30c622f4432f88d91ec20d0c5a082c719be134a318c4430c7a12fc5ea85450b7a1aec31886531ec22d041638689107218dc1198cdf14f518c6221863d0aba151469586310af620dc4968801058e2d0259bc7b11501290690c8bca8553110c15447b596ea2dec5b88b6f076a159c3208b7908861ed45208e5a8e8f20042bd82c7125a2cea18dc5bb0a8a28f43a386530636086a595c443076a317c8d882a89483194c3988b72947b151412787311749210e35d84968e5f15bc6e845458dd615143768be08d332ee49098bd48a8b1bbc2a286ed178515162cd8a99147908ae781868b0d320d6c397833d1ef6210c0be817b0ada153411586490a8928f637886ed16f127a62cd8508923f1924827488b87864a4a43ac20f2435019e32480768037019c00d479f8ade34ca3c7c48d07d51d9631e849684c31bbc942406d8c820982033c06d00ce10e234fc55f1ce108a61148df08cbb131c5ae42438d520cc41214489867a0d6c87e84888c9b193432e8c450c422f6a32ec61b0c2a2f52326ca0d147a184c52045c58d761af44f444dd8d4a1a6c35086a70c163a648aa44d397a621ec53d449b8546030a240c2c71579115e35986f71ab2439a1f8c6cf11aa142a1b8c5c303a2177a1a7c3710e890bf617e836519310d2e233852e855325046a1920882d705ac15442af80960212083c1070ce10aa6200860100ce19d407c829b010a) (ReplayFast.packedGroup 6 0x1e04503404f809e019c1ae835f07be198405cc37b0ce9019e02781bf009e0c2c107806705860aec44180b9036a038205cc20b0daa07d4027830b21c6220c330866f071e192416f82e104ce28041ed80b90c0a3dc40ac813e817312940b580b8827f3dc409f815f15810b8636a83f90c0a3dc40af8438841f013c0da86b5009e1b54441820f06ba0f7c33091db0cde0b8409281230fbe181c43a860505ea0e7c41043df910606ec070420f809e0c2c36a888300ce0edc330838f041e0f7c0ac882106060ff48aa43df809e220c1858067076e198433782e18e163462033c0730709013e033812b009d019e0338573166a019c17083c391062cac0c742e185c2220c7998fdd0cc20eda170c04f02c2019c1ef81610ae61ad4441818f1676070484391b5024e17d490f9311004e132c301406780ce013c552810b041610341df406780ce013c09586490cde198433b82c3035e0d7c10588830aee0b84872848685c315dc35a86d500b213a41e190350bea31dc2ff830080cf013c8718b9d023a1aac1058a8f088a099c35c80671402212442888530fe61804311861d05c228c48638a1c80cf111403390e304ce1ae410580dd173a013c51e8a8f02c21f2422c85af898e15bc14a4445809e019c8a483fb090610dc22285ae80cf013c033812a82631984200860480cf131402785f121c604c40b0862d236a198c03385a48cc7058426289551106033420083631cd21c2c276462d809e04c426290e30daa220c70f91df0a0a051c2008127076e256c97c460197fa21122f8c04f090604aa2d7d2251db610da241c3fb098a469c41d85f0835f220c1db85af01c1013e0278649110645c433b866f0586198407081b9009e19248b886770586220c337866101c20d7c32981af21c61b54241826714021f542bd81492572143430083088907013c3248677058606961fd921e809f082c241804f059a0d543168589034918b60148c97077d013e241820b151e06bc87186d90d56220c5ce86630af6248c027858f0b26099c1db862c8cc7220c43781c1037219843314b47910619d45a2c1b9076d120e241820b151e06bc8718be723fa099c500903a965b32747dc4011965a00448b98cfa9687220c2b685b5166a162c0e080e1076e49ba491c5690ad6420a483c0c9019a1692241c1af07b60fec8d380f7243d06be0d78d20877f0b341aa81a4835f082c69b8907035e0efc324857709050efe48383bf04162a3c2bd90e304ce1bac3558d191eae155c491866e920f0efc36a8883098a141473e8f5708022d023e4d0cf120e0f3e311861d13a90efe6908883077e0f3c2fa87391a6e2d0c3e48b2b83820dec22386748f933d343e48b2a96870f2469b92db11060efc1e785f5004e2cae1fd88cd1656380a0d2caa51aa243e40d24b41876e19da59fc6b50d521c042774b3d889a1e4a59cc3cf167210ea036c6b500da1d8259dc3cf0876012c27a4b39809613c21c7c6d5071d2cde2a687070d512cb6512861f18392cae1fd8883028e452c3ef4b1f951e40ea1b3c301060a0d9c63c4891868209fa267c7050ced0be60e0921e809f220c1fd8439086622448a58a79009e111488e80331022133c07c806b23220be43ec4af39106038407d8674959309e4596827c958301743ef4aa18d4613dc302426784ce188c30e8a3e94f72b040b840b99f4602e46e78f6e87bf1f741ef45f98c0217e42f8814905f21e6c8cd4a018db229ec5e3861f14012a064ad85b494f7188c30e8517143929e64418a78947b45d451e4a798c9229de2c390cc87bf0f7c77f4a618d4613ec5a94a41885e13ca331c66301c128f656e861d162525f61df803492ef24b42548f6092af051c03549438b1245a2491c81f0ca621cc7914911841e2d4a482c6eb0dda3122468c6ed172d228e1a1829c90ab0fec98147b78ad215ac5d046258c4a1b3238dc51b0e350c7e1a4927d0afa05dc18f88728f67159456e477f87523bfa3bdc5690aca2ec23a1c01915cd1a1e31d928e8d0b08c43e245d1869240943db88550af64b4c0b78e1e8a7b15a42af8bae8a0f36b412443ad859a06c40d6877b06110b2687c8308846b1ab43a040198dc60062023c35b067a1b4449680471ec1006600c8ae481270b0c33940678ade154a023c5471aa10066023801921e20cf4488835b11b2082c0338adf120a1514355884510a641fc5704067a1e215cc1158791261a2d740c080090a0d011e56f804705922b7c02386f300320d0403383ac808f011c049892d0b362b6a049c04711a22b7c35580190a8a024c5648add0aca21843db8ab5058e292c56d84c70ade05c42dd82331a3a0c8421e877e8127006414c8ada808f2b7c35585451592248c1b0892d1ec223642bd8653128605dc2af886110961d0c3d987b7104e1a14343853d0642024c023893902e1011e34288a314fe29f411a8e590c223ba426080470ba1250e496864b116a161a491cac915be1aac2a281770abe2ad443087b725a60d0c46c915715c1244631c80190de601dc1d680190c721bcc03b8ba70c7a2f4a486c565092d1e0630c8bd08a7f1e0429f490b8d9e338a484c23323cd241e2af856b174524162b58565174924062d080e091ff23fc480846708c63a6a480cfcd08da3a7247fce9f1fb211a47e748e586c202741b248d1a50600622c6c1ad0b36163245ec1c10d89)))) (q (q (ReplayFast.packedGroup 6 0x1a5c52047a186ea049a33ec4c513bd1996376881f19a218fc54543998416004404086470cca0e7c1cc80330cf90e660088647010219941cf83990cde3b2c706858f11e919f601181f3110119968ad90d722b6191c33b91c12216016c36b85bf02621acc44183030cfa32ec553461798fe15bc332850888df30f430c8a36810311bc040861707f303341fc43a5842a48d41d247818c8e220c2f292690a71185e00886170d93191c70646658366477a237c0110c2e0204185864711060d1423746319842186451246178022020410586058c8e23dc1e8915b0daa07cc1b888a08bff113469f45f18862001477b45e19512144c54244ef8c7a05c2206c0ab23823d6a1efc5ab0d2e1a7435182f31866191c359820b0cde383461584a721450dd636b92788607191c78587a10bbd0ba68da802883b7458c13e40818022178404041078bea2fe2040c01103b60204318860506ea0c0c10586470c5a0f7c35585f10d461a9434b85c3020e0d0c17d835505d2331c08488f31a6e13bc20685570c2d0ba600885c30d2e1a9434e86a30c8e1acc44186630f8e0ba22f8c6471e16177c1ec91dd198e049c2aac6d7098a2cfa181c6471eea18b4359888301e217fc7318f0b0bea13ac1818d3f0d2a320a1bac0110bc202041058375233247640408375233200440ed86310c0a1994323839917ce18b41ef86ab0bbe1a9434b85c1020e0d0c17d835511e632749248555081a185a1bac01103b6020431886050cca191c1cc862d0d66177419386a50d2e17042e181070be20d5464e83430d2e1b6428c87e517ce0f7c35592490aaa15e42068375117e185a2aac5550b323832332c6470c5a04ac07842e98022191c7ba88830cc6082c8ee86b30d56177434e85c30e7a10bc083863509e60d0c1aa8557081a185c30c8bc917820ba45bb463183b60044323820b0c6117fe35285fe8c2f1bac4ff8a0914160fb4501440d8c46185c20689f905d228aa331c8830bca177c1ec873c8c630c2c23785f98d4a17e2316c23724f61792302c6050c32188c4c4460592ba185c4b041078602085491a82bb020d17fe34b830283af0f14785408183ae00440ed80810bc30e0c69f44aba28219ba040c01100f6191c36c85190dae1acc441820b0bfe051c2f0823721ae47743f28605010212ac303c37b1a7d181632385e11106177439e80530c030b6c883847e8bc3220c2f283c50bc117fe36b84cb060617e68ee85de87bb2ccc69f4303860a0f7418145f1a49648d46e181068a0b170c41041d78022076c0eb44cb8b8225fa237d24d06e242fa222c29b25c11036311861714650f7e9328efc83af075c1eb83c50616051432388830bea1ec485f83dd86e2492a0ebc30b0c8e4bc42ee81d70d4a49320edc6d90022442c8ad805b0b7e1b5432386b3110604c41ef81db1eea13143b0903506be2d020edc6d50d660f741cc881103b60ffc2fc850487bf1b542df81312216456c02d83d3078a0f7c28c840d046e1f92206c8832216456c02d83c50bea1acc2df86d50c8e3a84913808114c20c14475931087bf220c2fa830b028a3444400835f07bd0fce2cb872c860f3ccc3248307154d02be47080af08750fb631e84431bc10e7e799864922822a9a1aec61d21210c1e3298e2485f3429c913426f9346144c4cd42678ada1c420d4c1a90c22187c8f4852112c106a61f9852104cd04fe289839f106101ae308861f23d2144c50f404f9bae369413c401180d6354402780671bae0c1c008813f0352129c17c41a9809e0044035813f037209ba008c1a9002201ac6a88aa5009e082c5cc82cd0dee09bc25484a3094e438436b8181099a2cda137c20b1aa20a945528883076e133c023866a8023013c0358d511bae0c1c66f86750cde0aec161870b0c920914010802f0162049c68c80108353013c03583551aa2375c1668aa503523172008c04f1ec20b843758cdf00d635446eb830702560ff41f9826704de382400883ed00061914428846f152e1fcc8634307859a0d548ce42f58ad62fa2035c06b009e220c03381bf05ea1ad42b9818f0b0e1bfc18342f580d6013c0df888305ea0d74315892c86bb082c53c82e107fa0fcc137835d0a3630641cfc61914390d762b586b90dd60d7486742e185c20e7a17ac06b027f19d415d866f0e1616d459a858f15e502e637888d080d704fc0278067017201ac206820b05e9103635a88830de619941a783b70cee1c2c18342f5809e019c3d480b905ea0e7c13783f304ce14842b18b1e84cf099c51843f392be18644d542f58c22187c8f482e107e60bd448c8960827f013c05c813f00d6220c105840d0cca0d3c49683b70af6166c7ee8999181a2a3c1fe8b130d56095a206c04f041602e409f83fd073e083c2b28a7b20750ff6308861f13ad0d763228a54817301ac05c835d06be0f7c25384a9224502e6035804f01710fce308861f0c8626fa05cc30b07e501ae05c806a87f30fdc90f439f947e1864623426f97fe186450a406b80d6013c7b0866f0c92019c5ce870b0dfe18e4137839f060f1b5c68c8b3b060e4b721cfc04f002101ae027867500ce0aec13781b500d60f7a1c7cbfb05eb184430f856b142d01ae44183f7028a43148a5806a85c3184430f8a4284cf186461a420fa3d22c4a008cbe7027e40ec008413f827a1864308913512bd019e36486310d92) (ReplayFast.packedGroup 6 0x6ec17e438f8262069403587a90ef60e3c5478d870e3d01ae057806b11060d6618e82fc85eb1bc437689fa85b7191c17983cb0b563f748e085c105b50b862b482f4841f1af4462406b80d602bc17080110db206fc189820e85c31654876420f9106083c402866d168d083e4418b450ced01ae0d282e1151e083c2b2806b0f7a1c7a170c0af1fba220c42d425d8c7e301a09fc5391e1502be09881a5027e0fe409881a5027e06fc1cf80af04ba04ac1fe8e090fe909760c788830b0e1c340e08573166a06fc1e180110db2487c18984a5076e0e1209fc13f02620f7c12e81a505c1097609f81a5026209743d4835907bf4a541e68d230b86217419343598dd61aac1078797151e207c439846507520f7c30c861114760d642d488e688cb1aac375886907be18643088a3b142a0fb451443df93ae187c58e425d87be04c409f83cd064e4a542e18011034a2dac12e84650aae12a2232c6470cc607ca1efc131034a04fc12e879700222dac254425d8c9212ac8c9422d8dda30942898c4082fb30842898c3c827f0694232822d08ca04fc19e86f7034a04c4035864707ca155c1ef857902fa47742f086eb0d56207c4308873106609746a3817082fb2fac93487810d4a05f48a6425d84ba2bfa237cb610a262d5a232c1a508de128c5f38c0900222dac66b8465148a1812251c1310c923f74706866f05c2128c3d3446f802206945b5846f17ce12a681d883b0c32119450c8645138111be09f833d034a19247ee91711c1a19bc16184a90946129c329847d0ae2409c1a188cf21f21432206c053081909be89a826e845b11bc2898630827f04c411681a500d6191c706866f07ee12a421c90550a1901ae03586d9027e083a116c1a5045a20c241dc5ff08ca301a418cbe7173a00445b58668845b06940088b6b026219247ee866f1c1a0b0c32984a308fa155c2b8822d0f4f0bcc1e591c108fd08b6170822d0f4e40ea403c143113d1f662b4856b17dd1e5e5fd861f0ccb15ac2b28a128c3b1874533863b14d1187631f864316cd182631f8c48845b199400886d90c1208b430e863f0f2e433c30f88868f4f1af40088849204e213c1a49025122a187c5ca92fd17191e5e5b48b5f0a2640ea312c33d0c490696098919503490d462b4856b169106be36988a0834b06bc09883510c3e1e5c5fd81bf038206923cbc7a914f215942b48c0e86a304c41a8856b13990d4653c87a90ad2159450d41af94f606bc1a8861f14a90d460d789ae845b0044533861f136106be38f81af03ea04c400886d90d5620ec057835106261e5c30f8831103e21444b9903d1f96146c7358b1315fa08b468d86291b6d1e5e09887a7100e1aac40f885112b23f2c4e98d1b0c52469a1a8c131035e20ec05780110f2e187c81e83510fb120c637886ed106219923eccafd0a2606fc589479782621e9c00889cd01420d462628797113e1c041a88c948f2f1ad444184c507f61e5c44f84dd02821f623d3c171139e275428989cd13a61e9c5a189d090771c7c41d8d87100f1bc43768665100e27ea41dc6bd0c3e433c37886ed120a20c65cb880786b623623dec6bd219e1dee37681708e3f00444e380110c3e2afa0d7c1311fba0b0c0d781a48ccb1bac3769121120906be3248f330cc23f7416181b5035d187600891f316a918260088b670c3e27aa2ffc6450c7a2aaa239c589031d04c609889f688cb1aac424866510a1096e0a084ca8263082c098825a88bf16bc69b4419883229d431e8a7e883318fc3228baa84b7096c30444018ca201da1eed2391c1610647e943cf9042346212dc20b079e04c612d910b07b2456c44186470b7e1ad436984c51a7e04c45998df723ba331c2ff87d88743157c5f94359937a28ec50a86ed08e50c4663a81c106c90c0e26687d884b7096c1058ad90c3a456c885805b0b7e0c4412d861d22b616fc86b830306b2144c53c8adc86b318748ad910b00b607cc0e8825b0a8a0ea42df840108be1dec0b88a4b0c7e0e8212dc20b0c3a0d6423286230c3a456c940801124b207943558a2507ba278c51089b713e21ae41a480130c7e08cc16387bd0f821e2443d87a510f2155c12d871f07ca0ab4329927e88cb188c2324359a2b6442c02d85bf0623191c3598dd1067a331c8f791dd21ae218c58b830306b20c42232c20b0c3a456c885864708ca016c19e86f70d66220c66391ef23ba1f6483e8b17099a06ac5ae44658c3a16fc369813122b600444e3880708bf191c66390d706062a9c232845e900f18749408171135e27744e488a513a5076e0ed82788c13272c30f8ade8803198420086088c3b201c30e861f1395201e56f862313a91fd681e80028fbf0e143eac1b5076d163e6eb858e810315a42b28afa8023020400888830f930d3c3f0836f063a03823e3c4d106e90dbe1b786671d4901b61e3806c8d930f4c6bc467d8b36327a316cc9722a2250a302c6eb0dda312a2f8c64f0fe901862ec80608b1f085414d827887331aec556406d8b7e0f640364081802202041cc88830c0a201c2c780110c8e0e6447b86d522b617c48d3458f8c8e13440a389330b1e3832302c01101020e6430283f98d9206fc1fc4399810200441cc86470cde19dc2b986b3037e0b0c316867d0d92128c2268c828cc7007c1ec87c70cc519f632386610cfa06ba3e3cf750d66220c2ee86a30d3a)) (q (ReplayFast.packedGroup 6 0x171427a89f5157a2ad428e89ba93eb13d42e2806b0d7a1b74428883513ea27ec8ad87c5053227e411889f702e218f42218fac93eb26cc2e289bb8f321f1415f8e652592088a4d9c4f500d63ff44e989cb139a1b8442c881d23ad17162e284f5140a01ac359864722b61cbe4fd89ff13f2191439745c589ea2814035864722b6171433286ab0dba21444dd851d0a8a26ca4ddc9bb103e1bc43778a2713ea0cf497f4a0580d613d448d823b0ef51cbe35d891b0d5628e424b885110a6151428e872e8ef71aac37088510ef6207a397c91b15da39c41308acd0e5e2c1a20cc51d083127fe525851d14a526ee92789ba936728144d985c913fd280e3bd849689eb069469f8a030ae603e4044888d09ea0212503c73d17d5280e69f81bf0c8e1acc2b986d9062628061a68c8289eb049427a48bd837222f21bcc64f0501070632786b31ba20d042fb81b903820de40388cad0d4a0cd22c6c35b0d9e2a642c68c9893f72bb428e8ad693f32b8428e8b1493ef2c1c28e8ada88e315ac23849f3924227424a1c6d90cca250c374851d146d279607b888c9313144c4c4450b8dae1aa428582ef004d270e4a682770196092a312c2c91dc509061208624937327945168a2f1372004c4f949b79bae46fa058c0b1245e270a0c3c187136e2a144908a870c7a2a724c6cc092071137626e8bbb0a362632464c4190a2e2a121d0c6410c8626d20d4d1c3109e1ae437581a9151e125a0d4c3a111920b842e881a8937b26f43228a1493e30b945314659833a196209ec13d207127a60678099018a03440698df9223a27a2031c73d00c527a6441809513d104f6421813c93d718a421c49e9800e1b2c955495f9cea088c4af446f88de40e24f1c6f31b5a0a8a237c46f092d277e2b5855f17ed273e0f389a0843b3e7c7b99267043a31b47e149c38f1619ca09fc73d027d270632391af05b526fe06e817e936f2a14322863f12422fd24d8c4cd2265020e06280828d33229c34c43f98d5a31821e1c1cf03fa1caa0d5c183035606b439641878d56338436d83c30ad20fe4428403d807a061a4d5c28f051a3e6a413d1d3104d269633d89a088df1aec35e846e904f30143228aa88fcf19ac33943a78d4e0e9a26dc84b1a76384c41384da8e3b2f1c7828c3882731bac38e4115822a1f9c4d28ffb081e3fda08ac11502723fe42088ff4934b106c2049006929b269413c48a7935626c460d446b8b1211aa444c889129a229a4d8c3af0766300a4d5c3b107662fb247dc8af046623ea133c6f504cd268e2af856517e12686356913a933748fc62d8334845b1bac11649898a3626a2481cb6b0db923fe04d809511fe240a1f0c3e10839260629987aa890f1c0437a86ff004e40d424348eb930214221f0c8eb07c114f628b853d1311265e1ca90748d1b14d4714442d8f561a3420ec997083a10b421084271c31265e20e89970846106c71649979c3a10a47fd49898dd213724c0c0dd13c125fe01883e092c313b438585e292bf26ec3c089c292030eb4038441d9202257c20e841f1c65257e71584252025256e32385c30bc5250e4ff8a0d2566283a491c56b1859104e2098dea923315cc83c41539f22054c78049178cae0b740728e9e88273e2c2098f8e922b4bb466f49019ffe3fe42158e1a84530aec1bb8245162d088e1148e011bc6088c7b142299f0608a47a748f780b20f823adcf4b1cf609547bc4487890e1d6a475c3950f551abe06580db0385098e13191a485231abc14843dd87ba23da186c30d11d63c9470548f79c1e3f7c2098fd4874f1a941d348ed8ca241e2475cf07080e3812472cfd71f2e17bc7f2453d932e148c29e41078e7a041a1fcccd107f118162b5860491a315ac2af8a86919315ac5bf48c58ad2157c57c471b904620d44a091cb24110f261e4871a8aa7131c40283970aa5048e2428d531a2e048c092873c85431b74428885310460a82452c4cd0d9e27a2450c6f10939221e01484cd1bc909fe04c809504fd22063d4857f8afe3bfa165c90f059521e62de865523c921d632588ec90e7158c24b486fa346247a436c69b25da0cac395486b8f7e245a431c0ed00f120ee2b5849c89971bb426548318c7a093a402c4c7248a387a3fac6ed092d1ef64b6851312e11dfe3bf8d568f4f16fc46647a390a2208c3bf89408f2f419401442a784324b041538c988f03159481c4747887a19f238fc5a312010cee435833a8e37352466283a3031d132e31f88a8875b16fc26540938c92024a1b4c36907591be63698aa08c9b0d6c472406780ce19320eec67903b9126e2b888c883af17040eb432b8656126a366c4c910d9151e19785468ac31bb467442538a26094a150c6ad0541093e2b0824e86db036c1b644bb853612ea10dc6ed0435077637c81dc8cdb4cb43a346638c761e8a318d0fd0d9918162af8aea87c701641f145ab8d520e6c274916e8aa319241a38a7689bb145c29189a086071bd4749830289572e7481c44a98aca2992251c06b0de219e434186ed17121c6c4c04465835e46b48d943a18ad60e821fec9d30a26273a1fcc55f17c90f7e55e851315710f0e2b4915e871f15bc99341a98ad62d32035c20b00d506961e6832682f71af435d8b64826305ec09885510d4e37ca098c17b0aa502be34984dc80d701ac057928302620694057806b07be220c1c781a9073f) (q (ReplayFast.packedGroup 6 0xf1c08341c1819e0d7c3ef41ab830e085c0d5857322b6092a0d5d15b0ce101b610b814500c70eb45f540418382085c020915b00c501060e08007042e0104124887f03561314036824b0e161e82036c5bf00da25820d5c6d70dee0b3419e81e30f4e06aa124c041042e07041248d1b0fba3bfc1598127005601b2124c573154a06e432e8ed325f244a2020c217038206d40df80412606088c8a8845e83fb10645444041861601020e0c1870c9e0d0413c8007042e1b640fe8519038249a448a41c18c9e0d04140835503820e120fec64f06820a0465381bf1396051448041878db2001c4d38217000e232403581bf0c5a1374374853d0f6d001e8ad8007057e061a0f1c6f7059a0cf41aa8d5d0d2e2fe20c3c007042e191c0c3836117d612ec1c1800e830f078c00382c30112191c0c3821700d61acc12481fd0592155c50042c9847612aa124c6470d660ddc1be92ff1b6221dc01387110aae092435c898c849308ec67041e3842e0c2c124926903c50a9618584b68493085c0c38671036a1d920fec33d06aa354455292ff172643e417f4187800e0afc0c341cf82563edc7b98eb11de609546f44187842e001c0c381cf0c8e49a415d85e3042a0dec0074187830e085c0039199039e07f416182bb042a0dec0e181a305fd078e1b08f61246a078a0fec1cf2332001c10b82bb042a0dec62141cf8706001a0c3c1bf212e073c634800701f60e0c1bd838123320ea4930878b042e0b6403586b30c8e0aec133888d042a266404f8187089a410c4968fa91f8e0e643ad898b09623cea0f1c00f17d5073e00382171aa243cc8cc895a800f456c003406da4f616fc359879300da073c16781e2839f1b540fe8b930492073c28381df182613ec988400b859a1e6c1df4007800e085c005864f068209e414080631ec224b44bb82a5034e1142031c063059214c4327834104f2031c3bd895b24a114c6185864f0f410b260df82b280c7193c35986f71232193c1a0828100c61a5c0389253197d002e003821700160b243c683610a62092a3c6c2c90f1a191c3d0478d842e001c15982c98016001c10b82c9042e06d400386710ecb2b0c2b782228ce315cc56142c986c214c45614223898a1b5c0a291de83570c2c1668355154a26dc164856f0495002e10b830b000e01ac36c86710f1a1f643b2892d0da20d841b786f30c8e1acc18587ad0fce4bfc4cc81ab05be410c26280f725c239d44af8223001626d23f3c1cf0ce51d96387824b042d0e663b286b90731092e2628d1925f2092a3ecc2170616191c3c687a08f5b2a9402387a18d5e41dc3f3478d842e0c2c15980068ecb2e74468823b092d19c632390c924bd0ace68d87dd098a092e0b087a083d30d5492840e78496018c34b85f700e1010619e83550709001e003821703d20104327834104f2092c0f680e684970c2c073d2690d5e092a020c217000e07a40739269049207b416f804083db49a492686a517d5039e3238217061649a4124804111c21792020c12b0b9639d46f480031d863b3c76a804103920a1407382b30f5a1e340f641e98dae0cf40f4864f0502018e6a8823f0c9e083419e8ddd06aa0b34359858f1eda18941848063014a4a820f4c6d7154a354419e8355059a35745c9830b061243e42668d5901631abc12240078c8e001c10b86b30bc61a942e181e901620d04820827881631acc10b80070bc61a9434b869d0d4619c429b8147000e178c34e86970d661a8c10b86a50ce214dc0a280b08ce319c400386b3042e178c35281e9061604ac0588697133a060c2c9850e816319c400386b3042e178c35281e9263e04ac2f185c10b8601ac05892530112017401a8927111222dc47e46718c5a085a0f4c33d06aa099c1c2833d136e1d92003c64723320ea410b806b263e18b443b9253111a32fc3cc81e90ce20e945cc86cb000e061c4e241e9842e4c7c323862d10ee46641d4806b03d2061c0df927b16521aec36d88510fe648f46fe84e1a46a19ca0f4c217263e191c05886b30c5a252436b9199075201ac185927b0f261384166824903d1138643b86a9097a061c3ec8b290d761b6c42887f309c22c120c3c6b911f221443f9818683d339d46f48ed51b8e3b0c0f48ece939714644a4830b25e91dee1a085f705010bae1b086d105d51d961668355154a43e462e44f5a5322732235c63d08dd0fce3768764842f0fcc27a821715d230048ad917d00d6293c3228a0287e71e641a8c31d197e0c9a10bc21706a2145c2898ab507e62af21a8c217156e05c431e84f506a21dea10bd15b24d2085c235823b02e20afc3cc863d194e1b2c4e649bb80d640e23bdc06b0ef511ae03584f522b649a410b846b137630043bd49bba2b601ac2898aed13a62c5418e8327040232fc3cc8e830142294a333c6e915cd11ae35e92690c8e01ac35989bb0db621443f983f30cce27344e583af13e61bd42b68c971ba241e40c6846a8ccf49a4333806b09ea300493489bb22b6085c32389f5057e1e64653822293eb02c445b8af714ba2ca405082011d0126ee0b8915b00d6145c1f989cb15c208043338ae7238640fc2f543f3a2b6191c33b8beb063a45c4337820b0d2e26cc335864d216e0fca4d9c4a7037e487a333d2150e62199c416824b0f8920b63989215013a22f21f9c3f3105913d60d284f48b8b03e414044f59366) (ReplayFast.packedGroup 6 0x27940b6431181b6037433542c993122d8a14ac59f1e1908ae3de851b0a422bea114c1f501cd07b632189ce83bb05dc3b8411b80d607b414a865103ba15dc35a907b045205c431d86ed023608aa14ac22903ba1ad40b8863b0dda046c1158295067a16343c84295845207740b8863b0dda046c0f685cb052a1af43d48abd0e8614743c0429582e218ec11481dd03da0b242bb863b0dda125c36e8d57227e21441d484c7106a2494667843d05290b26376890d0592294a115cb1b205a2432114c1dd25060774114817083bb05c4376863b0622077418a81710c761bb408d83b5068e2c1411588c5092d0efe19e835b21fa1bdc112868b1e0618ac395434782e2077418a83b50ad218ec3fa41dd83ba05c431d86ed0623020424e83df0f022af20eec1dd03da0c441df86bd03ba05c42dd86ed023607b43568b0515aa0d1c1638689097e243c5884311823622cc1888ac683bb05c41f6863b0dda020424e81dc86231f8418843ed859607b21dfc6510aea374c45e8cde83bb291c1ef8ab3157a190c37887808237470c0b8811b068207b432881dd10ad0d1e1a0865103b9046e0f6811b088a10642e5834707da0efc22fca7b0dd1111608d81ed088a106687884192386214437586ad0102207a222d1c310a2213c37586ad068e0fb420c92e9103e12a42e88565152910662e58a7a87db470c42887b90dd61ab432188a902e2004c55e4347a386214437586ad068e29c4537863b11510d1e8e188510dd61ab432188a91599046e0f686490aea0fb432980930ce60d1c23e811b238621443dc86ad0b961064222869f02ee217c30e444582e229440098aba82370aec08d4419a38621443dc86b90e261bac20c855f185a1ba431d8a70883329b45c8917f1371046e08d802887db07b42ba86492386214438d8170868f06e41a385750c92024c339847d08a60eda1dfc55f0aca2a6a1d0c031030107b61d083bf07422adc35e80e703ca07b436e43bf8c3e27320f6c851104607b21d0c06b07410ed635e902d242a2aca1d0c56b0c82039c0f281a88733246c24b406d80da0ae21c0c3b509c90a8635582a10cf619e43a0437d89de2bba111c6f1134106d60da822286eb0074070436983be21b21a8c56f0aa50c362b7880485ff00c43e342f58992222a170c6f52112116a159c6ed07d9096e2628616848b159c2d842438abe14fa116d1ab0485061e2df825a808f011c552414f888a0c22073c06b0416061c003824501ce053c8718a8f045a0acc33282f51086275a159ca8f21c6246c81582e105650b261198acc8567210c52b422da1c624b47b086d1067a37746a88aa506d2083436285471f320604383867c829f061c98f80e7830e001c11682b31236053c07389c91142271a0a7c22d030e246c12282b3029e0b24170c1e703510b2652386bd092e06a437881e7149109160c38007048a0b248718bfb151e280c35d8b1c859309140c382b3000e2fec52a8aef157e2b3c32288a085671b64124c35b214a1b3c17e848903760c4a122c187263e08b641681878416061a114d02d0efd085e8dc92fc83bb0afc8dc8686839f194c43241a983ba269424b4187800e061c0d481cf0022277458081dd15ee209c355856b20d207b67958170839f061c0d481ed039e00448e1885110461bac10b89cd0baa30b41d488690c09085e8e188510dd6248a0e7ca4d0c8200440e741ed830e06a46008011238621443758c2d149a293c32092e88353001c5918187000e004435c86eb151e213424b418780d6061c00386ab0352039c4ee86eb238607b442841a9800e061c0d486ab04522c040ee8a5d1636085c42885c915ed08a60038187045206a48e188510dd6246c6164229949a001c0c381a9029e1ae4375887314a506a65918aef0d721bac0d4864510e62c4a0d4ca9f0ac6299c3758a8f0939061e0d48007030e27720d4c1a904522c04003822d15ee07744918851042d08b658081dd104e29ac41d8a92845306a40038b22842f40b436e41a98352001c10b8a55029e30043744217a38621443758217180230b210bc2e10dd2191457741ed89ea274a0c3c0e7238621443758187135e248c4e641cf8dd215ac52641a98352053c37484730c0906a62b986b5000e06a48ff8187909a1ba20a7c6430c82293209ecd091a4e087c64040e7874226f206fc30d11fd031e0a3853680db01444e14041898a037a007c69d0bc5002e2738921029d001e3038007034a456c0208007042e002c036831b0af21bcc3598647063a0c9c17e800f07a231dc4f4400b8082002c063822d17ce01ac1a887990bc204f2005c04117ce085c35980e7030e16fc7948f850c72002c25189ba830f039c10b806b030e0d44934836f0f3209140e7418781ce01045f3821700d61acc3238beb06a249a400786a50f320b2411487ac81cf01045f3806b018e3ca46d586392071031e10b806d8616003e3238beb24d20e940074041800e085c98f864722b60c7433789b31c19001e0c3821700820d84003915b0f8a031c0738798800f456c3238187042e01047b086f3000e01ac35986d903da01b443f81ab1a4205844aa8ecb011e2b74290872f12b907b68ad8519061607b20c3c217263e010602082bf030d07f628e8248835713141e3837503c5061e0c380070356456c32381fd00d61acc39789428493148c4d441e387b2))))) (q (q (q (ReplayFast.packedGroup 6 0x39ec0c48ec5021a00f470f812e80df12fc2bc839b022e03240bf83311ef202441968f87052600f47c9819f055a09442b68f8f007a3e4c247839b0d4a1a6c35384a701c6344c68a806f00be00e432b893702e637f47c6846d0a8e3e2205fc39b0d4a1a6c35380cb1a260934128822c807b3e3c01e8f89017e03dc6f592890e9244543b587cb0f2a3e2c27f8f0102261d747c38f1f262e3b1416ec28b0a5a152c6ea8f8c817f03dc01e8f891f1e37ac05f8f8b019a032406584511cf611b41f740bf89fe054a01ecf8f007a030405f848d1f1613fc7c88f0101ee0e6c352869b0d4e129c07180cd0192032c0628d131bd611442718e7b1efe22fc01c871711de040c12682511e3e08b61168f78807b3e4401e839b01ee37ac16e815302aa0bdc49e8ec485bb00f46f581138736129c06680c90196114473d88150e921dac0898f010eba0cb478f411387360bdc08981bb18dd00f61cd86a50d361a9c2538f8f019a032c0628d131a2a3e1c0798e7b01ee138c6f58f7f05123e4416e819703363c7c78084ff1f1611c440a8749222a1e3c95283871f1a102c2a38461007911c60a68155247e3b141668c8a85bb37ac01c8f7f011a129c071889305b90e6e25f80f71bd63e442c68f8f07363e2427c81531a7a11c227cc5c5018a03342c680cb09c63dfc07b8deb094e13e21cdc5c5018a03342c680cb09c63dfc07b8deb094e0e6c27cc59f1bb510be2458f8c8737171406280cd0b1a032c27180f71bd63e447c78d131a2a054c0aa8ec50212140427f84f9073610bc01e8f8a8b8b16347c784610b890fbe7c780e307de1fbc8b08794807b3dfc7a5803d23c63ce2299d1830a6517162338f8d08da4b0c7c4458d9f1e033406480cb1f26123c07b845101f637ac73d8f7f0b1a129c7c780e31aea14ca2c6c58d1f16032406580cd1f1e114473d84610b63119c8a88f8c8b1b032406580cd1f26114473d85b11f1a163406480cb019a114473d80fb1efe167c06480cb019a3e3c2288e7b01ee37ac24784a701c624fc29745b19f1e03ec7bf80c9019603342288e7b01ee37ac25385b1263a0d2a2d8c0cb0b3f093412c82511e9633647bc458d9f1e0334230846d1b2a3e2201ecdeb1bfa00f47a5457981f63dfa2b6c0f71bd514ce4498812897f03cc73d44a79f1e3e44243c4271f2910462088f94884b10947ca447189fe3e2a227cddb1e7209341288f4b085b33747bc441d86e246b20f4c1e907090f0e1b780e087031bd485e41758d3a42bc32781d71f0a17741e58175238234fa0bac7030702021444780cb02ea09f21c0c6f522122cf21b4c4bf0cc50a8e82e836f06d225dc49682a307860c240d881d308a21e620f8ce090236047a0c7c381053e43340f880e714b2063c20e805b08591076866829f03e2039c52c841c87030a7c45c90cd0b6a0a7c56b81f102e218f403588bd0aae199a0f8c83d03e10dd64c0841c83e307c41ba81e50b6a15b42ab818f219a2c3c57a8b03089e12fc1c0817083e30dd414f85b50ada063c8668b21161e2bd45818ae5097e0ebc22788e303e2296a227d0cd15ea063c581829f15ca0ebc2da856d161e12fc377909b0aae05c431e8443110a219c0c487e908e107c60f88a5908590dd61ba883d164243340c785b5053e0dd441e8ae50d3215b432989db161e2bd431082a902e10dd614f85b50e16456c19385df0a6643fa14fc1bf0b6a113c243870b0cee0a7c21d80fb03720dd488e4487894e10ca227c44f019a129c90f444f8b6a1c2c33b90cd0bee113c073829f01f620f40dc80e10a2a0e0c1058883200222ba227ca8101f6121c02d81bf089e10e414f84a70372362c0704487950210ec0df844e8817152c95d439180424b7a1a4c1f5062e34220ffc609155100ce011834903fe2cf40118031006610f435b8b4b0f3a102c09b41ff80460d241a6802306921bdc019858d0ede0e440ff84868723008c1a480330af216343b786f50d3a1a548c88377072211345ad874d0f1242245a583190c1617bc15f91bd046629f22c6c6ff189e49b410941ff83fe20422bcc023069204da243cb3113de08045bb43498de61bdc7328085019a437c243429d86920a722b3c06b0dd11576035908a8107007404141ef83e207bc01a414f8d2e1a940a78f708aa7191c8868b25225d07560ea85ce8a8f1aa483381170f6914fe0799162886f454421b405580b6015415c453d80d61ae424b45319d9619ba159c55d0565146e27c850120cd13f627e84f720cd141620387ed1ba9101e245846310e10fbe20383ee89331dac88a8499126a035a277c64b09dd13d600f897e89df31442e2808880cb017c0328e0689cf1e0c00344e59aa6001a26ec8fb12a5136e1e883c109b614e202ec05d0bc5031e36b85f5018e00d226dc147093a200410a449d8dae1272264ccc70e7912ee16890d287ef15cc41542db8c8e0f2c17991e107ee0b6a25bc1a51a46331c8e644b18c8e4a546918f750a0912ae32a863f02710f5e2de85608247048c003405d80ba1cf21e2c3c507ae17d2175c34105d512a6262871510550ffe35683b307fd128e0bb8b0e893b0b4493b447382c21b320f4c27d0502074c0f443819b120e02222c6eb13411066228827c87ff136c34086831052174a1f6c56b13450f7e2b4896c876b05147b08361218a310c939921d26010e9e1ff83a6868f) (ReplayFast.packedGroup 6 0x169c246815301d20884259407f81223e4203ecf8f00fe3e2c7c8800d007a103c03e87ef230603247c680c11cf62054071c3e91bd5030623a827680fb01fc7c580c100fa3e44207848d0002169c06c8deb01da12cc230843922dd036601e83e880fb3e44207848d072e03647c680c90fde044c00085a701da01f40b984b281933e44207931a81833e2c7c8840f091a00042d3803d01820e5c17a8f8d197e39ec07480c8818313a426b8f8b1f22103c24680010b4e003429287f90ff644543f792a51f1a3d9c2c484a125763ae42308e7b01d212ca03fc07f1bd610c4839407f9f1e01fc73d80391f2200042d3800d018211842338f8d208a31c424785891f2503060068f91085220543a987f10e961d5c07280010b4e12cc248848b1f2e3e3404d844f017e3dfa03fcf91001a3e3c0608deb01da10a403e87ef23064b8c03f8f4b238222fa060c059007a10c4042407d9f1e00f413b8f910002169c076842900f902ee00085a7001a056203ec46108ea10bc2594043821235c200acdeb001a01f440a814c8003010c0718f8900b2414400088831f290006780800113d604ba000c12f1f1e038c7c48001002a101400680c10176124424684ad017e3e5c7c58f7f08623e5445f8deb01d61d2c3a887570f5e113c15886271cf500060718f891f1e04bc02181051e020004246848b1f163e34218809b1f2a02fc45f86e700d628d2082c05920a100060718f8900b2010c00a8f8b00020654082417388ce39ea00ac1731f26069c0718f8900b23e3c097800d007a0e5421884a51f2a37ac44180ed01c20a0c9438f1f0216322c120803480033e447c7812f080a003400080150e9218a44318dea802b44543b583eb002a46020b9cf8f091e3e442d4857b01c63e2402c812f00864144780819f033205cc6f54199880a06620cfc19d001a1dac405875d0b023c7c296828a833303b424785a91a5905ce218850c82b34a243a987f102a621c2071cf8f01c63e4c2478f910b52003401e81591e0205cc0ce8f1f0516068429681c30b0205944078deb23064a220b9c0e31f263e447c781591e02123c2d4800d03321d740aa87751f16205c2c0852d0a6a42247c64159807a05640d181c281c718a401e812f075205cc7808f8f001a37ac94487490ed61f2c16e80e282e7110421a415593ce1e520a9c03d08c211b413b8e7a829b39ec45f91c111e504be02186e7134e3e42086c2af1bd504168258f1e81f720546b88e7a80873e3c7c880fb025e2b740218f8b021a0e5427584e91f1e05346f580ed1f2203ec0828f01025e003401e8d131a2a16a47c984a5034e313483a81531e3e1d74837874f102a4b8c73d8f4b012a13f41e781c282a7016404b810b0bd23842086c14d1bd63e3c0828f01001a3e2443492890e921dac086414d81f600f4157412f807a106c2148f891bd6016404241059f223e3c2438f911f1e010c7c580fb001a13fc7c985a902b22612021cf911f1e00f402181050b523e4c0d381590385010e0218f8f01f63c0409790731bd504be0068eef20de04363ae828b1e3d010e7c88f8f081e12341f380fb001a00f43df80431e0214342ce859901c20a0c8398deb01da32c4943819b1e3e3e1c1ab8e108087010c43441059f223e3c20780fb09ae00344c2852502b61ff47778dea81f710147c88f8f09ae003401e8f95110603ec3d482771cf604141fa8821021a1ff43a78815022705946f5410d801a344c68a85250a4e16a407384fd1f2504160b2843881f71ea407d83cd1f2a3e3c01e86e7243e00f465f8e7b001a0fec2d88991132a18444c940fb9f223e3c0068f89087621a421990451f1a118c4c785a91f26069c7a840e38eba3c7a048c4151f2900360068f8e80df329c4769196801b00340a68c51001a37ac0378ec502a60144843406f812237aa006c00d00de054c6f5400d801a3e240a6803d02750326233904880df39ec0d1814d00de2784762923f014501be73d806f1d8a127466a8c69014501be0068f8900870164843400d829a00f40068405083e02246f5400d9cf611b41d4804300de00341bd80c8801b0dec7c380bf1bd6017c23680e9096a1fac07181b9017e03a404683b701f63e5c14b87e3001a066c0cb8f931e023c7c2c590f881f71b0c0c740e3829a37ac6a581a302a503267c380970132026c8528f1f1ef211fc18c88e880df010c6f58f7f1cf601bc23687590fde14bc79c8895049a09447a5842d1f2d01be7bf85331bd5010e73d846d008601bc00e804d00963d2c7628f950b9a03247bf8f5f1e7207ac3ac8017253503262368043017e03243e883bd09be3e42064c46d01d205343f784b30312169c0828f1e80df053403740bf8922123c7cb86c31f2501be88e803d819a0324065845101f639ec7bf803d1d8a01bc05f80a383123c7a037c10d0eb2032406580cd08a239ec07b8deb007201bc7c780e30f860d2c0518f891f1a118475b410d807a3b1406480cb019a114473d80f71bd6129c8c18815012305547c8403d81ee03ec037803d1f260a2c78f8199117e0e6c06480cb019a114473d808d01ee37ac01c80fb1efe3e3c01e8f93091e129c48b8289050a3e1c1958f7880df00f41cd86a71f1e01bc78f854f0e161c3c2b880f31cf6062476280f701f63dfc048805700b237f47a582811f12096423689b481230e6c0378f1f01e6)) (q (ReplayFast.packedGroup 6 0x17c486b81f30bea419c18284fb0871005e02480051c1e00fc0d7800d0086000416c85cb080a074c8f884db1d463f4401c881304c63c243a4874b1f763f6c88f87cf050e081c00b83bb08c210da024c0490292051401f8005117e010c24e834506f617b2024c03f00861b5c1a28304808b18bc40940438136220c7ed80951d464c947ef8467117500fe0068005080a074401f85e707f6119416c80650086025c04c80950136220c7518e0f1f563f6c7ea8f3d01ca4b5c24987db22c241bc38c8f0f05f63f240cb935480871acc01f85bf001a07442328005069a489c29c910a807f00347a98da501a2074426d8f0b001a07446e185d709c100368ad800d000a191c021400d801a2fac2e183270782191c8ad82f3000e001441e87e108b20e94365803f069e0edc04c80951106254c48e8ea912760dac448844309ba3ed201fcbeb0d4a0c7401f82fc808719bc4948e0c801b20f4179800713b500261a08378800b00141938beb08620f4470180090e7a050488e80f91a7d0026002832717d610c4701864705e6001c41e8099005602544418891001222bc0b19000800b01346c5912f0c8e003400281af009a1cf42f88f0b08620c7488e804305fa0c441b187790a19010e18581d8807f4c841bf403d805600bc4ab403ba55e2392006c20b198d00262f285df07a204ec062873c8003017c00680431bd6002420280011d8a00ec7c780ed00f21d4c3f8803f257e3e32004c0431bd600f47c48425007a3e2401f8f8d0012118c7c74009801a000401e8d211d8a3e247c884df1306010c0b681411d9a00fc7c680091f2612541c58deb00760ee43e687cb08920ad429681811e3d002601e8f89008637ac00480011d8a003427f84f702da3e4427884df0846260a01ecf8f1f2a000476280431bd600ec004803f1f1a003424580ed085601e43a987f1007a3c0427f84b91f2616a47c8403d801a010c6f58f9508560004762803b01da01e43a4876b2306220c0048395007a09ac3ae819d1e3e3e4c2528c4d00920842021c00901b23e447c7803f1f1a0004762800d1f1201141c5841b08c6137c1dc87d30ffa3e540358526801301f47c5803f1f1a0004762800d1f1e002482a8deb082600ec076804280133e3c7c5803f1f1a344c68a85a7001201bc73d80e908ce104498c406f994e01bc23d826c80133e3c01f8f8d1f16124c6f58413007e3e340008ec5001a00ec076800900f23e243a987f10966118423385f71cf501f602f8f01007e3e347c5807d00fe4a9203ec0011d8a03fc01f8f8d071a124c006803d1a261f5c3ed875520de112c29d80d70eba4c5c16c8f931e3e3e1c04b844711be08f4666832f0e4a278a02fcf8f08c200fc7c6846708c639ec2fb8f888093036c7c78deb01da017c01e80491f0e066c93780bf0a2a4d547bc40498556134c33a403f807e39ec03e8049011a3e4c7c880011d8a003401e80ad08ea3e3c7c4841b0b52137c29280011d8a1fe43b5880d012101f6046807d1f25024639b8f00811b024401f8e7b08ea11e404680011d8a3d2c7c88f8909be3d047ca85e50dce17340358c1a811b024401f8e7b011a11dc6898d1504e502360008ec5007e39ec04884751f123e3c0468f1f020200f405580011d8a3e4400680491bd64a243a587690241024604880232369024601f8e7b007a02b2046c0bb007e39ec7c7807d00923e442d4848f01360004762800d007a329c23084751f12011426f841b011a12cc3f79161228e1f443fd92a7101a0ee41de852b1f163c041c3811b093e327428185f506cd02367c78f91007e39ec21e807d194e11d47c4841b00023b140228461232e16a4247816f001a02dc05a80ef1efe023413291c11e023de47a581c90cb21304121403f80023b14051803f00fa3e4c2a58deb1f2202447c58417034e12840728f8f16ba4a8c83680c11e01024601f807d1f2602443068f1e812300040c48ec4807f024424f80011d8a3e3c0c48f1f011a3c0401f860d1f2500fe074848f007d038e1ce849f20ea038c19189ed0301038e1ce849f20ea0464306850881b300f479a40919f223e2c7c7840f012103264069071254d02467c58f9100023b140068f8f01d2062478f808d1e0203040648f930b520242064c54b0942326c83640c1801a169c04880bb9f26152c191803120c9024624684991a5902360d092a320aa044492185b480fb3e440008ec51bd600ec0068c231f1d010e39d8078807f02340008ec5001a00f407f819d1ad20a0c10840159a7e2ccc5f54009a512485c203400180fa000400a8eff00123c04084807d1f123e440948deb0846024200ac0091e0201f47c48f910002169c006874f0ffa3bfc0948deb084614a403e80091e0200040218f8b1dfe13fc0848f1d219a039a004c07d1f120034004810b1e3e02ec06c8deb007e09d400a40bb80fa3e247c884211f29002603e8f891f2200f4004840508460432004c0091e3e3e4400085a7001a00f43ae877520de1ffc3a7852509ae038c048c00d01f5002603e8f8900123e4c1458869025605946f58f8f091e02ea004c07d000206b41918c9b00123e346a4852d025601f47c480010b4e05947c785051bd5010e000804300fa3bfa021c0911cf603040218f00818304cc1f3807d1f120004006850d0b12164c0048f1f02aa3e3a048cf8f1f2201f47c484090002) (q (ReplayFast.packedGroup 6 0x25c7a2802b1fc20b6438c876d22da0414779803705da3fc4918828f1ac6418c7b94037812e3d1438c877321ee1db43ab916d032a040c04d9011012a3ac404c8fb7018a022c0168f9f051a0e4c10e885d006e093471981cb01ca14bc21f9142820b025c7a2809503123ac2080c7e1069e0f0a07fc0110db903f631d853c8087010c174403d803e00f207dc5c7122103d62b8829481df21ac04040ed879a06aa075ceff04b503a6568850e81b3156c14840d798fe1462068c565031500ce37a803324d501e60568ade80df360c0c04065846e13ba029c20b008f011c41e8b18808f294c0378b15008e2c4c321817100a61bb430886bb19fe125c0f2891b00f244fa023c0d700d605c4068806f162a1aec36c8a531382011c0328851107e1b6a023c6b301a21b64023824880cb20d43dc85bd0c7e1bb435d86ab159a019424082330642211c31b816f02ee12f421e8cc3160d035e52981710c7e1bb4035806f162a1aec1cc40d196361bac529817101a218fc06b853c80df01bc589811b21c601bc4e98a5316262c6c35c917f02e101be940806f2215014e068806b0d56294c0b88acd0c7e1bb4589811b0da2036437e884b092e1f0441c867f00a50366040913f01a22c4c0b885bb14a62b34119863f0ade036441b87470c6d03660358171104a25041d4886881a301ac5298171159a08cc58d80d10d72020489f80d9162634dc36e85af2226214206cca5301a2020489f84c71e2a246a06bc91b003644fa037ca5316361b640b8806b0c7e01bc1e583d30102269c45b40d182e218fc2b38b1a80df294c0b8863f16361bac48d853c80cb2b3401c8a531ec2194c35d8011118605c411985bd0c6620dc42986db0e66002c1158523096e2b7202fc059064d014e48488d724b901361aa80ba808b16ec1fc404380361e5a005c00b008a034441e804300164a044ba89790d7602b44b8896b0ac60fcc0b84043907a25e4005928112ea18644ac400b907a002c4bd806512d201340b8400b92f601944bd805f0db205c44bc896901ae010c4b980ad12e21aac03588f910a22164265881d12c6014c005896a80a70e242be8052809b25e40218973015a25b44b886eb001625ac31e8244801725c40b8804d12e601ec040896d25e601144bd80d912f21ae4035884910a2215c42787f3099620bc8128963068201bc1d4800b0dea15c41f2406f8d72442c4ba89590b7a19542f588e7040217cc97e857b12ca0f9c8b4896e80a70a644b7404d808a25ec032896901b2010c0298979009a1314949822724f61f92026c04312f225a4029897112da2564310806f009a0e044b740d980ca25a402f80d7808614744b980ad12e1019641e89790d56010c4b980ad01ae08ac03d928d071e25ac4ba806512dd035e41e8979008625cc32380d712da13143d48f75004a0e3c4b5806b12de40a40b884432021035e41e8979008625cc05689710d721bac16d896b01ae20c40b840d780d625e2068c97300be010e36c811b01a225d40b885bb0c76438c4bd80430aba0afc0f28fdd01cd03562ba86de81a325e435d81710b7618ec08d806b206e41fc0f28851106a03444bd8f610ca618cc1188d5112ce24243e2896281a325e483f8851106a05c42dd863b00d61aec81b81e5008619543428632808725e435c804312c5030692d85de817f18fc2b340bb859a189205bc5bf2216016c0f981d1244502d60b88655165d02b632386b3015a16cc2c386770136116c64140ad8c8e063c33740ab8b82178a053c56b0c8a2112051c6bf0955006e2b880790036192457881f481231acc89c407f83a6411a01dc03b000101f65868b2280f319242b8807d00f200a422a832900fe3742046c31719ed01fe384869320f901f603c807d0a9600a203ec649003601e482381e103be00a41d1807d0c921bd433787270e460cd438486a880fb006c03c864908aa00a482381e11726114c33b8e0d112e07840ef80210ae21bd42ce851501ea23340fb91f880f3192406a801b0ae21924914847c803719242b8833f110e01e409882bf00fa0a0413c80a7003619ca03ec0790c9215c419f86f50e220f94443807d04d2035203ec2bf0d260cfc43a864904fa03f405384470ce501e6443833f0c9215c437a854b08a601f4388833f0d260afc6f98ee320fa1354053807880fb221c22a84530a96026c19f8649005e007c16a866d1be641f426a84c3014e0a042b886f507ca360a03cc33f0c9209f414091f9047e1ed2037c62106d10196159817080a701144bd863b00a6194c32a897500ca25e403586b90dd2355c4a583a912da15942af897112de3f7448f8d3704e231ea032c70f0e121c0c32486c70dca31dc93f405380a601ac02fc83d12f1014e029805f00a601944b2870f0c761ab44b8804512f61b0409c8e5b0af615f421e8c9f12dd019603280538aca014c4b84065a17625e431d86e9008a25ea02fc63b0b761bb472d8235087a0ea440d405387be0f242af857f12dd01362bb85710aea25b44b7836912e101160228fdc80931924339404590fa216a021c17122fe256201fc6a30bb213ca01cc2bf0c960d041b08977125a1b441b781a70546106200bc63f04660b1c14e4005907a0014008804913b5001601c803f00020b6400284051c1e012400b8ea3008a3eaa01cc005069a00fc0068043093a1b5c35980530e7a) (ReplayFast.packedGroup 6 0x1a4434580f50a9e1cb41b29057057902e6496811b0186339c55f86bd0172071c029837d00d6093c1028afc817b030c1148649125a339c05e40c38d660c6c6738931114a166c59680c3000e39740ea89b0814b15bc26390d7198e02944df830c80670d341bb803281d300f448140e3958a08044ed40df82e2295c31f80df015a05c4376806b092e14f410780ef1651037e0568565008d034e3778c6681931cf42ef40bd813a080c17e40618f5208a202ec51d15f500f610580df00221b8401e806100a500f600886e1238602f402e820b007a034c06481fd001614845e7403d80ba02f400886e101fe1aec8e18405007a30f429089ad17ba2544258405d817a082c00886e101fe1aec8e180e30a3a03a401e8aad00ba311a074cadf00ba2a0a071cc3b00ba2a8a069c9470a3a244a01ec4c50d6a1ce41fd889f01f600f40a480e301a61efc2d240e3898a2ce44be91fc817b004437080ff0d76470c36c8be3059205f40a283fb113e03ec89184cd0df2466c067914b0179037e16580ad0451032618581d909cd031e35a906703f642cc27840c58c6a041a026c6cf067a2a643c8835b19ce0db42d1818122f20132061cce7058902ee18380e68057346c3ee802a81173f547078417011502a619e8899066502261178cda809f2c44027883d161d02161058037815a02141ac80370139021632391af063a193485282fc809f23041ac80851612046c368836106de438c0448341057e00e405d864b009d022602e8a50810b02b400c804b8e62164414f401f838a039a00ec0f701120214446804b1fa23b7c00e8fe3003e3f547f080c902be3c3a00fc01d1fc60214025801f111a02247328fd11dbe3f84751815f1e1e20343b6875503123cf40d0818101c614b47ed846907161254224401d810a012c4468023003e00740448e651dbe3f447518189034e3cf47f0817f03020c8c296879f1fb611a40548fd508121d9a054c1a70dce057c2528c4d01c2325c0b5916b06ae4c3c4cf40a5a1ae331c062404d8306060400f804c813f02b40fa408395ea028452d40778c7e0f52036c0ad01dd010e0c6804280cb0d546a8833d04c633641c2830b0d5d0186290800b00bf0c2c1da405d82360044321805f03ce017415083a90022079402e80e71b8a0ff481c86ef0de2274400d89c880bf046c0088643035201762b2805280b314344cb850880a31b3c1a08a9906b6166c87e836d03761c7a026c63107420cda01fc4a315a500d664b858922a23d9a018c03505a60ce2013c0590055002601886d706821ad4327802717f2170c2e0803f009a017c02e827f00ca051c178918f020e018402882b9001202ec2b78c7680c300c40138bf9009a017c02e864f068209fc032814703c6170408387dd007e463c17881490b861b5c3cf80bb00c20ae2032c031004e2fe402683ac80bf05141d6405d8062009c5fc85d9009a1704262809100ba1e7c02f88b503dd017e36b820d01d212ea02ec03f009a00c40138bf90e7e0eb2026c03f098a1b5c69183cd1a9204141c7804d0e7e477c0d38932809b0e3c69187a90062009c5fc85c3098a024432786d70682163c026806c807f00141a08077068200c40138bf90b861314048924d0b821ad436b8537028e00fc2b9857700be031c03281ef03c60524327805d00c302940e1405f8c9e0074041827f0efa176406f403f8d6a1b5c01884c5004e024429b814717f2193c1a0805f09e600fc13f81e280bf009c35a86d7006213140488537028e2fe42e1924d024e015c02f40278e024c9c34e8a2302ea1bd401884c50d6a1554276809f004e015428582e104f6445a02ac151069900ae015812680630b34167803100aa0d0426286510152082402b82b880ab008c00e8341098a4be43858055008234845c2806c80630b4416788b5006a00c468d83f702c100c645a86a10682100416782cd00620184175864b25fe06d435780c303f22532030c03106160e0c32582cf059a1a8436b8341098a1ad456486af26b900c645a86a10682100416882cd0d4a193c0f185e30a7e00c418583830d5e042a018c6a50c9e22d416886a103c6178c1a084010a7e0afc0f4402b821a051c268889f00c204ac35a83cd028e1b5c95b802b23220be2015c4d1028e00c400f802b005e0b8491380c706ee053a086c061028e00c400f86d7010e044447b92cf256e04340a386d705a21ad495b84d10aee092c30183090bfa007c04390b109a20b4424e834d0c0504463598061003e021c0a382d10dae04ac1e992b7075a16ac086c2e10f250186018802b005e2084088909709ea043400f802b005e01840ba8cc6822304440b3849c8223051c015802f003e02f4168924b23410436018801f03ee0bfa030c6b3078a0182085c0c304f903be3e48037916a42ec1b080ef090a220c32381050f76177c35291a10a3200da077c10b0c8e19bc32f90bb01dd042e45a888881df3aa41b588d301de23c444184970d76232a082c7c9116a1eec00641038b7218540f640e5823609ba04dc09b02c204ac2018c4d098a23aa04dc09b0255031622c82e280ef192c15f81e90c5209ec1a68076813713142a0408b9e263f840ae8ef2806f025c04a8f451d6200dc0c48ef2806f3f8401b8f1301323edc17882ef1356025c91880951d620b6439f8f9f1ee6087439a8d62806f025475880991f6e)))) (q (q (ReplayFast.packedGroup 6 0x408c0b88059003602fc40f8a4f062a05c4029823b00ce077403486f50936133432385f91d42295c29888e70af623d202cc171204639e452e401b82e2014c105803d10a21aac2658a49149e019407780e7003601a2011c0ad0023082c11480f50022008c10580190f5203cc02c40f5841601ac22f80118046131400885570aca157c03480f517f600d468c40f58046220402940f3807a214c00889050d5607fc422402380d60064008802301ea15a407940f580222bf2079c6e91645008e105801100462952077c51319fa216440e8d38817703bc2b280bb13ba082c4d780bf02e102ee04280ba81df02ec0568052817700444ea407d80ce0072008c20b02e2046c01e88511046004400c85cb1e5601f435c811b002200f442888231e5607942dd863b0dda20d448680bb00a503962a6806881c3387c03440df86a21e7a06ec6f523a2113206ac6eb04ad034e0b4895480bb017428d40cd80ba12a2065c05d02f1030e02e8506817b017411240b980ba1d82053c05d244d029602e810e813b017463b408f80ba374203cc05d1b59018602e906680b70174388404f80ba1aa2023c171164248ec68790608073436c1b892c9042607cc065834103b500de2b88068803b0164105806b003a0144056804f0c8e00e48ad910b00c2331c02d88990752011c01b86e0808f01742b8830280730164105806b003a006402880ad009e1aac5b586db10a2215c417805302e2011c26591370071011e26589ae806f21443f98853009e1aac034892115f6034c0118a4e803b016410586470bf200742df806b002a04dc3d3401d80b2191c7ba820b006e0144273853100f200740e685d9011d007602c8647041600dc273807f1eea14c40358b6b015a01443648677003a02a40528b9d07da19a428e8046803b0ddc00e8fe080f30b0c929401d80b2014400e83dc80b3014402e811b157e016400c8b2313aa188c8e188510f7201e41148a550c9215d46e88acf0027004c0b8407980ba006408d8b232386214c55f8341057e192c1338069013a01e402481cf159d02763558aef06fa098202cc05d00322c8c4ea86232386213c81286eb00a601641a082bf0c96085c03486f505321c4457e857115de0ebc1be825280b3006459180530dd61af453d88da803b014403580ad009e139c0e68237019a0064262801d02c605a469b8d21120e016204ac3c707b217d2046c51f00a1022e1ff8050810f0ecc028406f8416010c84f406982e201bc58780191622082c528806900a61ae40568b0922fe274203cc05d01a901a60378b0f00322c4435c86eb00d200440b8890d0c7e082c528406fa17601a641e8b0f02362c241058a510b5a2aec0348af9015a014c00c8b110dd61af4037806700f2008c127407980a2188c4e8406f815a014c57c8513227e082c5288019162201bc5754069815a44fc029820b14a2006458886eb118201a457580a710a601bc7e5851d001612c4028406f8c8a40ea034c019162243c432d8acb16160b944e840678c8e0bcc61983cb03ae10343004061a216456c10590d480bb133c1c1805d1aca004415f86b30d6207d4046405d8d660afc0fa86b100ba359467b806b062d017616181bd05761a3c02e927101c21ac435a8691062606dc403805100c201ac0278da880c31acc15f81f50d620c5c0308d0100a2109c68240618d661ac41a4405d8d660afc02e8099012a220c76080691a123504650801904aa4b4445688b1115619546d9405d80c2017407c931280c3017407c82fd01ba1c14706405d857e0174030806700ba1a2c349838306f60c02033c6b10d6607d41898c6b19ee000418b821f00f1018602e82bf0d661ac403081f500de019c09e8d09062e01e608d89d480df01840de892b0fa901a635888d280c31a4c1b9805d8536086410a8021005e0e0c34986b500d204b41bd8d1080a320f4572805100ba15140b880790b9603f43a1405d95ca014403585450df6017456f811b007a21440b8806125d22b62030c7a30079017605680518f662b9410586ab0a8a017401e885100a2207a02ecae500d6151455a86bd092e01460118a4a809f145c02e404da022405c29a8f448033082c00c403980d605c406f8a11148d008e31f8170803f1bbc95a4019806e013400f80b90e260064202804f0dde1aac011803d00722144029855900dd008e02880b9009a02f4035871300321014027811b02f6018408d86d901ca07c436d88510fe6008a028c05100c3082c030801880a3013400f80b90e260064202804f0dde1aac0408051007a00e4428806f94f6207a028c01f06fe0e7a026c04b0031008e4a78afc803f013454c85a106b642942d184c3067a02e4367836d0e3e03cc64c801f00a2122436c806f24ad0066105801900460efc11440238032008c04e80870b2a165c31580c2810f008c04e8019117a160a00cc0b9017a008c08d801900a605ec355884910a62c2453d80d28033006436c86f3130e1c7428e86cf098a0d7406380e725263c9c46a83f1023a04cc15b815b0115008e4bb8011017a08a407a8023010e0e7409a8e8508fd021e011801901de0c2c239808707c103d600c80bd12ee004420180ef061603d493d811481eb00644bb80bd08061eaa077c01d07b9030e1db8674817b2374324865f19be08a205cc59b017a24b408d8ce70186231c05c85710756) (ReplayFast.packedGroup 6 0x26a012c00913363f9c0204023802e0424275870f0e16002402b85dd0d4a24bc39e401780220eb400b40218012131436987a7014a00fa00bc4eb0e161772008c83d0012082c0008017079a348c9939295034a191c946870f004a16dc35285c10b86015c03f8111004203ac318801080430424497813e802f00042628017113e1ce40d880211a36346438580ef00460462010c483002f20f4088820b006a043c00385b90f5203e40008019003a1854222401182e201ac00d801d00fa02d400b4009907a00846859303094a0c2c0df805f001231fc38780ef03820462004c02100be00240df8d0b2606129415285490616051403d83cd07b20f1c1a391b509d60044067809280430024105800b00420f341e983c724f600a4013802b019a46a43af8115108203743c940278002025c04c8daf018a03a402c92d1154a044401e8075004d00ae00484c5012a3a840764029805600860048647098a082c36b8009004200a42f185bf1a4200840048127034a0bfa007c6ff001d00a666381f3024e018438084f280430024014800907b2082c010885d1a4100a61ec8326804f05c47178dfb0caa03d2004c83d005200bc01084c500121c04105857701661b5c030807901de354408280268053002410587010dae13140638009041603bc2b984c500521c0436b804700aa150c0828c9d021634a408b80a70612036c2fd80ca80ab0a940588d50808f0d541af810a805300242bb820b005223849858d208053082c013c10f001215dc10580ef004e2a9403e402782ee020c73040099a32002463f830f004d004602a8064801300d40048d19004e3bfc01480d70022082c2628047003500260088d19041631fc68581452606049418583a90af60e5400080fb224e039c00e8009022500a6008800101f6001c68c8c7f004e215408885b90752082c3d480f9006a037a008c0071a32082c26280110b6e00d40148eff0752009c68580fd0dde154407c80de8053449c68c8001005231fc01388551a1604442bd820b006a006c00e80a302e100a637b9127098a01b4073805300ca002c04680350002014c00e80d50af615f401480e4808f00d400386430002449c07d8053003a30b406a88191a7215ec072843d008d044e036801b0e4219fc08981708253014c80f8066824706fc1a9883d01ed048671b868d1bb1000e04180028227001c2dd863b224e0fe443d811280231b5c008406982de01a2028c41700a101d603a8050823f186c028411d8c42014208dc51100a1046629685a4822b14b422e410b8a5a060a082c52d030901a62a780688203115403440fd8b1201a2077c56f00d1038e2668068819b1bd403440438416010a049ce890b4902160008e0c80db05c431f820b003501960668ac280972f3403540358096042c0328105098e00d468d40658096042c440855f00d1012e2b4806680930ec402840018e8a000485d809300d2012c029855901c61d14086808502e2001c31d912700ca04442de806d0ac241843298443009202ea071c19300db1d14000806d0e8a000485d80e30e8a0004160834110ea0402071c007012601940258171021e03bc89e80070222185400c40df821e0fe2049c59b0e8a24b4000408986ea014201fc06105ad000641e8065054e082c0448065022205c42de80e701c601ac03e801b021a0b1c31f80010d9e024c06f86530e4e24e4485803e81bf1ca439686531145024e32487290e56024c0d983770f0d022605d8085011202fe105810e8113001c3208065022216e40258053003201f42b186150445019632f867511b2136404487e1076d012e37180ad000e012c0b880510b96071c3989219250601a432981110c26091c07e82a90175013e230843d088601a42d780de807b12bc02840238cc219ba00fc0230aee019401e831f003d008e02780bf063e008a003c0071641011e003804681c7001c0714113800e27f2041c007010500fe003803e816b001c05a4111800e2c9a087c007062d0436003923a8217001c6874107800e0c92082c00713bd03fe003869881fb001c45340fb800e08e207cc007152103de003811e81eb001c55840f3800e46ea077c0070c1d03a6003891c81cf001c46940c5800e251205fc00716a102ee0038af480fb001c569406b800e2b12033c007160501960038b5880b3001c44d404f800e302a01ec007184d008e0038b82803f001c5c5401d800e2cba00dc00714b5006600389da80231bdc166804e80130d0c3d840078036006400880090032007400d803d10b21ddc01180110176007c00382f309ca048c028811d0016055c029401f80321efc37a801b0022331c86b80c4803b082c034801b007a2144355801f0032004403d823a8037082c0088019003a1ea400383cd00b20dfc69083cd1e16015c2644019802200642df801b0c8e00748cf841d035d0066032801900360044105807c80cb00640328b9d0036008c040806b0176082c03380bf01ce18fc23740e781022e745b5806b01ce2e0423740e780d6125c604864505ca2d3a05fcb9d00d602fc5578a6905ca29c205fc0e910ae20bc04080bf08d627c454940bf94e621e452f406780d6019c5468aad0bfe4aca033cb9d010201ac23785ff04b90196105801b00b3004400c864700fa001c03f86070151006e008820b007a213c81288511006008c04080190d56)) (q (ReplayFast.packedGroup 5 0x97c323910b0b7e020c69780c10752248400740198222082c000909b00da05c408680b507ad001603e820b0036003484d817103ea000400e8005113a01aa006d09b00da000400f8081003a1bac105800d10ce202400c801b000e040c088802319f2014c033802100fa077407186d3021a030c7aa400d8046007c0298067001a046c7b440238416043c8ad811100020074375801f0036020484d806d109620e40108171021a01da010c20b0015007e05680bf02463af40df812a802f15ec034401580ce01b44d3808a8023002c07d400f81c616fc00780b9078a04041d3400f81c60242005c009006a002c3298011001e02dc8ad400f800201b4003810f001e3ccc0834011800202d4088400b80da00d4004909b0002007437588611066409419e801b02e2004400580190222040c6a380070c8e17e2008c34306aa012a005c035000201b400480670016191c8ad807f0151002e0b88007021e003c10d808704620fec6a880af162d002641e8009000e0044005811d0031003e0b880f30089002e105800903ea20f4004820b021e00447b5800b0aee192479380d30ec6027433b400b907a002400380110016012405d400b806a001c57181708013003c69083d9001e004441e8009001600543698011001e346c3238f751a3203bc0108701098a018400b4015801e34640088d1b0c8e3dd41ec80ef001220f400580210bb2005400f816d070619da00fc011001e346c3238f7507b234640778009107a34c400580210e0200040a081430046021407792d90c8e3dd429881110bb2005438783d90002135c83590950032047c029855302e2007c0268121009e0144801402380ba41ac08c40218c8e00048ad8beb0a62170c0c383ad21fe41ac0a181188017191c005915b24f60c4c7ac88f30031002e2ec80150016082c18980f1198e068c0a54017a3aa19da007cd3f107a004403d801718fe003c2ed808f0bb2005402b800900720f1c0198021013a044429880890075003e007801100c5003e004800f004a005c01185c3004d008e00b8009001e009463f83c70286049408484c50046025c22b850100861612011c83d02e2005c004800f004a31fc1e3812502b6008c0848011098a009c0168d590062140428188e101c2045401480bb088602847578dbb00a23aaa014c83d0035009e63f83c7107a039c1e74025821248fc62d89e101b60e4409383d906761a942f180710e1a233a011c06f001f003c386800905ce0424064800f0e1a0f642f2400f801e0024173810907b2281a007c647002e003c02d401780220024262870b0e1e13ac00b802312c202ac35286970b8616fc01282e71042) (q (ReplayFast.packedGroup 3 0x5c86040078416000c040800521360004005800701ee006c00e830b00fa01ac44e8170800f000410580110006020484d806d10ce1e140418190800702b4105800503ea043c003800d0006276409583e302d210ea001c123015a0014105810f03ea003416f8002801b048c3248575037e04ac0074007815a082c00281f5021e048c00386490aea0034007ccab017a0274039400d815a276447b886e800f02b410581f5021e048c07f83db1d7e4c2c0418e6e800b00d4105800b001a082c04f820b021a003492c81710032001403e8001003a1bac07380670036079484d806d134e3df444e8867002a1e9403587f7000e) (ReplayFast.packedGroup 2 0x83d0012082c0018081000a426c000806d000e03dc00d801d06161bac03586fd0f82004c005807c800f001c10580030102001484d800100da002c008807d003a006c033805310ce1bf406c8785103a1f0401b80e3002601ac185812901a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35253 : (runProg 6 (evenMask 217) (s35253,get4 s35253 0) p35253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h64 h78 h80 h84 h90 h96 h104 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have good : Claims4 f s35253 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,(R Z7814 u108 108),(R u1 Z3 1)⟩,⟨Z926,(R Z5128 u84 84),Z926,Z926⟩,⟨(R u107 Z1808 107),(R Z5739 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2658,(R Z6835 u108 108),Z2658,Z2658⟩⟩,⟨⟨(R Z188 u84 84),Z4024,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1128,Z5256,Z1128,Z1128⟩,⟨(R Z1973 u104 104),(R Z6022 u116 116),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2942 57),(R Z6967 u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4471,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1389,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1389,Z1389⟩,⟨(R u107 Z2234 107),(R Z6382 u104 104),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3198 126),(R Z7217 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4822 u117 117),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z5538 u117 117),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R Z2423 u43 43),(R Z6612 u104 104),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3451,Z7582,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3775,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z974,(R (R Z5153 u84 84) u117 117),Z974,Z974⟩,⟨Z1832,Z5782,Z1832,Z1832⟩,⟨Z2682,(R Z6864 u104 104),Z2682,Z2682⟩⟩,⟨⟨(R u14 Z267 14),Z4200,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u71 Z1167 71),(R Z5294 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2018 71),(R Z6094 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2960 121),(R (R Z6997 u28 28) u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z464 u26 26),Z4558,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R Z1472 u30 30),(R (R Z5406 u26 26) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2261,(R Z6432 u104 104),Z2261,Z2261⟩,⟨(R Z3234 u64 64),Z7326,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4867,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1701 65),Z5653,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u107 Z2444 107),(R Z6680 u104 104),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3522,Z7637,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3825,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1060,(R Z5185 u84 84),Z1060,Z1060⟩,⟨Z1876,(R Z5849 u117 117),Z1876,Z1876⟩,⟨(R u62 Z2789 62),Z6889,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4284 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 Z1224 120),(R (R Z5322 u26 26) u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2100 57),Z6192,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3031 57),Z7089,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4660 u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5448,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2323,(R Z6486 u116 116),Z2323,Z2323⟩,⟨Z3333,(R Z7366 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R (R Z5069 u84 84) u117 117),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1741,Z5682,Z1741,Z1741⟩,⟨(R u121 Z2541 121),Z6741,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3596,(R Z7721 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3873,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1102 u30 30),Z5210,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1924,Z5968,Z1924,Z1924⟩,⟨(R u120 Z2857 120),Z6918,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4352,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1359,(R (R Z5358 u26 26) u90 90),Z1359,Z1359⟩,⟨Z2157,(R Z6256 u28 28),Z2157,Z2157⟩,⟨(R (R Z3097 u28 28) u64 64),Z7139,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u80 Z578 80),(R Z4763 u84 84),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u96 Z1586 96),Z5489,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u62 Z2360 62),(R (R Z6554 u28 28) u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3385,Z7513,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z856 65),(R Z5091 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1762,(R Z5704 u117 117),Z1762,Z1762⟩,⟨(R Z2610 u116 116),Z6800,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3654,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3739,(R (R Z7828 u108 108) u116 116),(R u1 Z7 1)⟩,⟨Z940,(R Z5133 u84 84),Z940,Z940⟩,⟨Z1820,(R Z5749 u117 117),Z1820,Z1820⟩,⟨(R Z2662 u116 116),(R Z6842 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4132 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u7 Z1137 7),Z5261,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1977,Z6032,Z1977,Z1977⟩,⟨(R u57 Z2948 57),Z6976,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4476,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,(R (R Z5391 u26 26) u90 90),Z1393,Z1393⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6394 u116 116),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R u126 Z3206 126),Z7242,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u14 Z657 14),Z4844,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u1 Z1663 1),(R Z5547 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2428 107),Z6632,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3488,(R Z7589 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3782,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,(R Z5166 u84 84),Z982,Z982⟩,⟨Z1836,(R Z5819 u117 117),Z1836,Z1836⟩,⟨Z2729,(R Z6872 u116 116),Z2729,Z2729⟩⟩,⟨⟨Z292,Z4228,Z292,Z292⟩,⟨(R u71 Z1174 71),Z5302,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2023 71),Z6108,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2964 121),(R Z7005 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4566,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1481,(R (R Z5411 u26 26) u90 90),Z1481,Z1481⟩,⟨(R Z2267 u43 43),(R Z6444 u116 116),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R Z3258 u128 128),Z7334,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u71 Z742 71),Z4888,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1712,Z5658,Z1712,Z1712⟩,⟨Z2459,(R (R Z6694 u108 108) u116 116),Z2459,Z2459⟩,⟨Z3545,(R (R Z7648 u28 28) u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3837,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1074 u117 117),(R (R Z5194 u26 26) u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1893,(R Z5859 u117 117),Z1893,Z1893⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6893,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4295 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1253 57),(R (R Z5328 u26 26) u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2117 121),Z6208,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7108 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4676,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1566,Z5454,Z1566,Z1566⟩,⟨Z2334,Z6508,Z2334,Z2334⟩,⟨Z3351,Z7490,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1749,Z5688,Z1749,Z1749⟩,⟨(R Z2556 u117 117),(R Z6746 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3613,(R (R Z7739 u28 28) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3877,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R Z5218 u117 117),Z1108,Z1108⟩,⟨Z1931,Z5988,Z1931,Z1931⟩,⟨Z2868,Z6926,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z338 7),Z4380,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1369,(R (R Z5363 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2171,Z6270,Z2171,Z2171⟩,⟨Z3124,(R Z7154 u108 108),Z3124,Z3124⟩⟩,⟨⟨Z586,(R (R Z4787 u26 26) u90 90),Z586,Z586⟩,⟨Z1591,Z5498,Z1591,Z1591⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6568 u28 28),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3413,(R (R Z7527 u28 28) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R Z885 u26 26),(R Z5097 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1777,Z5711,Z1777,Z1777⟩,⟨Z2618,Z6807,Z2618,Z2618⟩,⟨Z3677,(R Z7780 u116 116),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3754,(R (R Z7838 u108 108) u116 116),(R u1 Z14 1)⟩,⟨Z961,(R Z5138 u84 84),Z961,Z961⟩,⟨Z1824,Z5769,Z1824,Z1824⟩,⟨Z2668,Z6849,Z2668,Z2668⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4150 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),Z5266,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1987 7),Z6052,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),Z6983,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4508,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1439 96),(R (R Z5396 u26 26) u90 90),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2253,Z6408,Z2253,Z2253⟩,⟨(R (R u126 Z3210 126) u128 128),Z7259,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),Z4853,(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨(R u1 Z1677 1),(R Z5562 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u107 Z2433 107),(R Z6648 u116 116),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3500,(R (R Z7593 u28 28) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3800,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5172 u84 84),Z1023,Z1023⟩,⟨Z1848,(R Z5833 u117 117),Z1848,Z1848⟩,⟨Z2740,(R Z6878 u108 108),Z2740,Z2740⟩⟩,⟨⟨(R Z297 u78 78),Z4252,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1205 u56 56),Z5312,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2048,Z6144,Z2048,Z2048⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7032 u108 108) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4584,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1490,Z5419,Z1490,Z1490⟩,⟨Z2304,Z6460,Z2304,Z2304⟩,⟨Z3317,Z7347,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z749 71),(R Z5058 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1724,Z5665,Z1724,Z1724⟩,⟨(R (R Z2480 u16 16) u64 64),Z6708,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3574,(R Z7671 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,(R (R Z5200 u26 26) u90 90),Z1079,Z1079⟩,⟨Z1898,Z5878,Z1898,Z1898⟩,⟨(R u126 Z2818 126),(R Z6897 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4300 u26 26) u90 90) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6226 u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3057 121),(R Z7116 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z550,Z4708,Z550,Z550⟩,⟨(R Z1574 u32 32),Z5462,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2345,Z6524,Z2345,Z2345⟩,⟨Z3357,(R Z7499 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1754,Z5693,Z1754,Z1754⟩,⟨Z2582,Z6767,Z2582,Z2582⟩,⟨Z3635,(R (R Z7746 u28 28) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z158,Z3881,Z158,Z158⟩,⟨Z1116,(R Z5231 u117 117),Z1116,Z1116⟩,⟨Z1949,Z6000,Z1949,Z1949⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6953,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4392,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1375,(R (R Z5368 u26 26) u90 90),Z1375,Z1375⟩,⟨(R Z2186 u108 108),(R Z6288 u116 116),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7165 u104 104) u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u14 Z602 14),(R (R Z4792 u26 26) u90 90),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1598,Z5524,Z1598,Z1598⟩,⟨(R u126 Z2382 126),Z6580,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3427,(R Z7561 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z909,(R Z5105 u84 84),Z909,Z909⟩,⟨(R Z1790 u43 43),Z5725,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2632,(R Z6814 u108 108),Z2632,Z2632⟩,⟨Z3696,(R (R Z7792 u108 108) u116 116),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z968 u84 84),(R (R Z5144 u84 84) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1828,Z5774,Z1828,Z1828⟩,⟨Z2675,(R Z6858 u104 104),Z2675,Z2675⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4176 u84 84) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5273 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1995 7),Z6076,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),(R Z6992 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4528,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1461,(R (R Z5401 u26 26) u90 90),Z1461,Z1461⟩,⟨Z2257,Z6420,Z2257,Z2257⟩,⟨Z3230,Z7309,Z3230,Z3230⟩⟩,⟨⟨(R u7 Z720 7),Z4861,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),(R Z5577 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2438 107),Z6664,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3506,Z7599,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3806,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,(R Z5178 u84 84),Z1046,Z1046⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5841,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2772,Z6884,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4268 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 Z1212 120),(R (R Z5317 u26 26) u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2055 u56 56),Z6172,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3019 57),Z7062,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4636 u117 117),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1498,Z5430,Z1498,Z1498⟩,⟨Z2316,Z6472,Z2316,Z2316⟩,⟨Z3322,(R (R Z7357 u28 28) u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u96 (R u80 Z794 80) 96),(R Z5065 u84 84),(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨Z1734,Z5670,Z1734,Z1734⟩,⟨(R u57 Z2509 57),Z6724,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,(R Z7691 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R (R (R Z5204 u26 26) u90 90) u117 117),Z1088,Z1088⟩,⟨(R Z1920 u117 117),Z5930,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2848 u56 56),Z6905,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z329 71),Z4328,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1341,(R (R Z5353 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2140,Z6244,Z2140,Z2140⟩,⟨Z3071,(R Z7128 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u80 Z573 80),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u96 Z1582 96),Z5471,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u62 Z2351 62),(R Z6544 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3375,Z7506,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1758,(R Z5698 u117 117),Z1758,Z1758⟩,⟨Z2596,(R Z6777 u116 116),Z2596,Z2596⟩,⟨Z3645,(R (R Z7754 u28 28) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z163,Z3886,Z163,Z163⟩,⟨Z1124,Z5250,Z1124,Z1124⟩,⟨Z1960,Z6008,Z1960,Z1960⟩,⟨(R u57 Z2938 57),Z6959,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4408 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1381,(R (R Z5374 u26 26) u90 90),Z1381,Z1381⟩,⟨(R u107 Z2228 107),(R Z6364 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 Z3181 62),Z7182,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z625,(R (R Z4797 u26 26) u90 90),Z625,Z625⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z5528 u117 117),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R Z2396 u78 78),(R Z6594 u116 116),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3443,(R Z7568 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5110 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1797,Z5731,Z1797,Z1797⟩,⟨Z2652,Z6823,Z2652,Z2652⟩,⟨Z3725,(R (R Z7808 u104 104) u108 108),Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R Z7821 u116 116),(R u1 Z4 1)⟩,⟨Z932,(R Z5130 u84 84),Z932,Z932⟩,⟨Z1814,Z5741,Z1814,Z1814⟩,⟨Z2659,(R Z6837 u116 116),Z2659,Z2659⟩⟩,⟨⟨Z189,(R Z4124 u84 84),Z189,Z189⟩,⟨Z1129,Z5257,Z1129,Z1129⟩,⟨(R Z1974 u104 104),(R Z6024 u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2943 57),(R Z6969 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4472,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1390,(R (R Z5380 u26 26) u90 90),Z1390,Z1390⟩,⟨(R u107 Z2235 107),(R Z6384 u104 104),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3199 126),Z7221,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z649 u78 78),Z4839,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z5540,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨Z2425,(R Z6616 u108 108),Z2425,Z2425⟩,⟨Z3454,(R Z7584 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3776,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z976,(R Z5155 u84 84),Z976,Z976⟩,⟨Z1833,(R Z5784 u117 117),Z1833,Z1833⟩,⟨Z2686,(R Z6865 u108 108),Z2686,Z2686⟩⟩,⟨⟨Z270,Z4205,Z270,Z270⟩,⟨(R u71 Z1169 71),Z5297,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2019 71),(R Z6096 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z470,Z4560,Z470,Z470⟩,⟨Z1475,(R (R Z5407 u26 26) u90 90),Z1475,Z1475⟩,⟨Z2262,(R Z6436 u108 108),Z2262,Z2262⟩,⟨Z3254,(R Z7330 u116 116),Z3254,Z3254⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4883,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1703 65),Z5655,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2446 107),(R (R Z6684 u104 104) u116 116),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3524,(R Z7639 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1070,(R Z5186 u84 84),Z1070,Z1070⟩,⟨Z1879,Z5852,Z1879,Z1879⟩,⟨(R u62 Z2790 62),Z6890,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4288 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u57 Z2102 57),(R Z6196 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3033 57),(R Z7091 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u107 Z526 107),Z4666,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1553,Z5449,Z1553,Z1553⟩,⟨Z2325,(R Z6488 u116 116),Z2325,Z2325⟩,⟨Z3337,(R Z7381 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u80 (R Z806 u78 78) 80),(R Z5071 u84 84),(R u80 (R Z806 u78 78) 80),(R u80 (R Z806 u78 78) 80)⟩,⟨Z1743,(R Z5683 u117 117),Z1743,Z1743⟩,⟨(R u121 Z2542 121),Z6742,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3609,(R (R Z7728 u108 108) u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3874,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,Z5211,Z1103,Z1103⟩,⟨Z1925,Z5976,Z1925,Z1925⟩,⟨(R u120 Z2858 120),Z6920,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z334,(R Z4356 u117 117),Z334,Z334⟩,⟨Z1360,(R (R (R Z5359 u26 26) u90 90) u117 117),Z1360,Z1360⟩,⟨Z2159,Z6260,Z2159,Z2159⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z7141 u108 108),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z580,(R (R Z4768 u26 26) u90 90),Z580,Z580⟩,⟨(R u96 Z1588 96),Z5492,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u62 Z2362 62),(R Z6560 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3386,(R Z7518 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z859,(R Z5092 u84 84),Z859,Z859⟩,⟨Z1763,Z5707,Z1763,Z1763⟩,⟨Z2611,(R Z6802 u108 108),Z2611,Z2611⟩,⟨Z3661,(R (R Z7766 u28 28) u116 116),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3750,(R Z7830 u116 116),(R u1 Z10 1)⟩,⟨Z942,(R (R Z5134 u84 84) u117 117),Z942,Z942⟩,⟨Z1821,Z5752,Z1821,Z1821⟩,⟨(R Z2663 u116 116),(R (R Z6843 u28 28) u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z194,(R Z4136 u84 84),Z194,Z194⟩,⟨(R u7 Z1139 7),Z5262,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1981 7),Z6036,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2949 121),(R Z6977 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4484,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1426 96),(R (R Z5392 u26 26) u90 90),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6396 u116 116),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R u126 Z3207 126),(R Z7251 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),Z4847,(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨(R u1 Z1666 1),Z5549,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2429,(R Z6636 u104 104),Z2429,Z2429⟩,⟨Z3489,(R Z7590 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3784,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z983,(R Z5167 u84 84),Z983,Z983⟩,⟨Z1837,Z5821,Z1837,Z1837⟩,⟨Z2732,(R (R Z6874 u104 104) u108 108),Z2732,Z2732⟩⟩,⟨⟨(R Z294 u78 78),Z4236,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1175 71),(R Z5303 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2024 u104 104),Z6116,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7016,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4568,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1484,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1484,Z1484⟩,⟨Z2268,Z6448,Z2268,Z2268⟩,⟨(R Z3259 u128 128),Z7337,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u71 Z745 71),Z4889,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1718,(R Z5659 u117 117),Z1718,Z1718⟩,⟨(R Z2475 u64 64),(R (R Z6695 u108 108) u116 116),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3546,(R (R Z7650 u28 28) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3839,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1075 u117 117),(R (R Z5196 u26 26) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1894,(R Z5865 u117 117),Z1894,Z1894⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6894,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4296 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1254 57),(R (R Z5332 u26 26) u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2119 121),Z6212,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3048 121),Z7109,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z540,(R Z4680 u117 117),Z540,Z540⟩,⟨Z1568,Z5456,Z1568,Z1568⟩,⟨Z2336,Z6512,Z2336,Z2336⟩,⟨Z3352,(R Z7491 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1750,(R Z5689 u117 117),Z1750,Z1750⟩,⟨Z2560,(R Z6754 u28 28),Z2560,Z2560⟩,⟨Z3620,(R Z7741 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3878,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1110,Z5221,Z1110,Z1110⟩,⟨Z1934,(R Z5990 u28 28),Z1934,Z1934⟩,⟨(R Z2877 u117 117),(R Z6949 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z340 7),Z4382,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1370,(R (R Z5365 u26 26) u90 90),Z1370,Z1370⟩,⟨Z2180,Z6272,Z2180,Z2180⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7156 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u80 Z589 80),(R (R Z4788 u26 26) u90 90),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1592,Z5502,Z1592,Z1592⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6572,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3422,(R (R Z7529 u28 28) u116 116),Z3422,Z3422⟩⟩,⟨⟨Z887,(R (R Z5098 u84 84) u117 117),Z887,Z887⟩,⟨(R Z1787 u43 43),(R Z5713 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2619,(R Z6808 u28 28),Z2619,Z2619⟩,⟨Z3689,(R Z7783 u108 108),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3755,(R (R (R Z7844 u104 104) u108 108) u116 116),(R u1 Z15 1)⟩,⟨(R Z964 u84 84),(R Z5141 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1825,(R Z5770 u117 117),Z1825,Z1825⟩,⟨Z2669,Z6850,Z2669,Z2669⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4152 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),Z5267,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1990 7),Z6056,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),Z6986,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4512,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5397 u26 26) u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2254,(R Z6410 u28 28),Z2254,Z2254⟩,⟨Z3211,(R (R Z7288 u108 108) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z705,Z4854,Z705,Z705⟩,⟨(R u1 Z1678 1),Z5565,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u107 Z2434 107),Z6652,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3501,(R Z7594 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,(R Z5173 u84 84),Z1032,Z1032⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z5834 u117 117),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨Z2741,(R (R Z6879 u108 108) u116 116),Z2741,Z2741⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4256 u26 26) u90 90),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R Z5313 u26 26) u90 90),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2052,Z6148,Z2052,Z2052⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7043 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z493,Z4588,Z493,Z493⟩,⟨Z1495,Z5420,Z1495,Z1495⟩,⟨Z2308,Z6464,Z2308,Z2308⟩,⟨Z3318,(R Z7353 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z751 71),(R Z5061 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1726,Z5666,Z1726,Z1726⟩,⟨(R u80 Z2484 80),(R Z6710 u116 116),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3575,(R Z7674 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1080,(R (R Z5201 u26 26) u90 90),Z1080,Z1080⟩,⟨Z1899,Z5898,Z1899,Z1899⟩,⟨Z2825,Z6898,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4308 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),(R (R Z5338 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),(R Z6228 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7122,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z555,(R Z4716 u117 117),Z555,Z555⟩,⟨Z1579,Z5466,Z1579,Z1579⟩,⟨Z2346,(R Z6526 u116 116),Z2346,Z2346⟩,⟨Z3359,Z7501,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1755,(R Z5694 u117 117),Z1755,Z1755⟩,⟨Z2585,(R Z6769 u28 28),Z2585,Z2585⟩,⟨Z3637,(R (R Z7749 u28 28) u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z160,Z3882,Z160,Z160⟩,⟨Z1119,Z5234,Z1119,Z1119⟩,⟨Z1950,Z6002,Z1950,Z1950⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6954 u104 104),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4396,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1376,(R (R (R Z5369 u26 26) u90 90) u117 117),Z1376,Z1376⟩,⟨Z2187,Z6292,Z2187,Z2187⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z7168 u108 108) u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u14 Z603 14),(R (R Z4793 u26 26) u90 90),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1605,Z5525,Z1605,Z1605⟩,⟨(R u126 Z2386 126),(R Z6584 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3428,(R (R Z7562 u108 108) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5107 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1791 u43 43),Z5726,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2634,(R Z6816 u116 116),Z2634,Z2634⟩,⟨Z3708,(R Z7798 u104 104),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z969,(R Z5150 u84 84),Z969,Z969⟩,⟨Z1829,Z5777,Z1829,Z1829⟩,⟨Z2676,(R Z6859 u108 108),Z2676,Z2676⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4184 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),Z5285,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1996 7),Z6080,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),(R Z6993 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z436,(R Z4540 u117 117),Z436,Z436⟩,⟨Z1464,(R (R Z5402 u26 26) u90 90),Z1464,Z1464⟩,⟨Z2258,Z6424,Z2258,Z2258⟩,⟨Z3231,Z7314,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z722 7),Z4862,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),Z5580,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2439 107),(R Z6668 u116 116),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3517,(R Z7601 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3822,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1047,(R (R Z5179 u84 84) u117 117),Z1047,Z1047⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z5842,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R u62 Z2777 62),Z6885,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4272 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R (R Z5319 u26 26) u90 90),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R Z2056 u56 56),Z6180,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3020 57),(R Z7066 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z518 u43 43),Z4644,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1499,Z5444,Z1499,Z1499⟩,⟨Z2318,(R Z6476 u104 104),Z2318,Z2318⟩,⟨Z3326,(R (R Z7358 u28 28) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u96 (R u80 Z801 80) 96),(R Z5066 u84 84),(R u96 (R u80 Z801 80) 96),(R u96 (R u80 Z801 80) 96)⟩,⟨Z1735,Z5671,Z1735,Z1735⟩,⟨(R u57 Z2512 57),Z6725,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3593,(R (R Z7695 u28 28) u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1098 u30 30),(R (R Z5206 u26 26) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1921 u117 117),(R Z5934 u104 104),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2849 u56 56),(R Z6907 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z330 71),Z4332,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1352,(R (R Z5355 u26 26) u90 90),Z1352,Z1352⟩,⟨Z2145,Z6245,Z2145,Z2145⟩,⟨(R Z3092 u64 64),(R Z7131 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z574,(R Z4754 u84 84),Z574,Z574⟩,⟨(R u96 Z1583 96),(R Z5484 u117 117),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u62 Z2354 62),(R Z6546 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3380,(R Z7508 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1759,Z5700,Z1759,Z1759⟩,⟨Z2605,Z6793,Z2605,Z2605⟩,⟨Z3647,(R (R Z7757 u28 28) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z164,Z3934,Z164,Z164⟩,⟨Z1125,Z5252,Z1125,Z1125⟩,⟨Z1968,(R Z6012 u104 104),Z1968,Z1968⟩,⟨(R u57 Z2939 57),(R Z6961 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4416,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1384,(R (R Z5375 u26 26) u90 90),Z1384,Z1384⟩,⟨(R u107 Z2230 107),Z6368,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 Z3191 62),(R Z7186 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z641,(R (R Z4798 u26 26) u90 90),Z641,Z641⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5530,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2401,(R Z6596 u116 116),Z2401,Z2401⟩,⟨Z3445,Z7572,Z3445,Z3445⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5111 u84 84) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u107 Z1799 107),Z5732,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2655,(R Z6824 u104 104),Z2655,Z2655⟩,⟨Z3727,(R (R Z7810 u104 104) u116 116),Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,(R (R Z7823 u104 104) u108 108),(R u1 Z5 1)⟩,⟨Z935,(R Z5131 u84 84),Z935,Z935⟩,⟨Z1818,Z5742,Z1818,Z1818⟩,⟨(R Z2660 u116 116),(R Z6840 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4128 u26 26) u84 84) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1132 7),Z5258,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1975,Z6029,Z1975,Z1975⟩,⟨(R u57 Z2945 57),(R Z6972 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4473,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1391,(R (R Z5381 u26 26) u90 90),Z1391,Z1391⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6386 u108 108),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R u126 Z3204 126),(R Z7228 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z650 u78 78),Z4842,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5541,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R Z2426 u43 43),Z6620,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3456,(R Z7586 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3778,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z977,(R Z5156 u84 84),Z977,Z977⟩,⟨Z1834,(R Z5785 u117 117),Z1834,Z1834⟩,⟨(R Z2689 u56 56),(R Z6867 u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z285,Z4208,Z285,Z285⟩,⟨(R u71 Z1171 71),(R Z5299 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2021 71),Z6100,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),Z7003,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z481,Z4562,Z481,Z481⟩,⟨Z1476,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1476,Z1476⟩,⟨(R Z2264 u43 43),Z6440,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3256,Z7332,Z3256,Z3256⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4884,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1704 65),Z5656,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2451,(R Z6688 u104 104),Z2451,Z2451⟩,⟨Z3531,(R Z7641 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3833,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1072 u117 117),(R (R Z5189 u84 84) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1885,Z5855,Z1885,Z1885⟩,⟨(R u62 Z2792 62),(R Z6891 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4290 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,(R (R Z5325 u26 26) u90 90),Z1235,Z1235⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6200,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3045 121),(R Z7097 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u107 Z529 107),Z4668,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1564,(R Z5450 u117 117),Z1564,Z1564⟩,⟨Z2330,Z6492,Z2330,Z2330⟩,⟨Z3339,(R (R Z7393 u108 108) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z811,(R Z5072 u84 84),Z811,Z811⟩,⟨Z1744,Z5685,Z1744,Z1744⟩,⟨(R u121 Z2547 121),(R Z6743 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,(R Z7735 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3875,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,Z5215,Z1105,Z1105⟩,⟨Z1927,Z5980,Z1927,Z1927⟩,⟨(R u120 Z2859 120),Z6921,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4364,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1363 u28 28),(R (R Z5361 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2161,Z6264,Z2161,Z2161⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7143 u116 116),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u80 Z583 80),(R (R Z4784 u26 26) u90 90),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u96 Z1589 96),Z5494,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R (R Z6562 u28 28) u116 116),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3388,(R Z7520 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z864,(R Z5094 u84 84),Z864,Z864⟩,⟨Z1764,Z5709,Z1764,Z1764⟩,⟨(R Z2612 u116 116),(R Z6804 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3663,(R (R Z7768 u28 28) u116 116),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3752,(R Z7832 u116 116),(R u1 Z12 1)⟩,⟨Z943,(R Z5136 u84 84),Z943,Z943⟩,⟨Z1822,Z5761,Z1822,Z1822⟩,⟨(R Z2664 u116 116),(R (R Z6844 u28 28) u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4144 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),Z5263,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1984 7),Z6040,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2950 121),(R Z6978 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4488,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1427 96),(R (R (R Z5393 u26 26) u90 90) u117 117),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R u107 Z2240 107) u108 108),Z6400,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨(R u126 Z3208 126),(R (R Z7253 u28 28) u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),Z4848,(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨(R u1 Z1672 1),Z5560,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2430,(R Z6640 u108 108),Z2430,Z2430⟩,⟨Z3491,(R Z7591 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3787,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z986,(R (R Z5168 u84 84) u117 117),Z986,Z986⟩,⟨Z1838,(R Z5824 u117 117),Z1838,Z1838⟩,⟨Z2735,(R (R Z6876 u104 104) u116 116),Z2735,Z2735⟩⟩,⟨⟨(R Z295 u78 78),(R Z4240 u117 117),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1182,Z5306,Z1182,Z1182⟩,⟨Z2032,Z6124,Z2032,Z2032⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7020 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4576 u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1485,(R (R (R Z5414 u26 26) u90 90) u117 117),Z1485,Z1485⟩,⟨Z2295,Z6452,Z2295,Z2295⟩,⟨(R Z3260 u128 128),(R Z7339 u108 108),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u71 Z746 71),Z4897,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1720,Z5661,Z1720,Z1720⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6700 u108 108),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3547,Z7654,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,(R (R Z5197 u26 26) u90 90),Z1076,Z1076⟩,⟨Z1895,(R Z5871 u117 117),Z1895,Z1895⟩,⟨(R u126 Z2815 126),Z6895,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4297 u26 26) u90 90) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1274 121),(R (R Z5333 u26 26) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6216 u104 104),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3055 121),Z7112,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z546,(R Z4696 u117 117),Z546,Z546⟩,⟨Z1569,Z5458,Z1569,Z1569⟩,⟨Z2342,(R Z6516 u104 104),Z2342,Z2342⟩,⟨Z3353,Z7495,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1752,Z5691,Z1752,Z1752⟩,⟨Z2576,Z6757,Z2576,Z2576⟩,⟨Z3632,(R Z7742 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3879,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,Z5227,Z1114,Z1114⟩,⟨Z1937,(R Z5992 u28 28),Z1937,Z1937⟩,⟨(R u120 Z2908 120),Z6950,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4384,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1372,(R (R Z5366 u26 26) u90 90),Z1372,Z1372⟩,⟨(R Z2183 u108 108),(R Z6276 u104 104),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7158 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4789 u26 26) u90 90),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1594,Z5521,Z1594,Z1594⟩,⟨(R u126 Z2377 126),Z6576,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3424,Z7533,Z3424,Z3424⟩⟩,⟨⟨(R Z889 u26 26),(R Z5100 u84 84),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1788,Z5715,Z1788,Z1788⟩,⟨Z2620,Z6811,Z2620,Z2620⟩,⟨Z3690,(R Z7785 u116 116),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R (R Z7848 u104 104) u116 116),(R u1 Z16 1)⟩,⟨(R Z966 u84 84),(R Z5142 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1826,Z5772,Z1826,Z1826⟩,⟨Z2670,(R Z6852 u108 108),Z2670,Z2670⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4160 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),Z5270,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1992 7),(R Z6064 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),(R Z6988 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4516,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,(R (R Z5398 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2255,(R Z6412 u28 28),Z2255,Z2255⟩,⟨Z3228,(R Z7290 u116 116),Z3228,Z3228⟩⟩,⟨⟨(R u7 Z716 7),Z4857,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),Z5566,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2435,(R Z6656 u104 104),Z2435,Z2435⟩,⟨Z3503,(R (R Z7595 u28 28) u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1041,(R Z5176 u84 84),Z1041,Z1041⟩,⟨(R (R Z1866 u104 104) u108 108),Z5838,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2743,(R Z6880 u108 108),Z2743,Z2743⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4260 u26 26) u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5315 u26 26) u90 90),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R Z2053 u56 56),(R Z6152 u104 104),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7051 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z514,Z4624,Z514,Z514⟩,⟨Z1496,Z5423,Z1496,Z1496⟩,⟨Z2310,Z6468,Z2310,Z2310⟩,⟨Z3319,(R Z7355 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u96 (R u80 Z790 80) 96),(R Z5062 u84 84),(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨Z1729,Z5667,Z1729,Z1729⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),Z6713,(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3579,(R Z7676 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,(R (R Z5202 u26 26) u90 90),Z1082,Z1082⟩,⟨Z1902,Z5918,Z1902,Z1902⟩,⟨Z2836,(R Z6899 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z327 71),Z4316,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1280 121),(R (R Z5339 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),Z6232,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),(R Z7124 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z561,(R Z4720 u117 117),Z561,Z561⟩,⟨(R u96 Z1580 96),Z5467,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2347,Z6532,Z2347,Z2347⟩,⟨Z3372,(R Z7502 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1756,Z5696,Z1756,Z1756⟩,⟨Z2586,Z6772,Z2586,Z2586⟩,⟨Z3642,(R (R Z7752 u28 28) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z161,Z3883,Z161,Z161⟩,⟨Z1121,Z5247,Z1121,Z1121⟩,⟨Z1957,Z6004,Z1957,Z1957⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z6955 u108 108),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4400,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1378,(R (R Z5371 u26 26) u90 90),Z1378,Z1378⟩,⟨(R Z2188 u108 108),Z6352,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7176,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u14 Z606 14),(R (R Z4794 u26 26) u90 90),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u96 Z1634 96),Z5526,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u126 Z2388 126),(R Z6588 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3430,(R Z7563 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5108 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u107 Z1793 107),(R Z5728 u117 117),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2635,Z6818,Z2635,Z2635⟩,⟨Z3710,(R Z7799 u108 108),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z971,(R Z5151 u84 84),Z971,Z971⟩,⟨Z1830,Z5778,Z1830,Z1830⟩,⟨Z2680,(R Z6861 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4192 u26 26) u90 90),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u71 Z1163 71),(R Z5288 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1997 7),(R Z6084 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2958 121),(R Z6995 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z440,Z4548,Z440,Z440⟩,⟨(R Z1469 u30 30),(R (R Z5403 u26 26) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2259,Z6426,Z2259,Z2259⟩,⟨(R Z3232 u64 64),Z7320,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4863,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),(R Z5583 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2440 107),Z6672,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3519,(R Z7619 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1049,(R Z5181 u84 84),Z1049,Z1049⟩,⟨Z1871,Z5846,Z1871,Z1871⟩,⟨(R u62 Z2780 62),Z6887,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4274 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u96 Z1222 96),(R (R Z5320 u26 26) u90 90),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2083,Z6184,Z2083,Z2083⟩,⟨(R u57 Z3022 57),(R Z7085 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z519 u43 43),Z4646,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5446,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2319,(R Z6480 u108 108),Z2319,Z2319⟩,⟨Z3327,(R (R Z7360 u28 28) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u80 Z802 80),(R Z5067 u84 84),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1738,Z5680,Z1738,Z1738⟩,⟨(R u57 Z2518 57),(R Z6726 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3594,Z7699,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z87,Z3866,Z87,Z87⟩,⟨(R Z1100 u30 30),(R (R Z5207 u26 26) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1922 u117 117),Z5942,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2850 u56 56),Z6911,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z331 71),Z4340,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1353,(R (R Z5356 u26 26) u90 90),Z1353,Z1353⟩,⟨Z2149,Z6248,Z2149,Z2149⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7133 u28 28) u108 108),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z575,(R Z4756 u84 84),Z575,Z575⟩,⟨(R u96 Z1584 96),Z5487,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u62 Z2356 62),(R Z6548 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3382,(R Z7510 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1760,Z5701,Z1760,Z1760⟩,⟨(R Z2607 u116 116),Z6795,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3649,(R (R (R Z7759 u28 28) u104 104) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z165,(R (R Z3988 u26 26) u90 90),Z165,Z165⟩,⟨Z1126,Z5253,Z1126,Z1126⟩,⟨(R Z1971 u104 104),(R Z6016 u108 108),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2940 57),Z6965,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z387,Z4420,Z387,Z387⟩,⟨Z1387,(R (R Z5376 u26 26) u90 90),Z1387,Z1387⟩,⟨(R u107 Z2232 107),Z6376,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7203,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z644,Z4801,Z644,Z644⟩,⟨(R u96 Z1643 96),Z5534,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2404,Z6600,Z2404,Z2404⟩,⟨Z3446,(R Z7576 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5113 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1803,(R Z5734 u117 117),Z1803,Z1803⟩,⟨Z2656,(R Z6829 u28 28),Z2656,Z2656⟩,⟨Z3729,(R Z7812 u108 108),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3738,(R (R Z7825 u104 104) u116 116),(R u1 Z6 1)⟩,⟨Z938,(R Z5132 u84 84),Z938,Z938⟩,⟨Z1819,(R Z5743 u117 117),Z1819,Z1819⟩,⟨(R Z2661 u116 116),(R Z6841 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4131 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u7 Z1135 7),Z5260,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1976 u104 104),Z6030,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2947 57),Z6973,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4475,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1392,(R (R Z5390 u26 26) u90 90),Z1392,Z1392⟩,⟨(R (R u107 Z2237 107) u108 108),Z6392,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R u126 Z3205 126),Z7232,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z651,Z4843,Z651,Z651⟩,⟨Z1659,Z5544,Z1659,Z1659⟩,⟨(R Z2427 u43 43),Z6628,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3458,(R Z7588 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3780,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z980,(R Z5165 u84 84),Z980,Z980⟩,⟨Z1835,Z5788,Z1835,Z1835⟩,⟨Z2723,Z6868,Z2723,Z2723⟩⟩,⟨⟨Z289,Z4212,Z289,Z289⟩,⟨(R u71 Z1172 71),Z5301,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2022 71),Z6104,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),(R Z7004 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4564,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1479,(R (R Z5410 u26 26) u90 90),Z1479,Z1479⟩,⟨(R Z2266 u43 43),(R Z6442 u116 116),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3257,(R Z7333 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4887,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1706,Z5657,Z1706,Z1706⟩,⟨Z2454,(R Z6692 u108 108),Z2454,Z2454⟩,⟨Z3534,(R Z7646 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3835,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1073 u117 117),(R (R Z5193 u26 26) u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1888,Z5856,Z1888,Z1888⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6892,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4292 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),(R (R Z5326 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2115 121),Z6204,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3046 121),Z7101,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4672,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1565,Z5452,Z1565,Z1565⟩,⟨Z2332,Z6500,Z2332,Z2332⟩,⟨Z3341,Z7489,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,Z5687,Z1746,Z1746⟩,⟨(R u121 Z2548 121),(R Z6744 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3611,(R (R Z7737 u28 28) u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3876,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1107,Z5216,Z1107,Z1107⟩,⟨Z1928,Z5984,Z1928,Z1928⟩,⟨(R u120 Z2860 120),(R Z6922 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4376,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),(R (R Z5362 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2162,Z6268,Z2162,Z2162⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),Z7152,(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u80 Z584 80),(R (R Z4785 u26 26) u90 90),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1590,(R Z5495 u117 117),Z1590,Z1590⟩,⟨(R u62 Z2365 62),(R (R Z6564 u28 28) u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3390,(R Z7525 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z877,(R Z5095 u84 84),Z877,Z877⟩,⟨Z1765,Z5710,Z1765,Z1765⟩,⟨Z2613,Z6806,Z2613,Z2613⟩,⟨Z3675,(R Z7772 u108 108),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3753,(R (R Z7835 u104 104) u116 116),(R u1 Z13 1)⟩,⟨Z958,(R Z5137 u84 84),Z958,Z958⟩,⟨Z1823,Z5768,Z1823,Z1823⟩,⟨Z2665,(R (R Z6846 u28 28) u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4148 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5264 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1986 7),Z6048,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),(R Z6980 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4500 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1430,(R (R Z5395 u26 26) u90 90),Z1430,Z1430⟩,⟨(R u107 Z2241 107),Z6404,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3209 126),(R (R Z7255 u28 28) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4852,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u1 Z1674 1),Z5561,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u107 Z2432 107),Z6644,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3498,(R (R Z7592 u28 28) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,(R Z5171 u84 84),Z989,Z989⟩,⟨Z1839,(R Z5828 u117 117),Z1839,Z1839⟩,⟨Z2738,(R Z6877 u104 104),Z2738,Z2738⟩⟩,⟨⟨Z296,Z4248,Z296,Z296⟩,⟨(R Z1203 u32 32),(R Z5309 u117 117),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2041,(R Z6130 u28 28),Z2041,Z2041⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7023 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4582,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1487,(R (R Z5417 u26 26) u90 90),Z1487,Z1487⟩,⟨Z2299,(R Z6456 u28 28),Z2299,Z2299⟩,⟨(R Z3261 u128 128),(R Z7341 u116 116),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1723,Z5664,Z1723,Z1723⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6704 u116 116),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3550,Z7661,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,(R (R Z5198 u26 26) u90 90),Z1077,Z1077⟩,⟨Z1897,Z5874,Z1897,Z1897⟩,⟨(R u126 Z2816 126),(R Z6896 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4298 u26 26) u90 90) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),(R (R Z5334 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6224,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7114 u108 108),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z548,Z4704,Z548,Z548⟩,⟨Z1571,(R Z5460 u117 117),Z1571,Z1571⟩,⟨Z2344,(R Z6520 u108 108),Z2344,Z2344⟩,⟨Z3355,(R Z7497 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1753,Z5692,Z1753,Z1753⟩,⟨Z2581,Z6758,Z2581,Z2581⟩,⟨Z3633,(R (R Z7743 u28 28) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,⟨Z1115,Z5228,Z1115,Z1115⟩,⟨Z1943,Z5996,Z1943,Z1943⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z6951,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4390,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1373,(R (R Z5367 u26 26) u90 90),Z1373,Z1373⟩,⟨(R Z2185 u108 108),Z6284,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7159 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z599,(R (R Z4791 u26 26) u90 90),Z599,Z599⟩,⟨Z1597,Z5522,Z1597,Z1597⟩,⟨(R u126 Z2380 126),Z6578,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3425,(R Z7535 u108 108),Z3425,Z3425⟩⟩,⟨⟨Z897,(R Z5103 u84 84),Z897,Z897⟩,⟨(R Z1789 u43 43),Z5716,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2623,Z6812,Z2623,Z2623⟩,⟨Z3691,(R (R Z7789 u104 104) u116 116),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,(R (R Z7849 u108 108) u116 116),(R u1 Z17 1)⟩,⟨(R Z967 u84 84),(R Z5143 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1827,Z5773,Z1827,Z1827⟩,⟨Z2674,Z6856,Z2674,Z2674⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4164 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),Z5271,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1993 7),Z6068,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),(R Z6990 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4524,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1459,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1459,Z1459⟩,⟨Z2256,Z6416,Z2256,Z2256⟩,⟨Z3229,Z7308,Z3229,Z3229⟩⟩,⟨⟨(R u7 Z719 7),Z4860,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),(R Z5573 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2437,(R Z6660 u108 108),Z2437,Z2437⟩,⟨Z3505,(R Z7596 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3805,Z35,Z35⟩,⟨Z1044,(R Z5177 u84 84),Z1044,Z1044⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5839 u117 117),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2744,(R Z6881 u116 116),Z2744,Z2744⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4266 u26 26) u90 90),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5316 u26 26) u90 90),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R Z2054 u56 56),(R Z6164 u116 116),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3018,(R Z7058 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z515 u43 43),Z4632,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1497,(R Z5427 u117 117),Z1497,Z1497⟩,⟨Z2313,Z6470,Z2313,Z2313⟩,⟨Z3321,(R Z7356 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u80 Z791 80),(R Z5063 u84 84),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1731,(R Z5668 u117 117),Z1731,Z1731⟩,⟨Z2507,(R Z6721 u28 28),Z2507,Z2507⟩,⟨Z3589,(R (R Z7683 u108 108) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1086,(R (R Z5203 u26 26) u90 90),Z1086,Z1086⟩,⟨Z1919,Z5926,Z1919,Z1919⟩,⟨Z2839,Z6900,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z328 71),Z4324,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1282 u90 90),(R (R Z5352 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2136,Z6240,Z2136,Z2136⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7126 u116 116),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4732,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u96 Z1581 96),Z5468,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2348,(R Z6536 u28 28),Z2348,Z2348⟩,⟨Z3373,Z7503,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1757,Z5697,Z1757,Z1757⟩,⟨Z2593,Z6773,Z2593,Z2593⟩,⟨Z3644,(R Z7753 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z162,Z3885,Z162,Z162⟩,⟨Z1123,Z5248,Z1123,Z1123⟩,⟨Z1959,Z6006,Z1959,Z1959⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z6957 u116 116),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4404,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1379,(R (R Z5372 u26 26) u90 90),Z1379,Z1379⟩,⟨(R u107 Z2226 107),(R Z6362 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7178 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u14 Z609 14),(R (R (R Z4795 u26 26) u90 90) u117 117),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u96 Z1637 96),Z5527,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u126 Z2391 126),Z6592,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3437,Z7567,Z3437,Z3437⟩⟩,⟨⟨(R Z913 u84 84),(R Z5109 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u107 Z1796 107),Z5730,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2651,Z6822,Z2651,Z2651⟩,⟨Z3713,(R Z7801 u116 116),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z973,(R Z5152 u84 84),Z973,Z973⟩,⟨Z1831,Z5781,Z1831,Z1831⟩,⟨Z2681,Z6863,Z2681,Z2681⟩⟩,⟨⟨(R u14 Z265 14),Z4196,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u71 Z1165 71),Z5292,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),Z6092,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2959 121),(R (R Z6996 u28 28) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u14 Z453 14),Z4552,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1470 u30 30),(R (R (R Z5404 u26 26) u90 90) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2260,Z6428,Z2260,Z2260⟩,⟨(R Z3233 u64 64),(R Z7322 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4866,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),Z5586,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2441,(R (R Z6676 u104 104) u108 108),Z2441,Z2441⟩,⟨Z3521,(R (R Z7628 u108 108) u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3824,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1054,(R Z5182 u84 84),Z1054,Z1054⟩,⟨Z1874,(R Z5848 u117 117),Z1874,Z1874⟩,⟨(R u62 Z2781 62),Z6888,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4276 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R (R Z5321 u26 26) u90 90),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R u57 Z2089 57),Z6188,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3029 57),Z7087,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z522,Z4648,Z522,Z522⟩,⟨(R u126 Z1535 126),Z5447,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2320,Z6484,Z2320,Z2320⟩,⟨Z3328,Z7364,Z3328,Z3328⟩⟩,⟨⟨(R u96 (R u80 Z803 80) 96),(R Z5068 u84 84),(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨Z1740,Z5681,Z1740,Z1740⟩,⟨(R u121 Z2535 121),(R Z6738 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3595,(R Z7716 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3868,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1101 u30 30),Z5208,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1923 u117 117),Z5964,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 Z2856 120),(R Z6915 u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4344,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,(R (R Z5357 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2151,Z6252,Z2151,Z2151⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7135 u28 28) u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u80 Z577 80),(R Z4762 u84 84),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u96 Z1585 96),Z5488,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R (R Z6552 u28 28) u104 104),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3384,(R Z7512 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z854 65),(R Z5088 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1761,(R Z5703 u117 117),Z1761,Z1761⟩,⟨(R Z2608 u116 116),(R Z6796 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3651,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z166,Z4004,Z166,Z166⟩,⟨Z1127,(R Z5254 u117 117),Z1127,Z1127⟩,⟨(R Z1972 u104 104),Z6020,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2941 57),(R Z6966 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4469,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1388,(R (R Z5377 u26 26) u90 90),Z1388,Z1388⟩,⟨(R u107 Z2233 107),Z6380,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3197 126),Z7209,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z646 u78 78),Z4821,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z5536,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨Z2411,Z6604,Z2411,Z2411⟩,⟨Z3447,(R Z7578 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z917,(R Z5127 u84 84),Z917,Z917⟩,⟨(R u107 Z1805 107),Z5738,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2657,Z6832,Z2657,Z2657⟩,⟨Z3732,(R (R Z7813 u108 108) u116 116),Z3732,Z3732⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35253 ok35253)
