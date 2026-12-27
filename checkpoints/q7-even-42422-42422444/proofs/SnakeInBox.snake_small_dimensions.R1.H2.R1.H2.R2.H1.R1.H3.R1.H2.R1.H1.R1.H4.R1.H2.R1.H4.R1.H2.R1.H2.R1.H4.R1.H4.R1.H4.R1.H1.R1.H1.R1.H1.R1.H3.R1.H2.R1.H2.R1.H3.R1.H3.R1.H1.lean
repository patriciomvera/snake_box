import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s34889 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391829) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 1080990363466727526) (lf 12013838499) (lf 12013838499)) (node (lf 14564253893) (lf 1080980466318344244) (lf 14564253893) (lf 14564253893)) (node (lf 1859683) (lf 8559964871516177481748) (lf 1859683) (lf 1859683))) (node (node (lf 86321394720901) (lf 3187075) (lf 86321394720901) (lf 86321394720901)) (node (lf 837765199746654346) (lf 8486457122796149047324) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449731147) (lf 1080987063388209206) (lf 7449731147) (lf 7449731147)) (node (lf 15638257893) (lf 828750302432985110) (lf 15638257893) (lf 15638257893))) (node (node (lf 14161207443) (lf 954857684640038923) (lf 14161207443) (lf 14161207443)) (node (lf 91882494649641645491159056) (lf 1080976068271767592) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311307415701) (lf 8486457149184428113996) (lf 119311307415701) (lf 119311307415701)) (node (lf 1859795) (lf 7453232287984164061210) (lf 1859795) (lf 1859795))) (node (node (lf 15944730714125) (lf 1026922976333217803) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575583) (lf 8412634126500250615852) (lf 12953575583) (lf 12953575583)) (node (lf 999920078253867210) (lf 828743704692031500) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227941) (lf 8560262117887677497380) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204359) (lf 3162463) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 774704901304713244) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 50032947060803) (lf 1035953265466703924) (lf 50032947060803) (lf 50032947060803)) (node (lf 57731139264581) (lf 7010501419716539875348) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 647185) (lf 864776894657298443) (lf 647185) (lf 647185)) (node (lf 130304007577771) (lf 1008900880973791272) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750412365) (lf 8412670162993851039802) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175177901) (lf 7969732112650693017622) (lf 16175177901) (lf 16175177901))) (node (node (lf 116558702747794) (lf 112155286732811) (lf 116558702747794) (lf 116558702747794)) (node (lf 3959857203) (lf 119853881704488) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151126) (lf 963886875604074580) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1818814) (lf 8560027928508030550048) (lf 1818814) (lf 1818814))) (node (node (lf 990879889489035404) (lf 1008911876090232843) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1597507) (lf 1026915280154820652) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 7453160222693544607756) (lf 1826911) (lf 1826911)) (node (lf 3178801) (lf 936849888703545382) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483134469) (lf 3506533) (lf 2483134469) (lf 2483134469)) (node (lf 10846928735012546469922) (lf 963856087936040988) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 44535388921869) (lf 963875879145439286) (lf 44535388921869) (lf 44535388921869)) (node (lf 1062977070777794724) (lf 7010555462912068419604) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1695879) (lf 3624206347) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 105557411676200) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556881) (lf 8486529196882861523002) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194287) (lf 8560081966206000955414) (lf 16175194287) (lf 16175194287))) (node (node (lf 188437) (lf 125353654517812) (lf 188437) (lf 188437)) (node (lf 4228341803) (lf 963864884029063212) (lf 4228341803) (lf 4228341803)) (node (lf 1777753) (lf 1080980466318524500) (lf 1777753) (lf 1777753)) (node (lf 3227913) (lf 7969930276531855818784) (lf 3227913) (lf 3227913))) (node (node (lf 10671579287) (lf 981901276059746388) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 918836583665713204) (lf 1613893) (lf 1613893)) (node (lf 15101321375) (lf 7969714092754625363980) (lf 15101321375) (lf 15101321375)) (node (lf 3391803) (lf 7453277332776530870314) (lf 3391803) (lf 3391803)))) (node (node (node (lf 335889) (lf 3285391) (lf 335889) (lf 335889)) (node (lf 7046766631) (lf 7822257242551085383708) (lf 7046766631) (lf 7046766631)) (node (lf 121510062301325) (lf 1026937269984591926) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407143526599) (lf 7674728321559367811092) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10805715085) (lf 125351036780555) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 1035930175722176552) (lf 16040452263) (lf 16040452263)) (node (lf 14430134467) (lf 8486466149786613104704) (lf 14430134467) (lf 14430134467)) (node (lf 132507192074449) (lf 8560199059796312801302) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 102815008792731) (lf 119852807667723) (lf 102815008792731) (lf 102815008792731)) (node (lf 483357) (lf 7822257251347178405932) (lf 483357) (lf 483357)) (node (lf 52232909840411) (lf 8855464095949909688410) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211543) (lf 7010555471708161441828) (lf 3211543) (lf 3211543))) (node (node (lf 123705863938193) (lf 117657073172566) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840311429) (lf 105560230330420) (lf 125907840311429) (lf 125907840311429)) (node (lf 1585320401457315872) (lf 7969786150348663422988) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293511) (lf 8781695110963702595632) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155659) (lf 3539285) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 85765396955164) (lf 15235080355) (lf 15235080355)) (node (lf 15638143175) (lf 1035945568885194804) (lf 15638143175) (lf 15638143175)) (node (lf 7181492323) (lf 7969687075554907602964) (lf 7181492323) (lf 7181492323))) (node (node (lf 95118293049477) (lf 9060024331) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131685) (lf 8412679153700431380508) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 126450951569462) (lf 14027448523) (lf 14027448523)) (node (lf 1908967) (lf 7674566193072293806102) (lf 1908967) (lf 1908967))) (node (node (lf 1220629) (lf 1026915279751708683) (lf 1220629) (lf 1220629)) (node (lf 132504104607919) (lf 1026937269984591912) (lf 132504104607919) (lf 132504104607919)) (node (lf 972894631594852500) (lf 8855401037858544992332) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7986798679) (lf 7674611231267590848538) (lf 7986798679) (lf 7986798679))) (node (node (lf 121506840682651) (lf 102261695397899) (lf 121506840682651) (lf 121506840682651)) (node (lf 1581121) (lf 8486457131592242069548) (lf 1581121) (lf 1581121)) (node (lf 999919527894007962) (lf 7453151215494289850380) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260711) (lf 828755801064947750) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335435) (lf 3318163) (lf 1335435) (lf 1335435)) (node (lf 125355869642914) (lf 7822194192156302082076) (lf 125355869642914) (lf 125355869642914)) (node (lf 99739700883462732043010058) (lf 1080990361923141684) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1603338648727339044) (lf 8560027921910960783380) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 647215) (lf 963856087935844363) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 102258474123304) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632502292496) (lf 8043744288718243676218) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1080994217999302828) (lf 828753600967917590) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1237015) (lf 116557561364532) (lf 1237015) (lf 1237015)) (node (lf 102266595197074) (lf 123152416636968) (lf 102266595197074) (lf 102266595197074)) (node (lf 122610110881991) (lf 8486484175180238897236) (lf 122610110881991) (lf 122610110881991)) (node (lf 3187075) (lf 7453232291282698944544) (lf 3187075) (lf 3187075))) (node (node (lf 4228128799) (lf 1035933474257109003) (lf 4228128799) (lf 4228128799)) (node (lf 6644359235) (lf 102258474139700) (lf 6644359235) (lf 6644359235)) (node (lf 53332690001951) (lf 6125012663782550487052) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309873) (lf 1071957877524906022) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000375941) (lf 3424615) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912193109418018) (lf 1035913683047710748) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1495239061920104460) (lf 105560230330422) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 57731273252903) (lf 7969786154746709934100) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7600842271574581133446) (lf 112159246352424) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 119852807667752) (lf 7449468971) (lf 7449468971)) (node (lf 16174948497) (lf 7896125303430559924288) (lf 16174948497) (lf 16174948497)) (node (lf 1974385) (lf 972878684648833046) (lf 1974385) (lf 1974385))) (node (node (lf 270357) (lf 9060565044) (lf 270357) (lf 270357)) (node (lf 105015911276715) (lf 1035922479140732972) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288981) (lf 8855419057754612645974) (lf 6510288981) (lf 6510288981)) (node (lf 3178765) (lf 828753601907441700) (lf 3178765) (lf 3178765))) (node (node (lf 14966579351) (lf 1026937272601968724) (lf 14966579351) (lf 14966579351)) (node (lf 11953940561512599404548) (lf 1008908577555300404) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 14967070927) (lf 7453223273088327909388) (lf 14967070927) (lf 14967070927)) (node (lf 3309887) (lf 7674728333653995716650) (lf 3309887) (lf 3309887)))) (node (node (node (lf 221195) (lf 3408241) (lf 221195) (lf 221195)) (node (lf 7046832169) (lf 7822284264148849655836) (lf 7046832169) (lf 7046832169)) (node (lf 8707854109071898132676) (lf 981902372551442486) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1071984270166999238) (lf 7969903248337021779988) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 14027071633) (lf 9060565032) (lf 14027071633) (lf 14027071633)) (node (lf 62125695688745) (lf 954868679756480552) (lf 62125695688745) (lf 62125695688745)) (node (lf 8043744303020015894674) (lf 8412697187890150195264) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507057856689) (lf 8781623039076013375510) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 120409073885339) (lf 126452897726518) (lf 120409073885339) (lf 120409073885339)) (node (lf 434221) (lf 8412553061706957799468) (lf 434221) (lf 434221)) (node (lf 1558297154224209946) (lf 8855464099248444571744) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3408153) (lf 8191147092427720228900) (lf 3408153) (lf 3408153))) (node (node (lf 1008894837821505680) (lf 1035947767908483083) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 56630687883331) (lf 981896874993221684) (lf 56630687883331) (lf 56630687883331)) (node (lf 123710025212113) (lf 936849886958714892) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244363) (lf 1071964475802632260) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548883) (lf 3490135) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 954848888546983964) (lf 1351717) (lf 1351717)) (node (lf 15638143185) (lf 1026940568519524404) (lf 15638143185) (lf 15638143185)) (node (lf 7181459491) (lf 828750302298767380) (lf 7181459491) (lf 7181459491))) (node (node (lf 6346382602072256233604) (lf 774704900767711243) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 94561490010152) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 8043645209526441345082) (lf 13893198023) (lf 13893198023)) (node (lf 1974505) (lf 8781370837496880168982) (lf 1974505) (lf 1974505))) (node (node (lf 5704491029) (lf 9060139060) (lf 5704491029) (lf 5704491029)) (node (lf 132504104607889) (lf 981902372551442472) (lf 132504104607889) (lf 132504104607889)) (node (lf 48934106587207) (lf 1026932872340865100) (lf 48934106587207) (lf 48934106587207)) (node (lf 1900760) (lf 6125057710773940551712) (lf 1900760) (lf 1900760))) (node (node (lf 88521223348365) (lf 954868683179196480) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389105) (lf 8486466138791496826924) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832853149) (lf 8559955859918876213260) (lf 14832853149) (lf 14832853149)) (node (lf 3522857) (lf 7305703377987562766374) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597603) (lf 3440993) (lf 1597603) (lf 1597603)) (node (lf 125355869642884) (lf 8412490002516081475612) (lf 125355869642884) (lf 125355869642884)) (node (lf 120410416439491) (lf 954865381221548086) (lf 120410416439491) (lf 120410416439491)) (node (lf 130307766132933) (lf 7674593213570546450452) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1302673) (lf 85769020735499) (lf 1302673) (lf 1302673)) (node (lf 792728653582860428) (lf 117653515960360) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085573325) (lf 8855401027962940342330) (lf 123709085573325) (lf 123709085573325)) (node (lf 61030076833839) (lf 8560036930209727168534) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5838725143) (lf 119855827861556) (lf 5838725143) (lf 5838725143)) (node (lf 34638307581975) (lf 126450951569448) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631447) (lf 8486511196778003169364) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293443) (lf 7453250305681208459296) (lf 3293443) (lf 3293443))) (node (node (lf 6375596059) (lf 954875280517398604) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 117653515976756) (lf 14161584323) (lf 14161584323)) (node (lf 12913153249393488019486) (lf 8191048000041778364428) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3506485) (lf 8560172046994641551398) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221666949) (lf 3359083) (lf 13221666949) (lf 13221666949)) (node (lf 126455045701766) (lf 918820090991263772) (lf 126455045701766) (lf 126455045701766)) (node (lf 121510062301387) (lf 981896874993221686) (lf 121510062301387) (lf 121510062301387)) (node (lf 108203214782563847118798886) (lf 936849887495585812) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3288473613) (lf 116557561364520) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 7113981992) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 8265096213702441074752) (lf 5839167571) (lf 5839167571)) (node (lf 62129454063665) (lf 8560145016600784257046) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1261056276323024916) (lf 131950724382772) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 104466155454634) (lf 864785690750533676) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101272279) (lf 8486529212276024311894) (lf 15101272279) (lf 15101272279)) (node (lf 3293453) (lf 7969741127546529169444) (lf 3293453) (lf 3293453))) (node (node (lf 53328528777233) (lf 1080980466318344203) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111747289283) (lf 1080966172666970164) (lf 117111747289283) (lf 117111747289283)) (node (lf 8265145767599913156766) (lf 828753600296828940) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3178821) (lf 909828291610361904) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1269899) (lf 3506545) (lf 1269899) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 7822338307344378200092) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898083468) (lf 117654858416182) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1071983720075411622) (lf 8191327227616722354196) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1812111379) (lf 131950724382760) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672361) (lf 1080969471201902632) (lf 62125695672361) (lf 62125695672361)) (node (lf 1531272257522515988) (lf 8412724209487914467392) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1085498367919390896) (lf 7305631313796454940698) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 6862900449933387776138) (lf 954865384644313146) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356244535) (lf 7822284272944942678060) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610379350219) (lf 1080989262411546724) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162395) (lf 936849888569327652) (lf 3162395) (lf 3162395))) (node (node (lf 1008911880453062800) (lf 1026943867054456843) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1468229559387799623) (lf 112157300195380) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 123710025113761) (lf 5903633724897170210836) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457357) (lf 972891881070067792) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 1138821) (lf 1138821)) (node (lf 55528894308389) (lf 1026906483658653724) (lf 55528894308389) (lf 55528894308389)) (node (lf 127557846040774) (lf 1026943867054456884) (lf 127557846040774) (lf 127557846040774)) (node (lf 15504007363) (lf 8560009907512451268628) (lf 15504007363) (lf 15504007363))) (node (node (lf 7527046286980775231620) (lf 85765531074571) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3020201997) (lf 918828887084204072) (lf 3020201997) (lf 3020201997)) (node (lf 16040714439) (lf 8265060181606887161914) (lf 16040714439) (lf 16040714439)) (node (lf 1630363545428901930) (lf 828752501456273430) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 117108525670547) (lf 102258474123275) (lf 117108525670547) (lf 117108525670547)) (node (lf 1080969475564880016) (lf 117654858416168) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 52232641470535) (lf 8043744303011894837332) (lf 52232641470535) (lf 52232641470535)) (node (lf 1933532) (lf 7231862355198526914592) (lf 1933532) (lf 1933532))) (node (node (lf 720662262378037388) (lf 981890280943468608) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115624272048) (lf 8855419034664868462636) (lf 106115624272048) (lf 106115624272048)) (node (lf 14832804045) (lf 6124994649384040972300) (lf 14832804045) (lf 14832804045)) (node (lf 3260715) (lf 855785095410728998) (lf 3260715) (lf 3260715)))) (node (node (node (lf 172037) (lf 3375461) (lf 172037) (lf 172037)) (node (lf 30239724216359) (lf 837755296490618908) (lf 30239724216359) (lf 30239724216359)) (node (lf 981896882577490058) (lf 1026922976333217846) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1062977070778040516) (lf 6494019607249497178132) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1433739) (lf 9060122664) (lf 1433739) (lf 1433739)) (node (lf 1062946280693858444) (lf 126450682724392) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101206733) (lf 8412724206189379584058) (lf 15101206733) (lf 15101206733)) (node (lf 13503521126143398363182) (lf 8560054944608236683286) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 963857191810515078) (lf 123151745187851) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11437512780695877238806) (lf 837764092583641132) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999917878962176150) (lf 1026937270387376212) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3514795) (lf 999900283084193824) (lf 3514795) (lf 3514795))) (node (node (lf 10805829787) (lf 112157300195339) (lf 10805829787) (lf 10805829787)) (node (lf 15235342531) (lf 126450682740788) (lf 15235342531) (lf 15235342531)) (node (lf 15101321435) (lf 7231844329804901122060) (lf 15101321435) (lf 15101321435)) (node (lf 3424567) (lf 8560226090190170095654) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1368199) (lf 3506539) (lf 1368199) (lf 1368199)) (node (lf 2751782949) (lf 1008892084880850972) (lf 2751782949) (lf 2751782949)) (node (lf 112713566560397) (lf 1080976068271767606) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108608643239) (lf 7305766418486741418004) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 663569) (lf 123154362794024) (lf 663569) (lf 663569)) (node (lf 11745452199) (lf 963872580610506792) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 8855392024062220468288) (lf 14698586323) (lf 14698586323)) (node (lf 1657386792259289136) (lf 8560172038198548529174) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 85231410240267290920763402) (lf 116557292929078) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855786745484361882) (lf 1008900880973873196) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101272277) (lf 8855473100950141190230) (lf 15101272277) (lf 15101272277)) (node (lf 3244303) (lf 7010528450110397169700) (lf 3244303) (lf 3244303))) (node (node (lf 106113677910173) (lf 1008923970718318603) (lf 106113677910173) (lf 106113677910173)) (node (lf 13758931077) (lf 981890277923356724) (lf 13758931077) (lf 13758931077)) (node (lf 53332689952801) (lf 7453250294686092181516) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162439) (lf 8560145030894435418160) (lf 3162439) (lf 3162439)))) (node (node (node (lf 42334217805837) (lf 3473779) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082665643) (lf 7896161312436369653788) (lf 102816082665643) (lf 102816082665643)) (node (lf 6376005711) (lf 1080983764853276726) (lf 6376005711) (lf 6376005711)) (node (lf 62129454243881) (lf 6051252714582900473878) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 12013707411) (lf 837764092583575563) (lf 12013707411) (lf 12013707411)) (node (lf 62125695639569) (lf 1008918473160097832) (lf 62125695639569) (lf 62125695639569)) (node (lf 119311307530437) (lf 7896161338824648720460) (lf 119311307530437) (lf 119311307530437)) (node (lf 811091) (lf 6493992588950267789338) (lf 811091) (lf 811091))) (node (node (lf 8043618172539877081226) (lf 981886979388424203) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405487) (lf 864785693569187884) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610245066955) (lf 6051198665889813790732) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293467) (lf 8560181053094384680996) (lf 3293467) (lf 3293467))) (node (node (lf 2886000675) (lf 1035953267681312868) (lf 2886000675) (lf 2886000675)) (node (lf 15503843527) (lf 1008922871206674484) (lf 15503843527) (lf 15503843527)) (node (lf 1013431976714764496) (lf 828744804740546580) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3244369) (lf 8560289168072744091736) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 1080990361923141643) (lf 15235063971) (lf 15235063971)) (node (lf 15637995717) (lf 981902372551442484) (lf 15637995717) (lf 15637995717)) (node (lf 6913040483) (lf 6051225691885624573972) (lf 6913040483) (lf 6913040483))) (node (node (lf 95118293082253) (lf 3219847) (lf 95118293082253) (lf 95118293082253)) (node (lf 837764100167843978) (lf 954848890023739420) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6375989319) (lf 1035953265466703926) (lf 6375989319) (lf 6375989319)) (node (lf 15638257893) (lf 7010483406417541988374) (lf 15638257893) (lf 15638257893))) (node (node (lf 12013756563) (lf 981879282806915083) (lf 12013756563) (lf 12013756563)) (node (lf 91882494649641645356941328) (lf 963886874261880872) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 121510330671253) (lf 8855392030659290234956) (lf 121510330671253) (lf 121510330671253)) (node (lf 1859763) (lf 7969741122048971030554) (lf 1859763) (lf 1859763))) (node (node (lf 18143888187405) (lf 1026922978950807610) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325103) (lf 8043735273822407524396) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253867162) (lf 7010429357724455305228) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162407) (lf 8560289139485441769508) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335431) (lf 3211615) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 774704901438930972) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829040083011) (lf 125351439925300) (lf 58829040083011) (lf 58829040083011)) (node (lf 57731139264549) (lf 7305649324896429572116) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 385035) (lf 954848891969896476) (lf 385035) (lf 385035)) (node (lf 95119232770189) (lf 1026915279751708712) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192783) (lf 8486457139288823463994) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906676941) (lf 8560027923010472411158) (lf 15906676941) (lf 15906676941))) (node (node (lf 116558232961156) (lf 112159514787892) (lf 116558232961156) (lf 116558232961156)) (node (lf 3959873587) (lf 1080983764853276712) (lf 3959873587) (lf 3959873587)) (node (lf 103367511405016791359471638) (lf 8855401042256591503444) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 15973728446) (lf 6494001599448057430048) (lf 15973728446) (lf 15973728446))) (node (node (lf 1302559) (lf 1026926277217255488) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 8855464070661142249516) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034775) (lf 7674521151578461880332) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211569) (lf 972878685722574886) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630618117) (lf 3539301) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794660253730) (lf 981870486713958428) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 42336231399437) (lf 981890277923356726) (lf 42336231399437) (lf 42336231399437)) (node (lf 1892455) (lf 7305703368091958116372) (lf 1892455) (lf 1892455))) (node (node (lf 1433759) (lf 9328574504) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 112155286749224) (lf 7449485359) (lf 7449485359)) (node (lf 132505178579089) (lf 8855464078357723643962) (lf 132505178579089) (lf 132505178579089)) (node (lf 16040911055) (lf 882806692101259286) (lf 16040911055) (lf 16040911055))) (node (node (lf 5972877333) (lf 126452897726516) (lf 5972877333) (lf 5972877333)) (node (lf 3959775259) (lf 981879282806980652) (lf 3959775259) (lf 3959775259)) (node (lf 53332287348821) (lf 8265123247394833252438) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260681) (lf 8560226086891635212320) (lf 3260681) (lf 3260681))) (node (node (lf 12819095707) (lf 981901273039798283) (lf 12819095707) (lf 12819095707)) (node (lf 55531042021443) (lf 954865381221548084) (lf 55531042021443) (lf 55531042021443)) (node (lf 122610245099727) (lf 6125057699778824273932) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522875) (lf 7674638261661448142890) (lf 3522875) (lf 3522875)))) (node (node (node (lf 145138219352068) (lf 3309935) (lf 145138219352068) (lf 145138219352068)) (node (lf 3288670245) (lf 7896044218846057807900) (lf 3288670245) (lf 3288670245)) (node (lf 130306155323533) (lf 1035944469373550646) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407143526567) (lf 7969885233938512265236) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11879456909) (lf 125353654517800) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 102261695397928) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 963875880487796800) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074417) (lf 7969930271034297679894) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 120407194837147) (lf 123154362794038) (lf 120407194837147) (lf 120407194837147)) (node (lf 532533) (lf 7896044227642150830124) (lf 532533) (lf 532533)) (node (lf 50033349713947) (lf 1080983764853407834) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227927) (lf 7305703376888051138596) (lf 3227927) (lf 3227927))) (node (node (lf 123708011454621) (lf 1080981567373705302) (lf 123708011454621) (lf 123708011454621)) (node (lf 125908377182341) (lf 1080969471201902644) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585320401457250336) (lf 8560081960708442816524) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3342663) (lf 909831590682116158) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286731) (lf 3359063) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 85765531172892) (lf 12013887651) (lf 12013887651)) (node (lf 14564335813) (lf 117654858416180) (lf 14564335813) (lf 14564335813)) (node (lf 6913024067) (lf 6051252713483388846100) (lf 6913024067) (lf 6913024067))) (node (node (lf 112710479093893) (lf 9060139019) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288703019) (lf 8486466129995403804700) (lf 3288703019) (lf 3288703019)) (node (lf 14027448519) (lf 1080990361923141686) (lf 14027448519) (lf 14027448519)) (node (lf 16175145189) (lf 7969714098252183502870) (lf 16175145189) (lf 16175145189))) (node (node (lf 3556941843) (lf 1035922479140667403) (lf 3556941843) (lf 3556941843)) (node (lf 106114751766673) (lf 1035944469373550632) (lf 106114751766673) (lf 106114751766673)) (node (lf 990909030104334484) (lf 8412697194487219961932) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986798647) (lf 7453277323980437848090) (lf 7986798647) (lf 7986798647))) (node (node (lf 86322065875085) (lf 102263910383674) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356162593) (lf 8855392013067104190508) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305051) (lf 7674512144379207122956) (lf 15101305051) (lf 15101305051)) (node (lf 3309863) (lf 8560054953404329705510) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3342687) (lf 1597579) (lf 1597579)) (node (lf 1026915284114751620) (lf 7895981168451274506268) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291179273090748661770) (lf 131948912394292) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1603336999258325028) (lf 6494001592850987663380) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 9961593105864873607178) (lf 981870486713761803) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 130304007577765) (lf 105557411659816) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396716465226540220432) (lf 8265105217603160948794) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1957999) (lf 7231871356900223533078) (lf 1957999) (lf 1957999))) (node (node (lf 3691175955) (lf 117656804573236) (lf 3691175955) (lf 3691175955)) (node (lf 3557072917) (lf 1080987063388209192) (lf 3557072917) (lf 3557072917)) (node (lf 122610110881943) (lf 981901274113589332) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195139) (lf 7969741125347505913888) (lf 3195139) (lf 3195139))) (node (node (lf 6375612447) (lf 105560230330379) (lf 6375612447) (lf 6375612447)) (node (lf 6644392003) (lf 105557411676212) (lf 6644392003) (lf 6644392003)) (node (lf 52232909938767) (lf 7305604284502109274124) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375413) (lf 7969849215037097885734) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074117765) (lf 3457383) (lf 11074117765) (lf 11074117765)) (node (lf 127005338427555) (lf 85769020932124) (lf 127005338427555) (lf 127005338427555)) (node (lf 1495237412451287052) (lf 1080969471201902646) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 56631493189671) (lf 8560081965106489327636) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1187857) (lf 112155286634507) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 123151745204264) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353681) (lf 8043699256020504772672) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856913489) (lf 999900282413105174) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5972959253) (lf 7113965579) (lf 5972959253) (lf 5972959253)) (node (lf 105015911276699) (lf 94565113954348) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622509781) (lf 8412724221582542372950) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195149) (lf 7010510435711887654948) (lf 3195149) (lf 3195149))) (node (node (lf 14966841503) (lf 1035944471588290644) (lf 14966841503) (lf 14966841503)) (node (lf 13758931139) (lf 1026922976333217844) (lf 13758931139) (lf 13758931139)) (node (lf 14967070879) (lf 7969732107153134878732) (lf 14967070879) (lf 14967070879)) (node (lf 3350935) (lf 7674755355251759988778) (lf 3350935) (lf 3350935)))) (node (node (node (lf 352267) (lf 3441009) (lf 352267) (lf 352267)) (node (lf 10920940892388331929636) (lf 7896071240443822080028) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8117504253868195217548) (lf 1008923970718318646) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1071984270166999206) (lf 8560199058696801173524) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 14027202705) (lf 9329000488) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446959) (lf 963875879145439272) (lf 62126769446959) (lf 62126769446959)) (node (lf 1744981) (lf 8486484164185122619456) (lf 1744981) (lf 1744981)) (node (lf 132506789224625) (lf 6051252716781923729434) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 102815008776339) (lf 131950455947318) (lf 102815008776339) (lf 102815008776339)) (node (lf 434205) (lf 8486340038001930223660) (lf 434205) (lf 434205)) (node (lf 1558295504352788506) (lf 1035951066711900256) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3424537) (lf 8560081973902582349860) (lf 3424537) (lf 3424537))) (node (node (lf 1008911880453079196) (lf 119853881704459) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1468220762757849154) (lf 1008918473160097844) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 123710025212065) (lf 7969849200743446724620) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260747) (lf 936857586492899398) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 548899) (lf 3539287) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 963856087935942684) (lf 55528894275619) (lf 55528894275619)) (node (lf 118761216065732) (lf 1035947767908483124) (lf 118761216065732) (lf 118761216065732)) (node (lf 15504023779) (lf 7305631310497920057364) (lf 15504023779) (lf 15504023779))) (node (node (lf 7526974222789667537028) (lf 85770967089180) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3020251149) (lf 94561624227880) (lf 3020251149) (lf 3020251149)) (node (lf 14966972619) (lf 8265006138411358617658) (lf 14966972619) (lf 14966972619)) (node (lf 61030076604459) (lf 6125057705276382412822) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3556941829) (lf 3624304651) (lf 3556941829) (lf 3556941829)) (node (lf 864788446912544912) (lf 1008923970718318632) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232775721031) (lf 8855464088253328293964) (lf 52232775721031) (lf 52232775721031)) (node (lf 1900728) (lf 6493992592248802672672) (lf 1900728) (lf 1900728))) (node (node (lf 121506840682645) (lf 954868679756480523) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691389089) (lf 8855401020266358947884) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101305045) (lf 8781316788803793485836) (lf 15101305045) (lf 15101305045)) (node (lf 3162411) (lf 7674638259462424887334) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 8486276978811053899804) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 963872580610506806) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130307766132901) (lf 7969741118750436147220) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1433745) (lf 1080949679992307723) (lf 1433745) (lf 1433745)) (node (lf 1062946280693907620) (lf 119852807651368) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101206735) (lf 8486484160886587736122) (lf 15101206735) (lf 15101206735)) (node (lf 13503521126143666995246) (lf 6494019608349008805910) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5838921751) (lf 119852807651339) (lf 5838921751) (lf 5838921751)) (node (lf 11437260579116744491030) (lf 1080990361923141672) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 118211661586583) (lf 1008922871877861460) (lf 118211661586583) (lf 118211661586583)) (node (lf 3318163) (lf 8560081971703559094304) (lf 3318163) (lf 3318163))) (node (node (lf 4228112407) (lf 981896874993221643) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 119852807667764) (lf 15235326147) (lf 15235326147)) (node (lf 12913148743045081579550) (lf 8781343810401557757964) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522869) (lf 7969885243834116915238) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221798021) (lf 3391851) (lf 13221798021) (lf 13221798021)) (node (lf 126455515504774) (lf 954848888547098652) (lf 126455515504774) (lf 126455515504774)) (node (lf 114912724082829) (lf 1008918473160097846) (lf 114912724082829) (lf 114912724082829)) (node (lf 108203214755541699262988326) (lf 972878684514615316) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 5435957261) (lf 117656804573224) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 131948911968296) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 8412670166292385923136) (lf 6107603027) (lf 6107603027)) (node (lf 1657386792662138960) (lf 7453367393773962166294) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1269787) (lf 102263641554998) (lf 1269787) (lf 1269787)) (node (lf 104466155454618) (lf 918828887084285996) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101272279) (lf 1026938369899003990) (lf 15101272279) (lf 15101272279)) (node (lf 3326221) (lf 8191102056431446442020) (lf 3326221) (lf 3326221))) (node (node (lf 6509830161) (lf 1080980468130512980) (lf 6509830161) (lf 6509830161)) (node (lf 125908377182403) (lf 918839882200645684) (lf 125908377182403) (lf 125908377182403)) (node (lf 1843297) (lf 7969741114352389636108) (lf 1843297) (lf 1843297)) (node (lf 3195205) (lf 936849889374634032) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1400971) (lf 3359091) (lf 1400971) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 8412634117704157593628) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 1080981565829988406) (lf 1695823) (lf 1695823)) (node (lf 1908841) (lf 8560262109091584475156) (lf 1908841) (lf 1908841))) (node (node (lf 1812127763) (lf 94567060111404) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446957) (lf 954875276826345512) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544182333624451366932) (lf 8486511185782886891584) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1085498367650955440) (lf 7453205266386399789082) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 8043492070650799079562) (lf 954865384912748602) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 96111964126363120197550110) (lf 7896071249239915102252) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610379350171) (lf 5534689831825006821388) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195163) (lf 7969849213937586257956) (lf 3195163) (lf 3195163))) (node (node (lf 1335331) (lf 1035951068658057312) (lf 1335331) (lf 1335331)) (node (lf 12027736550504854511682) (lf 1080976068271767604) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 123709890961569) (lf 6051207677487115059220) (lf 123709890961569) (lf 123709890961569)) (node (lf 3490125) (lf 999913478834339920) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 1035913683047612444) (lf 55528894341157) (lf 55528894341157)) (node (lf 127557846040772) (lf 1035951066443415604) (lf 127557846040772) (lf 127557846040772)) (node (lf 15504007331) (lf 6125057704176870785044) (lf 15504007331) (lf 15504007331))) (node (node (lf 139275) (lf 837755296490422283) (lf 139275) (lf 139275)) (node (lf 11068262641749675245580) (lf 954857684640038952) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040845519) (lf 8412634134196832010298) (lf 16040845519) (lf 16040845519)) (node (lf 1630361895557480490) (lf 7231862349700968775702) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 117108525670533) (lf 102263909990452) (lf 117108525670533) (lf 117108525670533)) (node (lf 1080969475564863632) (lf 1080981565829988392) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 47834326425623) (lf 8265105231896812109908) (lf 47834326425623) (lf 47834326425623)) (node (lf 16040845503) (lf 7453223284083444187168) (lf 16040845503) (lf 16040845503))) (node (node (lf 990879889489084564) (lf 981890277923356683) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115624272032) (lf 8412724198492798189612) (lf 106115624272032) (lf 106115624272032)) (node (lf 14832803997) (lf 6272568601973985820684) (lf 14832803997) (lf 14832803997)) (node (lf 3309867) (lf 882806693175001126) (lf 3309867) (lf 3309867)))) (node (node (node (lf 303109) (lf 3391845) (lf 303109) (lf 303109)) (node (lf 56628003282983) (lf 864776894657495068) (lf 56628003282983) (lf 56628003282983)) (node (lf 981897982089117834) (lf 1080966172666970166) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1062977070778040484) (lf 7969759133148945661972) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1695883) (lf 3489988619) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 7113965608) (lf 1433647) (lf 1433647)) (node (lf 16174948557) (lf 8486511182484352008250) (lf 16174948557) (lf 16174948557)) (node (lf 13503516619794991923246) (lf 828759098526138390) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117657878806662) (lf 123154631229492) (lf 117657878806662) (lf 117657878806662)) (node (lf 11437512784544503480342) (lf 864785690750517292) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 972895731106496662) (lf 8855464092651374805076) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3547567) (lf 8560145022098342395936) (lf 3547567) (lf 3547567))) (node (node (lf 10805829783) (lf 1080976068271767563) (lf 10805829783) (lf 10805829783)) (node (lf 14161633475) (lf 7113982004) (lf 14161633475) (lf 14161633475)) (node (lf 15101321431) (lf 7305631306099873546252) (lf 15101321431) (lf 15101321431)) (node (lf 3473719) (lf 8191327237512327004198) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1630343) (lf 3539307) (lf 1630343) (lf 1630343)) (node (lf 57727112241189) (lf 1026906483658768412) (lf 57727112241189) (lf 57727112241189)) (node (lf 121509793849485) (lf 963886874261880886) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407277777095) (lf 7453340371076686266388) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 3288604689) (lf 123151745089547) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 981886979388424232) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 8043744292016778559552) (lf 14295916739) (lf 14295916739)) (node (lf 132507192107241) (lf 7969885235038023893014) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 85232590831888008332066826) (lf 116553870131211) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 532539) (lf 1026915279751790636) (lf 532539) (lf 532539)) (node (lf 1777877) (lf 1080981565830152278) (lf 1777877) (lf 1777877)) (node (lf 3260687) (lf 7453250307880231714852) (lf 3260687) (lf 3260687))) (node (node (lf 123705863954589) (lf 1026938371845161046) (lf 123705863954589) (lf 123705863954589)) (node (lf 14295801989) (lf 1008911876090232884) (lf 14295801989) (lf 14295801989)) (node (lf 53332287299617) (lf 7969759128750899150860) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211591) (lf 7969930285327948841008) (lf 3211591) (lf 3211591)))) (node (node (node (lf 80999653353768227677749252) (lf 3506547) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102815948431523) (lf 8043735265026314502172) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449747535) (lf 1026943867054456886) (lf 7449747535) (lf 7449747535)) (node (lf 62129454227497) (lf 6125039690877872898070) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14161191059) (lf 837764098019508268) (lf 14161191059) (lf 14161191059)) (node (lf 91880723694654925561987088) (lf 1026932871938015272) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510330785989) (lf 8043735291414593568844) (lf 121510330785989) (lf 121510330785989)) (node (lf 811059) (lf 7453223280784909303834) (lf 811059) (lf 811059))) (node (node (lf 1286173) (lf 981886982677020730) (lf 1286173) (lf 1286173)) (node (lf 106115691405471) (lf 7822338316140471222316) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610245066907) (lf 6124985642184786214924) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326235) (lf 7969930278730879074340) (lf 3326235) (lf 3326235))) (node (node (lf 6644097059) (lf 1035953265466703883) (lf 6644097059) (lf 6644097059)) (node (lf 15503909063) (lf 1026937269984591924) (lf 15503909063) (lf 15503909063)) (node (lf 1013431976714764448) (lf 7453160227091591118868) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3260753))))) (node (node (node (node (node (lf 286725) (lf 3473749) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 131948912394251) (lf 11476983971) (lf 11476983971)) (node (lf 14564335815) (lf 1008923970718318644) (lf 14564335815) (lf 14564335815)) (node (lf 7181475939) (lf 6125012668180596998164) (lf 7181475939) (lf 7181475939))) (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (node (lf 837765199679471754) (lf 8855392004271011168284) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449731143) (lf 125351439925302) (lf 7449731143) (lf 7449731143)) (node (lf 16175145191) (lf 7231844335302459260950) (lf 16175145191) (lf 16175145191))) (node (node (lf 14161240211) (lf 1008900880973791243) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783085) (lf 981901273039798312) (lf 106114751783085) (lf 106114751783085)) (node (lf 990910679573217476) (lf 8412679180088710447180) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1728691) (lf 6494019610548032061466) (lf 1728691) (lf 1728691))) (node (node (lf 88521223397525) (lf 1035930175722176523) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325087) (lf 8265096202707324796972) (lf 12819325087) (lf 12819325087)) (node (lf 999920078253801626) (lf 7231790286609372577804) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211559) (lf 8781695104366632828964) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597575) (lf 3244383) (lf 1597575) (lf 1597575)) (node (lf 125905692565637) (lf 6862963500321660567580) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 1080989262411497524) (lf 58829979623499) (lf 58829979623499)) (node (lf 57731139018789) (lf 7969732111551181389844) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 385055) (lf 954848888546885643) (lf 385055) (lf 385055)) (node (lf 130303739125925) (lf 1080958476085461032) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192781) (lf 954865382698156090) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906676909) (lf 6272640665065582018582) (lf 15906676909) (lf 15906676909))) (node (node (lf 954848892909928580) (lf 116557292929076) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824099) (lf 1026943867054456872) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748167) (lf 8265123246295321624660) (lf 119311441748167) (lf 119311441748167)) (node (lf 15973728446) (lf 828753601639006240) (lf 15973728446) (lf 15973728446))) (node (node (lf 2214846491) (lf 1026926274868150283) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 8855473077860397006892) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034767) (lf 7969669056758351577100) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244337) (lf 999900283486847014) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483200005) (lf 3359079) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912192706764834) (lf 1008892084880834588) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 44535388872717) (lf 1008911876090232886) (lf 44535388872717) (lf 44535388872717)) (node (lf 61029942616135) (lf 7453277320681902964756) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695903) (lf 102263909990440) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 116553870131240) (lf 3154468903) (lf 3154468903)) (node (lf 16175079633) (lf 8855473085556978401338) (lf 16175079633) (lf 16175079633)) (node (lf 16040911023) (lf 909828289865531414) (lf 16040911023) (lf 16040911023))) (node (node (lf 270359) (lf 126450682724363) (lf 270359) (lf 270359)) (node (lf 34638576050203) (lf 1008900880973856812) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973401685) (lf 8412697199984778100822) (lf 5973401685) (lf 5973401685)) (node (lf 3293449) (lf 6272640672762163413028) (lf 3293449) (lf 3293449))) (node (node (lf 14966579355) (lf 1008922873824018516) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 963872580610506804) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967070935) (lf 6272631652368769122316) (lf 14967070935) (lf 14967070935)) (node (lf 3244351) (lf 7969786166841337839658) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1138699) (lf 3342703) (lf 1138699) (lf 1138699)) (node (lf 57727649128485) (lf 8264979100320919928860) (lf 57727649128485) (lf 57727649128485)) (node (lf 121509793800333) (lf 116555346772022) (lf 121509793800333) (lf 121509793800333)) (node (lf 127008828350631) (lf 8560181044298291658772) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14026940557) (lf 126452897726504) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 1080966172666970152) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 8855401031261475225664) (lf 14698569923) (lf 14698569923)) (node (lf 132507191877809) (lf 8560226081394077073430) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 102814874558611) (lf 123151745204235) (lf 102814874558611) (lf 102814874558611)) (node (lf 532525) (lf 8043618180232095678508) (lf 532525) (lf 532525)) (node (lf 1558297154224275530) (lf 8486529217773582450784) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277079) (lf 7674638258362913259556) (lf 3277079) (lf 3277079))) (node (node (lf 123708011454609) (lf 1008926169741606923) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670172895966150788) (lf 954875276826345524) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1585320401054597152) (lf 882806691430170636) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162443) (lf 909834889216999492) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548875) (lf 3408215) (lf 548875) (lf 548875)) (node (lf 15235113123) (lf 837755296490520604) (lf 15235113123) (lf 15235113123)) (node (lf 15638077637) (lf 1080981565829988404) (lf 15638077637) (lf 15638077637)) (node (lf 6913024035) (lf 6125039689778361270292) (lf 6913024035) (lf 6913024035))) (node (node (lf 112711552835717) (lf 126452897726475) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131661) (lf 8855401011470265925660) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 131948912394294) (lf 14966989007) (lf 14966989007)) (node (lf 16175145189) (lf 8191075027137100775446) (lf 16175145189) (lf 16175145189))) (node (node (lf 5704425491) (lf 94565113888779) (lf 5704425491) (lf 5704425491)) (node (lf 132504104607917) (lf 116555346772008) (lf 132504104607917) (lf 132504104607917)) (node (lf 990910679573102740) (lf 8486511192379956658252) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 7986667575) (lf 7969786158045244817434) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506572230805) (lf 1080966172666970123) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362477601) (lf 8043744281021662281772) (lf 4362477601) (lf 4362477601)) (node (lf 14832853205) (lf 7969660049559096819724) (lf 14832853205) (lf 14832853205)) (node (lf 3326247) (lf 828759099599880230) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (node (lf 125355399856260) (lf 8043555121041219354652) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233317385788735498) (lf 864793387331960886) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1603338648727093284) (lf 828753600833699860) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1187979) (lf 1008892084880637963) (lf 1187979) (lf 1187979)) (node (lf 130304007577741) (lf 112155286732840) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396716473473078771728) (lf 8412679170193105797178) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129856929895) (lf 7969741119849947774998) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5838659603) (lf 117653515960331) (lf 5838659603) (lf 5838659603)) (node (lf 1387137825643986964) (lf 1035953265466703912) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311441649815) (lf 8855419056655101018196) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227907) (lf 8191102054232423186464) (lf 3227907) (lf 3227907))) (node (node (lf 2080595991) (lf 1080969472745799744) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 112155286749236) (lf 13356277955) (lf 13356277955)) (node (lf 105784551419033653416149022) (lf 7453178237092054122508) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391797) (lf 8560145025396877279270) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221601413) (lf 3309929) (lf 13221601413) (lf 13221601413)) (node (lf 95668720124038) (lf 1080949679992504348) (lf 95668720124038) (lf 95668720124038)) (node (lf 1495239061920055308) (lf 954875276826345526) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 61029808136231) (lf 882806691967041556) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 139277) (lf 112159514787880) (lf 139277) (lf 139277)) (node (lf 7449468967) (lf 125351036895272) (lf 7449468967) (lf 7449468967)) (node (lf 8855446076609906966672) (lf 7896161332227578953792) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856913457) (lf 1044936278686892054) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 729109) (lf 9329000500) (lf 729109) (lf 729109)) (node (lf 105015911211163) (lf 1080958476085526572) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564384981) (lf 8486511197877514797142) (lf 14564384981) (lf 14564384981)) (node (lf 3244301) (lf 7305658340891777351716) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 1035944469373550603) (lf 1318945) (lf 1318945)) (node (lf 14295802051) (lf 1035930175722176564) (lf 14295802051) (lf 14295802051)) (node (lf 14967038159) (lf 8560027917512914272268) (lf 14967038159) (lf 14967038159)) (node (lf 3473729) (lf 7969903260431649685546) (lf 3473729) (lf 3473729)))) (node (node (node (lf 614411) (lf 3457393) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 8043645193033766928412) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 1026938369496236086) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1044962122311188646) (lf 7969930269934786052116) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 936845490254913676) (lf 131950455947304) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 35737416605737) (lf 981890277923356712) (lf 35737416605737) (lf 35737416605737)) (node (lf 46734814781461) (lf 981890278997311552) (lf 46734814781461) (lf 46734814781461)) (node (lf 1085498367919587536) (lf 6125039693076896153626) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 120409073901723) (lf 864793387331960843) (lf 120409073901723) (lf 120409073901723)) (node (lf 368669) (lf 8855274919476792344620) (lf 368669) (lf 368669)) (node (lf 12765570287405265141786) (lf 1080987063388291168) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3490073) (lf 8781442902787499622436) (lf 3490073) (lf 3490073))) (node (node (lf 8265006124671624773776) (lf 1080983764853276683) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1468229558850871362) (lf 1026932871938015284) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 123710025179345) (lf 7969903243938975268876) (lf 123710025179345) (lf 123710025179345)) (node (lf 3342667) (lf 1071965575314260038) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 9518817198302440800260) (lf 3359067) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 29140078370853) (lf 981870486713860124) (lf 29140078370853) (lf 29140078370853)) (node (lf 127557309087940) (lf 119853881704500) (lf 127557309087940) (lf 127557309087940)) (node (lf 15369789635) (lf 7674566191972782178324) (lf 15369789635) (lf 15369789635))) (node (node (lf 7527046280383705464964) (lf 85765396856843) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288703013) (lf 837764092583575592) (lf 3288703013) (lf 3288703013)) (node (lf 16040714443) (lf 7822338323837052616762) (lf 16040714443) (lf 16040714443)) (node (lf 1630363545429098570) (lf 6272631657866327261206) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5704425477) (lf 9328574516) (lf 5704425477) (lf 5704425477)) (node (lf 1080969475564880044) (lf 1026938369496236072) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 52232775720983) (lf 1035940071595622476) (lf 52232775720983) (lf 52232775720983)) (node (lf 1769656) (lf 828752502127362080) (lf 1769656) (lf 1769656))) (node (node (lf 121506840682637) (lf 954868683447631936) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691323553) (lf 8265123224305089069100) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101305037) (lf 5682272791614206427148) (lf 15101305037) (lf 15101305037)) (node (lf 3195179) (lf 7969786164642314584102) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1089541) (lf 3490145) (lf 1089541) (lf 1089541)) (node (lf 30239321546787) (lf 8855211860285916020764) (lf 30239321546787) (lf 30239321546787)) (node (lf 927853687049044106) (lf 981886979388424246) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 128108474179749) (lf 8560036929110215540756) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1695889) (lf 94567060045864) (lf 1695889) (lf 1695889)) (node (lf 1062946280693907596) (lf 123151745187880) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16174948559) (lf 981886980462428218) (lf 16174948559) (lf 16174948559)) (node (lf 110620845065368920025317422) (lf 7674611229068567592982) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10256777044239291965458) (lf 119856096297012) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 11437512784544503578662) (lf 131948912394280) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122609976533143) (lf 8855446078252865290324) (lf 122609976533143) (lf 122609976533143)) (node (lf 3350935) (lf 909828290536620064) (lf 3350935) (lf 3350935))) (node (node (lf 6375596055) (lf 1026932871938015243) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 123151745204276) (lf 13624729795) (lf 13624729795)) (node (lf 123710025195735) (lf 6051252709085342334988) (lf 123710025195735) (lf 123710025195735)) (node (lf 3359031) (lf 7969903258232626429990) (lf 3359031) (lf 3359031)))) (node (node (node (lf 882795696851353733) (lf 3441003) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1035923583015338118) (lf 963856087936057372) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793849541) (lf 1026932871938015286) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407277777123) (lf 999900282278887444) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 270353) (lf 119855827861544) (lf 270353) (lf 270353)) (node (lf 12819243183) (lf 918836583665713192) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 8486457142587358347328) (lf 6107619411) (lf 6107619411)) (node (lf 1657386792662138928) (lf 7674728322658879438870) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 50029859676187) (lf 102263909990454) (lf 50029859676187) (lf 50029859676187)) (node (lf 104466155389082) (lf 954857684640120876) (lf 104466155389082) (lf 104466155389082)) (node (lf 1777879) (lf 8855464093750886432854) (lf 1777879) (lf 1777879)) (node (lf 3162383) (lf 8560036937906308562980) (lf 3162383) (lf 3162383))) (node (node (lf 6510092321) (lf 981902372551442443) (lf 6510092321) (lf 6510092321)) (node (lf 14295867589) (lf 954868679756480564) (lf 14295867589) (lf 14295867589)) (node (lf 53332690018385) (lf 8560036924712169029644) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227973) (lf 1044936280431722544) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1663115) (lf 3391859) (lf 1663115) (lf 1663115)) (node (lf 90068884532267569981440010) (lf 8486421093999130017820) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 1008926169741606966) (lf 5436465227) (lf 5436465227)) (node (lf 62129454243941) (lf 8781695095570539806740) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10134659219) (lf 94561490010123) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672337) (lf 963882476215304232) (lf 62125695672337) (lf 62125695672337)) (node (lf 1531270608053633044) (lf 1026926275271098432) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1085497268139327664) (lf 7969714100451206758426) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 8043618172539944263818) (lf 963872583899070522) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11732417495893667069982) (lf 8043645201829859950636) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 121510733439179) (lf 5682263784414951669772) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244315) (lf 7674728330355460833316) (lf 3244315) (lf 3244315))) (node (node (lf 2617548835) (lf 1035951066443415563) (lf 2617548835) (lf 2617548835)) (node (lf 13893165251) (lf 963886874261880884) (lf 13893165251) (lf 13893165251)) (node (lf 123709890896033) (lf 6124994653782087483412) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178833) (lf 7969930296323065118788) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 55528894275589) (lf 85769020833820) (lf 55528894275589) (lf 55528894275589)) (node (lf 1663051) (lf 123152416636980) (lf 1663051) (lf 1663051)) (node (lf 1035953273856082082) (lf 6272631656766815633428) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 253969) (lf 837755301926486044) (lf 253969) (lf 253969)) (node (lf 97318390292645) (lf 963864884028997672) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125297862) (lf 8043735281518988918842) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177957) (lf 7453223278585886048278) (lf 16175177957) (lf 16175177957))) (node (node (lf 85771907383428) (lf 105562176487476) (lf 85771907383428) (lf 85771907383428)) (node (lf 1466419) (lf 1008926169741606952) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 8412679184486756958292) (lf 52232641372183) (lf 52232641372183)) (node (lf 1949918) (lf 7674584212968361459744) (lf 1949918) (lf 1949918))) (node (node (lf 990879889489084556) (lf 981890281211904064) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115624206496) (lf 8486511174787770613804) (lf 106115624206496) (lf 106115624206496)) (node (lf 14832738461) (lf 6493929530858903093260) (lf 14832738461) (lf 14832738461)) (node (lf 3326251) (lf 891813892429758502) (lf 3326251) (lf 3326251)))) (node (node (node (lf 565253) (lf 3424613) (lf 565253) (lf 565253)) (node (lf 56628540153895) (lf 918820090991247388) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679437) (lf 918839882200645686) (lf 1679437) (lf 1679437)) (node (lf 1044961022799544484) (lf 8560054943508725055508) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1302663) (lf 9328558120) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 131948911951912) (lf 3288719403) (lf 3288719403)) (node (lf 14027432081) (lf 1008908578226700346) (lf 14027432081) (lf 14027432081)) (node (lf 16175194343) (lf 7969786155846221561878) (lf 16175194343) (lf 16175194343))) (node (node (lf 117658348609670) (lf 125353386082356) (lf 117658348609670) (lf 117658348609670)) (node (lf 1573049) (lf 918828887084269612) (lf 1573049) (lf 1573049)) (node (lf 999917878962077846) (lf 1035944469642133588) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3178761) (lf 7969876233336327274528) (lf 3178761) (lf 3178761))) (node (node (lf 12819112095) (lf 963886877550231636) (lf 12819112095) (lf 12819112095)) (node (lf 15235375299) (lf 131948911968308) (lf 15235375299) (lf 15235375299)) (node (lf 123710025162911) (lf 7453205258689818394636) (lf 123710025162911) (lf 123710025162911)) (node (lf 3506487) (lf 8560289140584953397286) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2751602693) (lf 3162479) (lf 2751602693) (lf 2751602693)) (node (lf 3288670247) (lf 1035913683047727132) (lf 3288670247) (lf 3288670247)) (node (lf 130305886871693) (lf 981901273039798326) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407277777063) (lf 8560145015501272629268) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5436088337) (lf 123154631229480) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 1008908577555300392) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 8265105220901695832128) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107217) (lf 7674755344256643710998) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 85232590957988797898440714) (lf 116557561364534) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 483381) (lf 1080958476085542956) (lf 483381) (lf 483381)) (node (lf 1843417) (lf 8412724223781565628506) (lf 1843417) (lf 1843417)) (node (lf 3293455) (lf 7969759141945038684196) (lf 3293455) (lf 3293455))) (node (node (lf 123708011454623) (lf 1035945571099918422) (lf 123708011454623) (lf 123708011454623)) (node (lf 15369543813) (lf 1026926274868150324) (lf 15369543813) (lf 15369543813)) (node (lf 1585320401457315920) (lf 828759097855049740) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227975) (lf 8560226095687728234544) (lf 3227975) (lf 3227975)))) (node (node (node (lf 81000833945388945089052676) (lf 3252619) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6862972516324592599178) (lf 8265096193911231774748) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302214727) (lf 1035951066443415606) (lf 5302214727) (lf 5302214727)) (node (lf 13282160193960349040680) (lf 6272613643467817746454) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10403111059) (lf 864785690750451723) (lf 10403111059) (lf 10403111059)) (node (lf 91882494582086001678942224) (lf 1035940071326973992) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 117112149942421) (lf 8265096220299510841420) (lf 117112149942421) (lf 117112149942421)) (node (lf 679987) (lf 7969732114849716273178) (lf 679987) (lf 679987))) (node (node (lf 18143888236565) (lf 1008908580172857402) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575611) (lf 8043699245025388494892) (lf 12953575611) (lf 12953575611)) (node (lf 122610245001371) (lf 6272559594774731063308) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277089) (lf 8560226089090658467876) (lf 3277089) (lf 3277089))) (node (node (lf 11208532131) (lf 1080989262411497483) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 1035944469373550644) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1013431976714698912) (lf 7674521155976508391444) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3342673))))) (node (node (node (node (node (lf 548869) (lf 3490133) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 774704900767809564) (lf 12013854883) (lf 12013854883)) (node (lf 15638077639) (lf 1026938369496236084) (lf 15638077639) (lf 15638077639)) (node (lf 6778806307) (lf 7305604288900155785236) (lf 6778806307) (lf 6778806307))) (node (node (lf 112711552868493) (lf 3383707) (lf 112711552868493) (lf 112711552868493)) (node (lf 1417261) (lf 8043744272225569259548) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 1080989262411497526) (lf 7449862223) (lf 7449862223)) (node (lf 16175145191) (lf 7305631311597431685142) (lf 16175145191) (lf 16175145191))) (node (node (lf 7748434236364146507923) (lf 1026915282100977708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 1008922871206674472) (lf 132503030849709) (lf 132503030849709)) (node (lf 990910679573217428) (lf 8486466156383682871372) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 15168323762) (lf 7453250302382673575962) (lf 15168323762) (lf 15168323762))) (node (node (lf 88521223397517) (lf 1035930178205564986) (lf 88521223397517) (lf 88521223397517)) (node (lf 864796144299262110) (lf 8412670155297269645356) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 990912328639266970) (lf 7305577262904345001996) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227943) (lf 6494019617145101828134) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204363) (lf 3277151) (lf 1204363) (lf 1204363)) (node (lf 94569074278532) (lf 7084324429206577840156) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979639883) (lf 126450951569460) (lf 58829979639883) (lf 58829979639883)) (node (lf 1603338648727339076) (lf 8191093040436098662420) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 647199) (lf 954848892238331932) (lf 647199) (lf 647199)) (node (lf 130303739125901) (lf 3624304680) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750395921) (lf 8855392020763685584954) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906480301) (lf 6494001593950499291158) (lf 15906480301) (lf 15906480301))) (node (node (lf 116558702747780) (lf 116553870114827) (lf 116558702747780) (lf 116558702747780)) (node (lf 12550824083) (lf 1035951066443415592) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748119) (lf 8412697198885266473044) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162371) (lf 7231871362397781671968) (lf 3162371) (lf 3162371))) (node (node (lf 2214846487) (lf 1035933476472012864) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 1080958476085968940) (lf 5033746499) (lf 5033746499)) (node (lf 53332690001999) (lf 6051225687487578062860) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260721) (lf 1044936279760633894) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630683653) (lf 3408231) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912193109426215) (lf 1026906483658752028) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1495239061920104516) (lf 1026926274868150326) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 61029942616103) (lf 7674638249566820237332) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695919) (lf 105562176487464) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 117653515976744) (lf 4228243499) (lf 4228243499)) (node (lf 15101206673) (lf 7822338327135587500096) (lf 15101206673) (lf 15101206673)) (node (lf 1080995317645164718) (lf 936849887629803542) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 729111) (lf 126453166161972) (lf 729111) (lf 729111)) (node (lf 11584834533905444192282) (lf 1026915279751774252) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6510288983) (lf 8486484176279750525014) (lf 6510288983) (lf 6510288983)) (node (lf 3326217) (lf 6494001601647080685604) (lf 3326217) (lf 3326217))) (node (node (lf 12819095703) (lf 1008922874092453972) (lf 12819095703) (lf 12819095703)) (node (lf 11953868503918561476612) (lf 981886979388424244) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 122610245099679) (lf 828752500785184780) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277119) (lf 936849888971980842) (lf 3277119) (lf 3277119)))) (node (node (node (lf 106507) (lf 3375473) (lf 106507) (lf 106507)) (node (lf 7046766629) (lf 837755299711893532) (lf 7046766629) (lf 7046766629)) (node (lf 130305886822541) (lf 1080980466318344246) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407143297191) (lf 7674755343157132083220) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879587985) (lf 126453166161960) (lf 11879587985) (lf 11879587985)) (node (lf 26941189365801) (lf 918839882200645672) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569875) (lf 8265123235300205346880) (lf 14698569875) (lf 14698569875)) (node (lf 132507057856721) (lf 8191327228716233981974) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 120407060603027) (lf 125353386082358) (lf 120407060603027) (lf 120407060603027)) (node (lf 532509) (lf 8264979109117012951084) (lf 532509) (lf 532509)) (node (lf 1558297154224275482) (lf 1026943867457142880) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293463) (lf 7969786163542802956324) (lf 3293463) (lf 3293463))) (node (node (lf 864779649745649808) (lf 1026940568519524363) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1630279) (lf 963882476215304244) (lf 1630279) (lf 1630279)) (node (lf 123710025212121) (lf 909828289194442764) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195211) (lf 936856486981271620) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286739) (lf 3424599) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 918820090991149084) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638143173) (lf 1008926169741606964) (lf 15638143173) (lf 15638143173)) (node (lf 7181459523) (lf 6493974571253223391252) (lf 7181459523) (lf 7181459523))) (node (node (lf 112711552966797) (lf 85764591550475) (lf 112711552966797) (lf 112711552966797)) (node (lf 3020251173) (lf 8855446047466539712540) (lf 3020251173) (lf 3020251173)) (node (lf 16040730831) (lf 7822284280641524072506) (lf 16040730831) (lf 16040730831)) (node (lf 1908965) (lf 8560009908611962896406) (lf 1908965) (lf 1908965))) (node (node (lf 3557007381) (lf 1080958476085461003) (lf 3557007381) (lf 3557007381)) (node (lf 132503030833297) (lf 1080980466318344232) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 8486529206778466173004) (lf 1761367) (lf 1761367)) (node (lf 15638143161) (lf 936849887898239002) (lf 15638143161) (lf 15638143161))) (node (node (lf 121506572230797) (lf 918839882200645643) (lf 121506572230797) (lf 121506572230797)) (node (lf 1441187619047604256) (lf 8412679162496524402732) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832853197) (lf 8191020978444014092300) (lf 14832853197) (lf 14832853197)) (node (lf 3408169) (lf 7010555472807673069606) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 8264916049926136627228) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416455883) (lf 918836583665713206) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108474425509) (lf 7010510426915794632724) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1187975) (lf 1035913683047514123) (lf 1187975) (lf 1187975)) (node (lf 130303739076749) (lf 116553870114856) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448525) (lf 8486466146488078221370) (lf 14027448525) (lf 14027448525)) (node (lf 62129856897071) (lf 8191102048734865047574) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3691241495) (lf 117657073008692) (lf 3691241495) (lf 3691241495)) (node (lf 34638307680295) (lf 1080989262411497512) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609976631495) (lf 8412724220483030745172) (lf 122609976631495) (lf 122609976631495)) (node (lf 3252619) (lf 8560036935707285307424) (lf 3252619) (lf 3252619))) (node (node (lf 4228112411) (lf 1080969471201902603) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 116553870131252) (lf 13624713411) (lf 13624713411)) (node (lf 12913153249393756454942) (lf 7969687071156861091852) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3473717) (lf 7969876236634862157862) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074183301) (lf 3342697) (lf 11074183301) (lf 11074183301)) (node (lf 1035923583015338118) (lf 837755296490635292) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082885) (lf 963882476215304246) (lf 114912724082885) (lf 114912724082885)) (node (lf 108203214782563847118798918) (lf 891813891221798932) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2214731789) (lf 116557292929064) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 126450682740776) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 8043735284817523802176) (lf 1728595) (lf 1728595)) (node (lf 62129856716849) (lf 7969849206241004863510) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 729121) (lf 131948911951883) (lf 729121) (lf 729121)) (node (lf 102816351084699) (lf 837764092583657516) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564384981) (lf 8855446079352376918102) (lf 14564384981) (lf 14564384981)) (node (lf 3260685) (lf 7674593222366639472676) (lf 3260685) (lf 3260685))) (node (node (lf 6509830173) (lf 116557561544788) (lf 6509830173) (lf 6509830173)) (node (lf 15369543875) (lf 102261695397940) (lf 15369543875) (lf 15369543875)) (node (lf 14967038111) (lf 6494001588452941152268) (lf 14967038111) (lf 14967038111)) (node (lf 3547567) (lf 8191264189316566958122) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155211) (lf 3482023) (lf 1155211) (lf 1155211)) (node (lf 58827831877675) (lf 864776897476165660) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854107422429315212) (lf 1035945568885194806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1071984270166769830) (lf 8560226080294565445652) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1204243) (lf 131948911853579) (lf 1204243) (lf 1204243)) (node (lf 26941055115281) (lf 1008911876090232872) (lf 26941055115281) (lf 26941055115281)) (node (lf 1531272257522516036) (lf 8855419045659984740416) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1085498367919587504) (lf 828750302701420570) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 120409073868947) (lf 918836587893719098) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564735) (lf 7527136367765052981292) (lf 1564735) (lf 1564735)) (node (lf 122610379350227) (lf 8855473108646722584676) (lf 122610379350227) (lf 122610379350227)) (node (lf 3522841) (lf 909828290805055524) (lf 3522841) (lf 3522841))) (node (node (lf 1008911880453079184) (lf 1026943869403299936) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1468229559387742274) (lf 1035940071326974004) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 123710025179297) (lf 7969930265536739541004) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375437) (lf 936859785516154954) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 55528357437477) (lf 1008892084880736284) (lf 55528357437477) (lf 55528357437477)) (node (lf 127557845958852) (lf 1080983764853276724) (lf 127557845958852) (lf 127557845958852)) (node (lf 15369789603) (lf 7969714097152671875092) (lf 15369789603) (lf 15369789603))) (node (node (lf 7527046286980976582794) (lf 85771235524636) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 864785690750451752) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 7896125300132025040954) (lf 14966972615) (lf 14966972615)) (node (lf 1630363545429098538) (lf 6493992586751244533782) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 5704687637) (lf 102263641554996) (lf 5704687637) (lf 5704687637)) (node (lf 1080961229026328720) (lf 1035945568885194792) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48934106488855) (lf 8855473095452583051340) (lf 48934106488855) (lf 48934106488855)) (node (lf 1941725) (lf 7010501426313609642016) (lf 1941725) (lf 1941725))) (node (node (lf 121506572181645) (lf 963875882433953856) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288670369) (lf 8412697176895033917484) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101304989) (lf 6051207673089068548108) (lf 15101304989) (lf 15101304989)) (node (lf 3244331) (lf 8560081975002093977638) (lf 3244331) (lf 3244331)))) (node (node (node (lf 106501) (lf 3514795) (lf 106501) (lf 106501)) (node (lf 56627600613411) (lf 85765531271196) (lf 56627600613411) (lf 56627600613411)) (node (lf 981897982156300426) (lf 1008908577555300406) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 130307497435301) (lf 8781397857995132813332) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1302667) (lf 94560953106443) (lf 1302667) (lf 1302667)) (node (lf 1062944631225090188) (lf 125351036878888) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353743) (lf 8855419042361449857082) (lf 132506252353743) (lf 132506252353743)) (node (lf 13503521126143666798638) (lf 7969759134248457289750) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 86871553228934) (lf 123154362794036) (lf 86871553228934) (lf 86871553228934)) (node (lf 11437512784544503578646) (lf 94561624293420) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999917878962176198) (lf 8486529211176512684116) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3482023) (lf 936849888300892192) (lf 3482023) (lf 3482023))) (node (node (lf 6375858207) (lf 1035940071326973963) (lf 6375858207) (lf 6375858207)) (node (lf 14161600707) (lf 125351036895284) (lf 14161600707) (lf 14161600707)) (node (lf 123710025195727) (lf 6125039685380314759180) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408183) (lf 7969930279830390702118) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1237127) (lf 3457387) (lf 1237127) (lf 1237127)) (node (lf 26940786663461) (lf 981870486713974812) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886871749) (lf 1035940071326974006) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108608643271) (lf 1044936278552674324) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 401425) (lf 119852807553035) (lf 401425) (lf 401425)) (node (lf 16040468655) (lf 954865381221548072) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 954868681233039424) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792661942320) (lf 7969876227838769135638) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 50031738724379) (lf 105562176487478) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816283967642) (lf 963864884029079596) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101272277) (lf 1035945569153761366) (lf 15101272277) (lf 15101272277)) (node (lf 3211535) (lf 828755800930730020) (lf 3211535) (lf 3211535))) (node (node (lf 87046201075363972919820304) (lf 1008923973335646294) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15369609413) (lf 963875879145439284) (lf 15369609413) (lf 15369609413)) (node (lf 53332690018337) (lf 828755799320117260) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342661) (lf 7969849220534656024624) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1155085) (lf 3424627) (lf 1155085) (lf 1155085)) (node (lf 96218878664867) (lf 8855355975473992138780) (lf 96218878664867) (lf 96218878664867)) (node (lf 5436465223) (lf 1026940568519524406) (lf 5436465223) (lf 5436465223)) (node (lf 57731273498665) (lf 7969687076654419230742) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10403094675) (lf 94567328546860) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446953) (lf 981896874993221672) (lf 62126769446953) (lf 62126769446953)) (node (lf 1531272257522401300) (lf 1080969471202246720) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 974899) (lf 6272631660065350516762) (lf 974899) (lf 974899))) (node (node (lf 8043618171440365453450) (lf 963872584167505978) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11732412989545260630046) (lf 8265006130714777223212) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 121510733373595) (lf 5903624713299868942348) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277083) (lf 7969876235535350530084) (lf 3277083) (lf 3277083))) (node (node (lf 2885984291) (lf 123152416636939) (lf 2885984291) (lf 2885984291)) (node (lf 14430101703) (lf 981901273039798324) (lf 14430101703) (lf 14430101703)) (node (lf 123709622460577) (lf 6493929535256949604372) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211601) (lf 8560226106682844512324) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 1080949679992406044) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 58829174317131) (lf 1080987063388209204) (lf 58829174317131) (lf 58829174317131)) (node (lf 1876069) (lf 6493992585651732906004) (lf 1876069) (lf 1876069))) (node (node (lf 385041) (lf 864776899422322716) (lf 385041) (lf 385041)) (node (lf 97318390292621) (lf 981879282806915112) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 8265096210403906191418) (lf 1712209) (lf 1712209)) (node (lf 16175177933) (lf 7674584207470803320854) (lf 16175177933) (lf 16175177933))) (node (node (lf 954848892909928580) (lf 105557411659787) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3691421747) (lf 1026940568519524392) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 8486466160781729382484) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1949886) (lf 7969732118148251156512) (lf 1949886) (lf 1949886))) (node (node (lf 990878240020267148) (lf 1008911878707740736) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115221553312) (lf 1008900881645305900) (lf 106115221553312) (lf 106115221553312)) (node (lf 8265136760400524181660) (lf 7231799293808627335180) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3522861) (lf 909828290939273254) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1409392645) (lf 3457381) (lf 1409392645) (lf 1409392645)) (node (lf 56628540137507) (lf 954848888547082268) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535388921925) (lf 954868679756480566) (lf 44535388921925) (lf 44535388921925)) (node (lf 1062975421309026468) (lf 828759098391920660) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1433735) (lf 9060139048) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 102258474139688) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353741) (lf 8855446063959214129210) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194319) (lf 8191147084731138834454) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214780949) (lf 125351036878859) (lf 2214780949) (lf 2214780949)) (node (lf 1531963) (lf 954857684640104492) (lf 1531963) (lf 1531963)) (node (lf 999917328870719638) (lf 8855473099850629562452) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3211529) (lf 7969885240535582031904) (lf 3211529) (lf 3211529))) (node (node (lf 14966595743) (lf 963886874261880843) (lf 14966595743) (lf 14966595743)) (node (lf 8338874188302428700867) (lf 864793387331960884) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321423) (lf 7674566187574735667212) (lf 15101321423) (lf 15101321423)) (node (lf 3522871) (lf 828759099868315690) (lf 3522871) (lf 3522871)))) (node (node (node (lf 335877) (lf 3244399) (lf 335877) (lf 335877)) (node (lf 57727649128487) (lf 1080949679992520732) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724033677) (lf 1008922871206674486) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608413863) (lf 7453367392674450538516) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436219409) (lf 125353386082344) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 1026922976333217832) (lf 12819226791) (lf 12819226791)) (node (lf 14698602707) (lf 8412679173491640680512) (lf 14698602707) (lf 14698602707)) (node (lf 132507192107185) (lf 7969903249436533407766) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 85232590957989897410068490) (lf 117656804573238) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 483373) (lf 7084387488397454164012) (lf 483373) (lf 483373)) (node (lf 1794139) (lf 8486529214475047567450) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 828759099465662500) (lf 3326223) (lf 3326223))) (node (node (lf 106113677893777) (lf 1035945568885194763) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377247941) (lf 1035933474257109044) (lf 125908377247941) (lf 125908377247941)) (node (lf 12986944728738332016672) (lf 7453277316283856453644) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3260743) (lf 8191327243009885143088) (lf 3260743) (lf 3260743)))) (node (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 783720904639398026) (lf 8412670146501176623132) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 123152416636982) (lf 6375989323) (lf 6375989323)) (node (lf 132506789404901) (lf 6493974572352735019030) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 12013723795) (lf 918828887084204043) (lf 12013723795) (lf 12013723795)) (node (lf 91882494649641645491191824) (lf 112157300195368) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 121510599237781) (lf 8412670172889455689804) (lf 121510599237781) (lf 121510599237781)) (node (lf 1666396739890462770) (lf 828753601236353050) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 18143888236557) (lf 1008908577555300363) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575599) (lf 8265060173910305767468) (lf 12953575599) (lf 12953575599)) (node (lf 120410684874907) (lf 6493920523659648335884) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195173) (lf 8191327236412815376420) (lf 3195173) (lf 3195173))) (node (node (lf 11476967587) (lf 126450951569419) (lf 11476967587) (lf 11476967587)) (node (lf 14027382981) (lf 116555346772020) (lf 14027382981) (lf 14027382981)) (node (lf 1013430876934635680) (lf 7969669061156398088212) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3375445))))))
set_option maxRecDepth 524288 in
private def p34889 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5c6038817082ef01c40bb425580b209528bac1bb2153015c854516780ae459a8b9c6a70565430e2aa87108f2b430c3ca50258d4e11a2442c5f1204916ae2d581350ece1f241bb45ab8b5622141bb5119837e17bc0f451038bde07aa1fec05b07f9427e27f81268f9320a43e44787859606bc88c8787213d1e2e881878a8f0f1e1c43e87c49fa309747e851719f3e0cc476247ed8f961fb28b7c7490ee322043b8516d80ce034414b804100f545ae3438318a2d300bc1f25167837604da807c1bb01911d6e039900e81571d6c055516581d6122c064516381d6458624680c8a2bf1cd403f515d898a17fa8adc6cf095545661c481eea2af01ac85f51558fb21cf28a9c06d0e6644c28a8c7730fb5453e43a88468eaf02ac3f38756a2530e9c89447dd8fba02aa8a6c2c5213d452e0759146a2931f6c3f3c8830fcd451e03982d1019110de03a84368eab02ac3aa88810e7a018c0029110a28b0c3c064514381ce07a28a0c00707d544fe071913c887701d421d513d80b20b4c064513b835e01a40799139866242fa89bc4bd019144d630f822aa26700dc03f512581ae11f4892503b84ba0c0481d909ea26311d4897c3a707d944b606b84830c924492895c0ab0eaa22043fa84aa8ebf1d7c05551298d2610b280cc5d92031449e3a087f8a24b09a439751238eaa02aa890c0ab0eaa220439e8062a22342841214885a22202aa43ac88510ea1bfa88fc6eb063144763fa84a8a237013c08e5119868a0dca88bc7410f4944562ec84aca227068c05880c30d720dd4364838906311f763ee8246a2231d6c3e3c8610f8d443e3758316a21b0a1c18950ab802a02ac855872a8f3720a43cd47d590fa1f52885c1ff05694426371901e8fc71f2c3f151078dc60c62882c191207d440e41487788e6b1cd4055510183fe089a87fc757015542b61a280ab215a056280cc0ab095a40643aa50fd85ae1bb287dc0f521bd43e63a0874c84e30d1413850f789aa168c2b3486d80b221b287ac4d309dd43ce0358270a1e30d7c5e747c1910a1f02877c30d044d43b63fe87cb0ea51d463cd88290ea1299e1ae8a66a1d743a45ff8111149543a6087811715050936169824c90db0b4c4364817910a205a873c7630f2d1d763ae80aa900322144004ae395c60d7455d50e583c60e7284cc0e12131438e24780c8a1c30d7451250df80ae071c09b479391021e4a86ec1f90c9a092286dc87d0f0d1d0643e8740a17f02ac85f8134a1b303a42fb81eea1af1e5486182fc8e97220c3a5509ba1360bf286ac629214b1bfc8528838a17b01ac0fc90cd04e61e1485dc8830f291f7685e87868f0706940bf80ab00fa1cd63aa88810e911cce3f180ab0e6a1d7a394c7830f161ca4399873d0fc242ea3acc75901551cbe05587550eb21ca4397873d0fba42ee85d8062a1a702ac1f6875921a321f43ee50cf8f1620a43f050cd83f2090a865c26f198943261d3851d07e50bfe17f80aaa18f01ec17d90c58e96430e44187a2a18301d424480c88ec721f43b150bf8ec642f643e875885ff1d7417f87a98e661ea285dc00707d942660378191213142e616f90b780b209323bbc8610eed42d610c8d4aa1670e4c0f350a7a14e1e0a858c8810f051dce44187728fb322043ec50af815642b63b990ab91061d5a0bac07102e942a607a81368ecb1d944308788a14f220439e50a5910e21ca118c073046140b603a902ca1471ccc3c54853910a214a850c78b01561ccc3ae423185b60a02114c229003a08c284fc1f90481427617d909b81561e844408754a1330124048509780b20b7c436c1fd04991cde39b886ca12b007c018822682f301c40bc50938d1219aa848c6bd0e3d423e1ea87bf8b32141239dc73b0f7d423610382090e0d41562ce9054a117156c844c6890e21421e0e785e08f5b22143d65085a0f61782841d02f006542062f084d1106241fe40184f08f6b221c3da507d8d221bb283dc801110a20ba83cc363168d41de26984f0a0eb163c38c507389a2414a838c133066d21de43b86fe900721fc401476d81d20e7a39cc7390ed941be1c886f2a0db1ffc40ac887102941ae3428710a0d3039c18950678d221c42832c1e30bfd418e2b386ff103221fc43b50618ffe202e443880aa0bf0d4c1aa832504fd417682c8706a0b70e74184c3110612032282cc02d005e187282bc20d05ba09fa82ac1df010a0672829c70d0a8e04cc290505185b209fa827c5990d460f7c234504d89a213ba825c35306ae412603981ff05b609fa823c37d06a5411629a852f020d410e07c811ca02f0ed480b504180ea12441da843aa07f03d408e503d823a00b4116503b8f0622043d05039816a03140f450378a76408a3efc7df206b21843b250338cae1c1a818c0bb018200ca817c20104061c1a816c493087540ae37686f505ae40a624d80c8a04f03ec2745025891a408e0df85d09043220441041f18b2a11c20f5c1f1016207aa810c6a70e31407e073901d872e0c6280dc4a90fb2406644087f4a02f01d424884328beb17d438c45eb837e07a42f58718a02b01d41d7844f091210ca809c6a72023167438c500f85ba0a02806c4250d3120ee442883aa0171a9c804c5950e31401e212856aa00b199c12a50038966131c0645001820a05ca7ffc4db09ba00ca12ac20505b209527fec5a309aa15927fdc23d04d5) (ReplayFast.packedGroup 6 0x37624c2c6c10d7e03240ed84cb0bf9242e36080c883b707840ed80c8915f48743e189f5245e251438c89b70d4227a4485858306be0db44c28169115d48be034806d0b4216e42dd89e913be13542b6522585c61b1a90ec7c313ea25144db89e90b721c8438e82e30d8e123c501c55d0bf127fe36389fb85c61c824e6c5570bf126de3e189f5128a01a403692130ad215ac4e685a1099e13544ef854b0a6e17e44d4c3ff0a092516034806d0b16164c4f492131399207e186839c8f87487438c921d00d201b4035881f10b621643e187f3103a25144f485690ad6484c2d086fd139a1c842cd836f115e0d1c1b39224928b01b4033858d0b22163c4e688af136e0d9c1b6921b0892112c4d4890b1406127c1e2830d13f61bd240fc9ff00d201b403586990d361aac30086fb0e3a1c7c2d0836f245e27a42b4881f0f860d1c4c2837d13520d8c4a2522f80d201b403585910ade15cc2b888af0e0e3c1c1b08349130927ee34689faa45b22bc1b58944a43f0c34378521da43a280c350921ea457156c833522985ba489e0ff827ea43b4874911521b80da019c90d522380da01ac91189fb0d4a242c4ff86990d561c7c1af8365244b26141be89a8a44727fc910c06d00d6485290ec06d00ce21643f9921d0d4e487e4858369128948764db921b894a112290cc2e5039a0e7290bc1cd07354856302869aa427134c2b552118fc2434485187590016090a907c06f01c20322906c01b044d482e2ce9055019201bc0ce52098b1e161a8a7d14f0ca1481e0268092a40b0d141bb5203809e08b2900c74b0fb547fe13491fd874e45561f6915500c547ee24b81b90a5e40042bd81e10ba145860df80e922c11f7e28e887b0fbe04d28fcc2c107160dca8fbc03d01ae09a403151f585820e2c3ae87c906e547ce2cb81a0a3e30b541c8911ea3df03f48b351ed8b86137c2c051eb8d4e11ba800c57b200147a60e08136a3cf03dc0dc818502e147960698043088a01fa8f1c17102ea04142c050d7851207dc86b51e183760e540f751dd85ae47728efc6610e0d47763728318a3b7187438351d981ce42640c88049055a024c09385990e3137ee6fd8141029a3b7a6fdcdfb028e39a28ebc59b0e310ee62dd85f8876f0ee41db8706a15b01ac16390aca3ab429c121517188c206540494fe3a2e23f8a8c3c2ad230d474e42e88190ac9439e8738274a3a31afc38e50cf85ae1c7a122d0cf0489447e075911ea39f125c1fe4f35872a3cd28e6c479106d472e02b81c7019147262f881eea38f16ec39051c58e8e1ff425651c3839204da8e0c73b066d46fe0e382d507220e1a8dec2d70dc60c5a807c057201d46ee1558718a373157c0af51b783960e1a8dac69f0e3146ce1a281af02b146c61bd80c8a35f0b540e59162a053072c81451ad8a9a135c84751ab87460faa8d4c50f0271469e00983eca0530b8c81450cfa19e0fc28d2c62f0e0d468e222807ca34316642835141906e1d7c39e87e32282018a8cfc17b0249463e8c78386a33b0eb41fe519b8046089a8ccc33f070d465e287864307f946561578718a3270cfc0ac422fa05e08ba8c8c74100c5463e171871ca31b0e8c1f6518b89160ff28c4c3930679461e2318094a30b131437a518385c6460624c80c8a2ff12ec37a50d7857a435c139517d812a16740cd517b8d464042408c8110dfd45e640a8564a2cb21e4821811d0c5e457e07d8706a2b7039422f80948767065438c43b187660ec4383515380960abc2338094a27706c441b5133857e095c894512d8246166c0ce512981a2010414b90c6a24b091c891d0cf07d916ae0db85aaa227121c88950c780ce431a88ac06722bd1e0e0678782a193037c8ad50bd80da449281ec2bf225940ee23e9152910f0afc81d427180d609c2441c0d90951220623c911490ff01b4894487d859644ea43dc47f219121e6027903c90ef016c8b2486f88ee0fb2432c0672265218e16290bc90c3013c113415980d2056203fc06700fd09ce035827282b701a40ad415f80d2057a03dc06700f510ae036842a885301b4214407d80ce01f213ac06b04e910b6036842c82bb01a40ae485d90fe21da424c87f1091203e43f880e8f7321fc3dc476b90fe1daa41ec87f10791cb643e872c8f0321f43c048379102448a393c8810e4d1f96440885c8f9f22043f247c38f9e1f0a3d9c7cf0f651e7e3e7879e8f231f3c3c8476f8f9e1dba41ac8371069207641b881c902320dc4084807906e201a3f9c8370fe5215e4378856909721bc42547f190de1fc241fc86f107d1cc6443873090a3221c4284845910e21123e5c7cb10c9213e3e5884e90571f2c41547fd8f961ff23ebc7cb0fad20a64148862909b20a4426482790c2209a3bec8610ef91cae441872a8fa7220c3e9477f91061dfa37fc87b0dfd21ce43c86fe8e6321cc37f40158e620052396c72d00291cae39580148e4f1c9c00a5177868a06bc1638372849b0164126505780e6415a828c07320a1410e0279042886701d4219409980de026204ac06f0129401602c9004886b01d421a443980ea10e2128c05904a1093e02c824e84a70164129428580e60a1213ec07304f909fe039827e850301cc140428380e60a0a09bc057026d04f602b813c812701bc049409180de024204bc06f012d04ee02b813a8273015c09c500180e240020b9c07102e5)) (q (ReplayFast.packedGroup 6 0x55c83146db8e3e1b6c3884fe38d7a1c727e8c4172316106a7b7c55b211d3cd637d832c9d9b181431349e18b2e17f24c5c1bd24dd261e10c832d0f5e1ec441f88070c521be427849838c264be24bdc605247a1a524bbc6051072214434a49158d5a182434a43cf879e0f7401948c5803645a220fc04d013108d620f88c50469107e20f89150469107e11a841f06ba251a4b9c68f0e252556304914e883f227447b80b9005242dc96392cd017602e4363823d00ea01cc38a8555083e3e247548fa90d26278248dc83d10d523161ae88bc846b227411a84238ce61c4a11ac2350422255447b8287113a4b1c05c807500de009c00c8073005242dc462841f0652246c116831f0d4a262c15a82e5084608e411e89870c2625cc3418ecc92e7246c0378027003204cc09789770e0e135c26f8973024625ec08b8d81084a109c06680372229108e754826b02821e3c3d6832c883f3b147cf8fe31fa2051479a423592aa23dc44e92c7017201d4037806500e600a415b86a70d4a42dc462896f1316260c11a8219123508d67b78f491b8e3a64211841f047208d4097812b019a00dc85548fba3aa018a47bc8f7259223ea97fc5a10bc54bf63ff880b0a414bc62d192f0a5f7044496a52f98d0618e26ebc2971bad4bde08484f0a5eb08f48a752f38aaa1c526d1c07500e216442c24d9fa5e6368c21f8d9ea5e711042218ed4a5e304cc76552ef805242da976c5530e2923de1af88f6a5d712e42ff52e98dfe4b9e40384eea5cb01bc013801900e24b8e091819ea5c3201c37f49518b16254247bc35d11ed4b7e355871ea5bb01bc00c8073005208b415b52db8aae141296cc83f0f5d4b360378073061a4b32969c7170569229e0378071114d4b261b4891a9f0f3acc1988f86a4b312047e1c6b91ec320a43ae4f599c1605fc6bc4f4b8b1607a24f0c13313c13bde302862892a301d403885b90b09229e2cb81e30339227696380b900ea01bc00c8073005242dc44e8ef9072e0e4c0f188a71eb2246c45e8f4b044e23dc77b82171282253413789510e3216742c88923126a10946ec82971f81254649d80bb015a01cc351869d124613344a884a505e23f0a77bc0731ded3d2e1cb80731e9649627accef9072e4b242cd871906d23d2c1ae88fa9e97006401492d30d4a08b27a2c4250d293bde77b8f45068a3d2c12e8f609e8b3d6474a83311e894b5e33d8628a59301bc013801900e601c4091819f0e2e0ad41ae836911f54b162a49076914f24544aa4897912e04440878928912f225c08b88a6913b4b14964889ca58b0d8496250718e1a41c296ac4d10a8a13c2896c70d02661514088852120c213c277cc06f004e0064038912d03313bde037807300e2369c77b828d1df14b4e037807300e20ac415b839725a31c5c0ce52cf803200a411346558caa1c1a966c6a1056947f623e91fca5970064014822ca5930d7444b491586ba2452963c027016e04da962c36b123537060c08dc0a5870b4c95d52c1809a025295fc20b041a1c1a95ec06b057a1d7295dc1fd049d10b623e83a707e6452421652b981d6133295bc481074e19341f952b58c9a0fc2959c4350876163c92352b180da11fc41b52af84d23e9a956c2cb036e1d62955c04901c60a7c04a52a983860d340b852a781ce4a960de80c8a547115c38c52a18dd60e5c18a529f81ce4a760df80c8a5370b4413f529985a24a6289ac28722694a6614e929783fe09f294ac1bd05aa0e541c3528380ae4a0a949c4df13bd4a46302862aa51f49bc064807106ad4a36220843f1b093216301860919094a1e0de9286a51736340a38d72a50f4a1c0f752898282053475e52878aa64a1619e8714a507016c29e528189321c7219dc0e901c2362a199c3330dee0cea86bc69321ad49fe01b844100f949f62b08428a4ef0a3493b527b8f961e7293cc04f024549de03d875121e549d6333824ea4e706b40798158a4e30b541c35127a24e12aa937c07305b60322231c463012a1a84266526d820605e2935c72b0e7d49a602986350459499e04382b48f2b0af417d879521e54996242864507d9431686282fca4c71b3c18052618a5a497e0e080fd027149760e1834d05b60e1a18dc2ad01c6025218ac31b01660c5292dc39b03261c6292cc2b3056a495e0ca9194a4ab167404781a0a4a719e436a521786de485a840c543210149463018628a49f13442a184f0a49b211441c524b907618a286ac60321a949262c98504a48f137c2c1524581ee05c2090c12700360482921c4d9211d490626c8504a47f1564919523d8c4e48ee41e8854a4731a7437a52378e6e1b6291ac0e5012948ce2c684d90a0d48c6400883b0c4e1be4277522f89b2142a916c68d0c71488e0b4819ea43b135c284514589ae141a83fc3df0c7d36c60f1839a9b2b16444ef49f590a21fba4f4c82f0bb9277e0b48582936f01a4036921309a6261683f8818928b1f4c3fb48af83aa1792446c6170c2a00ca3e1c4d90b0112fe3e18719097e206c42b92228f871f0c4fa85972459132e1839144897f01a403688af099e12fc2b589e8897f48743e189f5245e22bc38e86bf0d821c844a2888d00ca01a4036806700d6139426f84e707fa277c2658585086a12fc2fe81bd241e36c46d5851d02723652265c4e70e3a1afc36087210afe070c4c280c902e2132c1a685fd241e) (ReplayFast.packedGroup 6 0x1c4245ac8b5017a02bc0f78eaf0bbe005c011822d13de24f49ad82590f054d6e02b8f659d42051478f493d817a02bc0f789ef002e008c11680bf004224f412c8f650246419c18c8ff984ba053470f4f65818202fc05e80af1e82174426c9067211e0c64266825d1ec924f646c893d0a8e3d0446949ef802e008c116802126b24d5c94481231e823fe42a388d9126e08644f7535980b2015c9a9cead028a3caa45ad3530bbe016402b8021002e008c38888b512c63ab4347822d1ea205040a28e331e56048c1cb8f411f2a098c9a149638042005c4b18f4102464d5e02c805726ab051c0a68df4a513016402b8f7ea1df180c928870b2149258e3478ff9002e008c116805900ae151c4b188d9126e27bc09982191d253fe600b8023045a016402b88d31256276c10c8f7f828e3a4a45ac5df0e2222d44f9c9f31e821a249aa895e9e83016c02b84d70a7527ce344893d13e615244e5c9cb047a25624f9c963047a27ca49ec8d90a92233a45ad3530bbe016c02b8021002e22d4771893d0a76135c09181411cd924f602b8ee3268609747ed8397028a3d0245ad3531d5e177c06080bd00ae22d449e85d121de1c4475e825d11a6236445f88b92666233c26c858d081a141249ec05b00ae008400b853b09ae048c6ff805702923a2c1cb928904ba22e408b88ce916b1c4406080bd015e008400b80230d1e1a4411684cd028205147bf91ad0246385c71281e9127a096480988b49eff4d0c8778ebf84ba09647b34eaf8bbe016c02c8057002e008c29e8eaf1dce3eec9a1826104b23fe47ef8f7e9d5f016402b81471d5e177c75f908926ab151c883c96313e608f446c4ebf80ae177c02c8ebf1f76051c7574ebf8bbe015c02d853d11a6177c9a987211d7e1c4438e80bf015e097412c91070bbe1c4400b80231ed23f7e347822c9d7f015c02d853d0722234c12e8fdf028e3afa9a9c5df0e29257e4ee895f047a234a9a8d351028a05246fc53519c220504740534f84921d9409a534d8042005c0914f39828a3ce29a5c8d903aa231a72acecb028239529a4d33311714d1e2c8816903354ce699c9052a68b05140a48dfca66b275c0ea8996a65f016c02c86bd0cdd3e4e1b7871e8f07231c1b188b88bbf1e0c38785412186156c2ef933511a5271613082691e451b7614e83128bbf3e4c86180c1017a02bc010801702460cf487786dd0bbe0df4390839d0ba207a406080af002e16440b4871908c6067a36ec9c5039a1b748e0c37d0739271601080170246015c4eb89c512c624dc08b81331bee09a470046dd839a470436e835d12a64ccc4ba51c1922224ac492891702660c8c38684d120a60e74409836f238143be06080bd265e0e44483c5d10e411b761ae89708bbf430c7c9833d0042005c09186dd20c2177c1ae89248dbb430c06080bd015e005c0118fdd072e0e4c0f4871f0e4217442c887190dba13348bd86a7045a43bc49e890711e543be70f82691c51241e10a8219120d177e83085df022e24da2efc5df1062203c1ae891120e624aa830c971022e245a7f5c5910e313f7602c8e1904c238327e3ce4b04c238aa7c9d0c300b63e4c20a4991938a07544c84f9387823e4c46988cf117e4d0c38684d10a4241842774f939f8e3e4c99d869d0dea005c01190ef06793e4e05f80af00b2015c01080171fd63e4c7dc8ee504ba3f7418c839702463d0c09f8e6e9f274cfc06080bf015e016413482611f260c64363932a9fd74cec7e3c0591f8e099c7a7c2611e9d3f1e02c8fb904b23df23c1c0c1017e02f4057805b00b2015c38986910aaa103c2088fe71fe63b1c7f58fa10ba24d0c12e8259007a3f4c7b8831705520a741558de91f8e1c6403382c50b2215c42b981e91fde3c3c79b844308fa1e0a9a1c8d3026622fa9a0c25d04b23d7a99fc05b00b24cf6309866ca677005c011822ca673202c41653378d1608b299ac8d9117e22e4999855b119d4cce268932d20c2414a997c0c1017e02bc997831725724cc63539074a65f1b94375932aa65b045c927532b8e3e0e4438951f9835247e2994c2bf22214c9e3948242841f1c04382820ea61f040c07c819aa2df034c0d881810ac2468c8b7930ea64b07d4991c2cd04851fa6066847f0ac20e9422184290fd21fb43a087d50ea6018c1e4821700fd4c86091811d263f166c282531d89524c6e8c887f88a13007c012802b00623ffc284531988ea10fc21483c70faa1fa298bcf3304ba3cba98ac0c5016a07ba989c20505424142988c3af08654c3e078818102b54c362bd8178a617423485b5277868a0a3498581590006003c93b530b8ef21ddc3cd874f04e2001403d53098ac2057a983c1b7059e0dda93bc2bd24ed4c160d680f302694c0e0da875ca6030e4c1a852f9877a1c1a964c01d02393d8616282488f3b040429981388317062c92242f9836604d217ac58f085e47b2177c06d0d2607e417791110486218c3c682f50f961ad2177c2ef04e61e7485d87cb21fe0be435a42ef85e20bbc7b086b4a58f26a438344c183ca13042fe523d833a47cc07b8178935312541de84348a9716ec2a585f909ae26a429b51d590ae206a8c5d18b021e045c53f518b948e04445fd5169a2d2224c08b88a2a2d304440878924927b45a446f8215127945a610d82171171388e7118e250a2e37ca831c059049e00a406441578646))) (q (q (ReplayFast.packedGroup 6 0x252a986c93300d201b4986881b2722484c4935391926601a4036930d10363ff449685690b4215ac26787170ab6141429b84030e214c363cf894f0fe2215c90d925392421a8c49f8f05a442252a3cfc71700d201b4033869f0d3a252c490893f244221643f9881d08960f041e289271e0a24e43cf89330ad63ff4267892d10b71534282479f8e2e252c34e893f244221643f9806d00ce1a7c490844b078a249c1e0866b89b2156c282429b80ce01ac335894f0d421a7447a894b127e488442d879f0536085c45d4f0580d201b41e083c5124e155c98685048cd7252c782866b097d3c16782885310d222ec3569252a61b133c26c856b126519ae7828855107a22ec33588f50d4a1a9c49f89210c0a19ec31383c52116249a782d221127e1a9447a866b91760a1c38b806d00ce01ac9c8866b10b621643cf87f305360db410b8895127e1a8c49084492436127c49c81e30aba17fa335c06900da01ac34c891524421a6c35584bf127e1804340871d26561c7c33581cb06fa0dfc7b190b7211a3c14016930ca7230d9448f538f8cee085c928538d85a6094a9c5c02d003608b29c4c1fd04a14a1e1c99286a70f0e5c9b85327892a0b74363524793de4c9a7b0c1f91ec13bd62e292469b830f149484daf9b5e370477a53858b26141a68ad2510c52181468a53838c2619a29c0c357053a412a9bfc29d0c6a07fc115537d89b2160a9bdc70707624de630d8032a0a30e9421f84289ec7081482849f993f209747b153778cba094a9bac0fd21bd28c69ba9377144208645185377842a085c5235375940e286410d8a08a6e70c4c35083189e9706247a58172a6e3039c0f381ef06260c642cb8e82a6df007c1d79320a6db1c0484682d3049d2516222804301a611dc1d1894523561f6c86887d30ff20f1c2a484a8928b111402180d30a8a151c1e3894509514dae03480f3035a42aa9b4c3a308ee111402191e5222a1d340989367a1a20faa9b2c5a102594c8e3269322a6c716740d053618bda4d7e2af85d0a6bb15f40b9534ba1e61e6c95e534989d21c1a6d7c18302fa36ba99fc4550e314cd61b282fca3371c6437483169ec709647b1516f802e466a883c183220d455603581f90e55441e067807c808f011c8b750cd8b2a46d2842c7010a153c0e14b807e92d711944b54ef1872e447a748c1f922213a36781817f1ba51e8e16290cc8eff1dfc3d14e838d421c626ddc0bf015e0c624ebc6130c7526463f3878492d7119c38c496992d23bc40c08dba92d3060c0be8daa91b3119438c48cf8d4e023c238451b872607ba279c3a7085108fe2c68718825b146c279870f025a02f40578021002e07bc11f85df8ab6048a279c51b0aaa146c2ad896912d605040a280bd025a02bc0f7851b0a82177c24f805b0042005c20a83c111b213cc0918fdd119d13ce268908509e52366010801702463f7446c496b92d205040a2851b0a82177c24f805b13ae156c20a89bd0782178483d84f692d302f409680af03de146c2a085df093e016c4b4896b0292156c20a899107824cd438684d125fa13ca4b5c0d900b6016402b8e8d1d1e3a1c73d826108ee192439489ef12d6090a4f7c013000a45524b4c5df01b202f409680af03de146c02d805900ae25a47468e8f1d0e39ec13084770c921ca4123896b859a0b2c748871b1d0525a602c80570042005c0a4855b024638046fa82612695259e2ce91b4916b180c313451f861a0e7a11fc05726a104b628d855b0bbe04b499f868f0a3619cc2a080d926921a44344895f139613448838967007a147c44488bf11be23940319053078608fc39e880d0e4e2004086924e8a3f25ac26889ef04ba096445a89690e12494441c883b101621a428f864d0da922d699988b492d725ac47649cb9396233a4b3c4d109de20143ff883f1016414c4b488bf12ce096492853498aaa146a095c12f025642aa99fc51b025a1c3c02c80570042005c7548141024638b2445c73d0fb20faa11dd20100f904b628d85df00b2015c01080170aaa156c38981230476222c99f8269025a3ac299fc05900ae4cfc6fa8ea702920e5c73d533f80b205140a08fdd072e38aa445c51b0aaa156c2ef8713111608ea732c59112c5222e01080170246015c130825d025a3b04700839702923a3a11dc8d9117e234c9a488ce825b008400b812300b608ec09681411cc908ee02c81411c6904b69a18021002e048c011812d267e08b40a082591c5104b623b934312be04cc098812d111625a411d823707d2036402f90aa9fbf08b44b1c6a50e31146e2ef849f00b610643478fdf0a36258c02c801700461c5411690ef26b23d441cb935b84c63e52877c25904ba4d6c1cb8f669fbf258c2ef849f00b6236420c84130d221a3c3448673078223b446f88e51172129430188c90c4e0f5442088cf100e045c27b451b92c6177c28d8711017a02bc0f7801700464d6412c8fdf26b5146e05e80af03de016c02b8021002e4d2c7458f3f0282146c70b8f410245146e24f805b11b2234c28d841908261a4434786890ce60f0447688df11ca129430188c90c4e0f5442092e7119d27ce02c8057028e053c73d49638e2227cc4b14a018dd21c624b5c96b047a28027c8c31f21dd3d3628b8e929d5f247410c89a293f33d341318f9093df259c11e89f8916b244411e89428bbf177c45a893d8d1e) (ReplayFast.packedGroup 6 0x44b41ae8363191d44b65e1835b17a9443e06181ee9f971a444ef4a6794ce3f2a501c4b914054426112863ea20f12ec34683d7082943765fc836b14f92a0e1b58a82a18f48ec31450ad85a20c62828d05106d60d8c5345051947e0d9c5ea489f94960d9c5f04893913e224a81dc2dd0ddd403610282d9050907b60dc81eca0034004532c36b06ba2992800cbc906c22912530d00106ba0dac5305001947e0d845e14fcf90ae2452533c36b14cd227e1b58363113d29be1b1836b14dd3f2e5e783611495224e449836712393f0606c931c9eb7165c91e4f4b858249da3f4c03b0fd13d0623e91fe9e6306bc8564f0981a2431a782c49525653c0e1d29318938b271498b4ddf81be498a3efc1b50fbd372616392049b8b11ec8644db381b240ea443c0d7110d36ae0dc8f4a940b039c8f049fd80823c0a4fbc1b1261127c624292b493db034c8d149eb85aa4a9a4f3c4d122592786075910e93bf1a7c8bf4271858e09c2440c0dd110121fe23e887e93a30b2486e49b98b264b6a4c6c591131926d61038250935f014c9bf49a188ea41424bfc2d326ed252e0e2935c927300fc88348cf8b3a233a484c2d7221124160dd8138920719d492848f985c249d245dc591252522de07e91e8912303948c3486581c245c240ec0cd10c9206e32c936c8d33153c7a0466b838a4002231c45d054e0a9645b88e101290836231829b103a0834335894b00ce01ac0368dd90136000405182870d4a0a9415089fd1b9224e46ef466b903a0834033806d0d421a7414d866b04523722335c69d0d42206a106c29b08c619ac34c820d129519c621b843509b20ebc285420d8d3a0a6c231866b0d32207445d843d0e2e019c035889111f201a40338f631202031c24a849104fe0a04018820d087205a46d48db30ce236aa480c437086a00c41dd89df0505224614d84630cd61a6444848f98452206c6e248e1803a007c46bc27f018e10d2459c64d248d1a6634c88bb087a1c5c03680670d4a1a844fe922110b21fcc22583c513a20dac1b1835d120a22ca40ec29b08c619ac470881d01ca1c5c07085fd01c625fc036806b11f23f3c7e58f310bb2235a47cc0b30502470447e481d8d3225fc4a588bb087a0254024809725821c5c034806d0d3a0da447c8909131a48844818859103a15ac90984cf0a1624024c6c1690b0925fe38b809b0002028c036806b050e1a943509195055a0a9c4fe8f5b1f8224e610c892185fa46443d248e18536118c33588bb087a238405a8437086a007c49c88b71242026249cc6a101060dac45948e1917610f44708097012a007400f8439086a031c13f892191f2243e38b890d82d2160c38283569037206c10c82151211238634c88bb087a1c5c03680670d4a1a844fe922110b21fcc22583c1078a2744470809306c60d74482c9af131a248421b849506fa1c8a34cc3690d31238600f8049245e10e246dc717139922de05980b504fe00c421a466b88c60a6c2d0866a9163126c16e80c89037238410d88b68ce3193433884be8cd70da434c88bb0e2e01a403680671036243c34e8909244221643f9881d089615a41e083c5120619ac480481b91761c5c034806d00ce1a9435089fd244221643f9881d089615a41e083c513da19ac4e84699940a1a844864463853622ec38b806900da01ac34c89390b4225fc40d856913d6236c3f8883306d222c4482890d02d216e44fb84a50bc607340ce82a7010602247838f090926118a4c4c4a50bb9236e34c806d12fe22ec38b806711b5206e34c88bb0e2e01b4033881b0fe2236e90d844913ee127c2ae88db0bfd24e614d893912fd25b61b1835d12d923f61b1836911f925fe34c8363135524e614d8699130224161ae898891f30d741b488f891230dac44848db83c622c61b588b091230da444848d786d2241234cc35d06c622ec1b4806d00d6235c35288fd11f20df439088db10b24b7c34c48db8b4201a403687f3103a486c2b489050b72240a46bc35d06c622ec036806700d624e434d885510b220f43f9881d2436112424f88d711b626844bf898186fa1c824a7c1e313c124860b4937c91b71c5c50148d780d201b42d08569124215b446d85b911ad24e6034806d00d61be43028981134a0df438f87210d561a6442c87f3103a486c2b58921924227c247fc1fd216d22ee45d86a50d4623fa45dc8bb136a1a9c1b48908924316e44f348bb9176248449c869f12970da44874939924223fe1b488fe92431a8435389ba91770da445d86a7137248843028855107a15b446548bb921a48843028855107a15b445b479f822e4b522b6c21925ad0a6e3cf894f053615b449086a7117515b62b69249127e01b403384490fde2144782456da49224fc3cf894f12962484252856d1271252e14d879f129e1b4435388f5129648843028855052a20f4314456d893e15b438b900ca4931e7c4a7829b0d4a22ee47a82f1117540362dc8a028adb1e7c4a7829b00da019c03589330ada2484924881b0fe21124367885720194926499930d1272494c49385570e2e01a4036856b0ad2133c26a85a1249224b42fc83ff0a6d15b698689391266494c49385570e2e01a403686a3211e12e449f894b099e17e491085a110b220742b6525380d201b4909881b10ae494c034806d2426206c42b87f10f3e253c14d806700d61124367900da01a)) (q (ReplayFast.packedGroup 6 0x4f247fe4b7d96fa0d946654b9997320d946774b9d99b60d945c642a5a7ae2e748bd944502d21644152943f27824ffca23c01d005a048aa1fc59102d250faa22cb9d28871a3c86193e2a79b20d44384b9da7ae2e742c8868f283a36549b293cca83b05a42c8941c973b45ec5ce93d70d1e401aa20c5a106de1c82a1ac4d520db168c829500786d20d8c42c8b7916ea2dbc21290c316e6045c8364569884a401c2b486f90b4250d434a543f8e0a0c9c2c38493086a007ca1ec123284950ee2128914a8370074016941a973b15ac9f0837d130205a438f93e32186126c35593d70ce61a2c34086c705ba0d4418e8369173e2e145ac8aa1173a2e5411e86090e16134c8a7541d8e0a139c9e0801d28354f369f88169283a4f5c38393d91b2a0c9c9e683cf27ce49e431e5439908a219a9f0c37d27c150de2498434854b05a42c882a50b0950d6355871ca45b1a749165433822e4b12a18c6bf096a1bb2a17c1ff25351c9e39387d1079150b6309863ca8570fec33454298b421c829c8c69d2721503e212940ea84f4fdc2ee54258336067c0708094a847134c803542190b25062a0fc32506a1507638186172781506e09193faa8332cfc1b28bd4a79b02dc9e65417a7da0d429f1c37d13021c7c24d85d1016e4f8aa03c5a327aa17742128831101e501a4f4d0f70b4627a2a0ac4372827124c9d2540798162eeca03941189aa414a8c8d1911679503e9fb8564a81b18243568696a817030c1c2905ea8132d041b28bd6a80f30542d18c0aa7fb016c05780c127f9501655583651521500e5a6836517c5500698081a0a7ff4f040cd819f003a077c04a53fd899a10529fdd3e706a606f40cd53f986a60d5403993eca7ef16844c053f580e201cc1aa53f38936408a9f8c0ad016e07bc77c53ef816a17429f6c325064e00ca9f0c35500e64f829f5c0c7016a0c5a9f4c37d07354f9e0cd819f01c207ba9f2c42527a911c6238846ea7c707149e653e186fa417c8b88354a7bf174424d871ea7bb031c2e8505786a2415c38353db875e10d29ecc3250c2e1c1a42dc4d70b36216a9ebc55b12794f562d189e91ff94f4e0ef839c89f313e438853d189ae216a9e7c69d0e314f3606181cb20bd49de351927696ef40bc113456b86d20d8c5bb43e182a615aa152c59111c20a9435183e0a79720644079052a78b135c9e253c9901e20625bcc36316f14f1e10d821915414f162a78536a7870b4c37753c186ae0d4c9dfc2db04fd4ef612e8fa0953f086c54f53bb8d3a184c33f8638a7730854592539b8d4208fa90fc6a1243d4b9e1b28b3e944f4e6c5a543bd9d9a4b9c4204307860e1a7c1de898120221fce51387f29477086c10c8a968fe71fcc51d4a2786c60dac51343bd8d3e0ef2183c30723a210da678ccf119be41b467453b7822e13c2516c36914594eb69d68bdaa76b0da45ca53b3878a48c29d8c369172d4ebe1b48b74a75b0d945a253ab97b20d945a153a9805a09fa9d3c0e101214e8e10a8b08921f2cfc1b68a3e860f0c1c34f87172745240638b890f12024e9624a871ca7471c848e8871d086a26a41dd858306961c1a9c9d39310810a661e28298a6ff0db451b519186ca2f4a183d075060d43f618f870b0e61412e10c8a9a931743f437a43e18b1e4dfc217816911c2160c380870520960d4c31f82db08b20f8413f819d2322008c4c553a18c02084431d539f8afe1c1a9cec0e70626030c0f3539b86ca2f82971c365168d464604292e2a0fb04cc404876f02a1243625d907c860f0c1c8c8939d13024e6c4864a2786d2289a9ced39b130228ee510836514754e6e2c888e123a224028c8c30706d6464297cc55d20cd46464c087f2921b0da41b18a2691c3164448648d787764be23f9c36723210a9646b88e1054a1fca9ccc369145121661b1836916e11fce0b492e28533215442c883d0fe6370414c844a96f30da45bc519186da2cea46bc02d005e235a2bbc68d0c7515d60258092860f01d41de8feb0aea0c1c38c857706ae1c0c192939923a210d4012801f0996032415982b501ca46429ccc0b1018a10d400f83af01260adc916822c860f02cc0638307086a0ad400f8092a72f0d8c522539581ca024a9c9c80709ed2a0e5418bfea723184c33f863aa7070f3c31c537f89ce05bc2c152c784324942953c489086915d61de87210e321c741a48575258d499e1e2904c8de30ed4248843488a31c141a943bd877a41d495380750e321144390838523a2132c93382e30de1499e26592670191226e1b5835d113511c621d848908e132761ae8c9c93d3205c4f44cb586ba32d29bbc36319dd4db608b935d863e0cb2953c025254d4cde3808668a63b0d8c669531986c6333a98bc36319d94c360179309803e048a953c0c108750ef683a83bd254d4b6e24f86d2a5af0d8452152b589ea4ace4038840a527125416e9292a54f1c8438e82db092a4a4e1428031087549de1eb8982a4c7070407e8172a0db3ff4836924ea4a70dac54252498d024e0a91ec36b14f548ee429922190d21b4a90dc6050ad948162d19332a3ff155429b4a6f81d60c621ded0750779227e537889e877b1c7424a83bca3d3134c909906d09dd47861c28720877b10ec1de83bb0e0e0d2439051a381be44aa8c8d3370de9461e00f822c88b7116c38c517f850a0b6c8b8c2dd0e3d44b695f8284991f) (q (ReplayFast.packedGroup 6 0x1c3c76c521587064826360871ea40b0a642cb871925f21aa2147c6750d5a0a3a8f4c38322e20d428eac59b0a0d46068c08b5aa32318649bc4a9786c60da454b518186d22eda8bcd0ed095144de95990f4a00f1af47f186ef235e1bb214ac7cf0e910a3e14a88691076214c77b828f09dd3fee15e934a99e30da45fc46db8e1a1b6a5ccc6850e251b6e09986da8dff1c3418f86fe972b1b041848b7fa7a6032241ed2b31b811f3611e8eb08db733c42b3456b90861e447fd43bfa5664a42152d17910710a6615283bf05322e6c1b48c1885330efc14c8b9f06d2307214cc83d0ad61f348038605077e0a949f0837d1302054c38f86db0b421aac14c8b9516fe2e142128b98853344dc1b48bf909a60a628a2c0ab104e16b23e6c83d0ad64f840b281610f9920f680393e30ad50a665a28beb17f210941e285650532206490a883d051e4a4289bd3b5181d431e39888391ded40de9ef8720a00f05a49f0856b877e15ac1df93ac953f086454f4ffd863e1c3442e49878cf6261a799c673218536ae2a7914499eb1a248614c49a0aa0c5a5f1d3b118212d462a19266947715548334a2785ee289a14ac6050daa0a2c14a90c709dd289e33d86d490b31c3c799469782823af2277c6050d2d0efe27783bf27c205a40b2816127c61f3609b837d21ee1c7c0b4898120221a7c2ce90c30aaa1a24363917105ae0d441ce8705030e40dc2038403208211aa1c7c7cd071d0efe1df84ef202247a4942855b144e21641b18a3b06d22dcc9028b50944f16740b4941d19ea48246ca832708ba1684a21819f039a042442c836306d242045b943bf877e289a5e9c6090e161ab4483c23d0ca10efe6d5816102d201c427791e917c62f4c1a583bf120d2f8e063900697a736ac0b491e9189213bc80892850ab650640b2813b02a61a7c5e9833d0e261a249d5825309a63ff45d58bdf15562f8c89b823d0d5a126c7d4513797564bc45eb50f78e3e41e624d87209ffb50242d190f71032203c1b29053166d312609689310b4624aa5e9c16102d22f4c0b2807120221a7c2e88ffd0e4231241e583d909d24dea624c16100e216745d38c49251d401e1c18906877f0c9c1929413077e0f2c1ec9030877f12bc06087030e0a1674235808b27da0fd41df4ffd8ba21b1c38e4ecd8b9210bc2c24dab89de40442ce93f123d24a142ad8cf5064e36aca05859d28864f9c0f790d90246064405a801f07b210ec2354dab8b3a33d41939443039a1c149048d9508ba16840cf810928324204a044cf5a8364f02678d3c90a413126042846a97a72f4c38e8bdd892617425e9c49511ae10ea5d3c4af226d2e669098b83a3aa1a525bec05b23012de601884e896eb0fdc3634b6f89ea4acc76646db8b36153c38c86db0d51111e212844694774ebc5ec44ef854a13bc9f0837d130205a40b2871f27c6126c86186890d221b1c35480b305ae1c646d5839c8ad32de451344ef89de15a41528a3b0e22156c5ba8b8294771a4435487190b3616445c144ef8ad247a415284eb14761c442a08b7509de401c60a44ef89de0d8c9d544ef96de33a42778cca96eb05a42c8941d287a36542c393c10b92172c193843526124f9a277cb75043613ba5b7c4eb17a62f745d58bd717b20f1430284d10e1a05a42c892e9287a0c749e04a3b8d221aa419e87190e2a1644208840f28ae2e645be83c5094a3f9a2b4c2a50ad228ec388855b0abe2dbc80392e696df157c8038bd4947747a434886a9067a1c6438a859b0a82514c42c855f18022fd425294068ad3157c8f484eb147615a45b79007144d2dbe3888b6f0a8210945d38c49078a4b8a624d0f50ffe502440a8ffc974f13ac2af90068ad315a46248ce3240a2f822b4c4eb0abe15a48038baa8ad31c445b7854109a613ac2af8569084a054c678945b078a181418e92e9200e1c34a044b6fa32213ac2af900717a528ee26991e90ce61a4419e87150a822dbc83c8ba7094a5164a288a3b06ca045c5a54a3b99ea28ec5f05079867a1c542a084d30abe10941de8cf106ca41e2678ccf1022e2f725b7cb6f23230d8c8c84b6f96de0da45e951e9867a4bca836c4d5279515a621294230ad247a440c882d078a203c269906d28aa17841b285a3171d516e9e08357005a516a9e5c5a3279643daa2ec3b707f9516e01884e9257d15a640a88510ad151662a4945917420d9467a5459878a43d45ced2b30c5913be1e28dc11082201c27784d11739515e5cb836519d10ef61e283bca8ab0754836ccdf20da311a5c1cb8306ca333aa29ccc706ca2deaa28c4f1100a200439b882f0da651342ee543d803a00b4a1e5443833606749eac04902454bf6170930a9deb18e402982269203134497e42a592024f5415293d702d24f84a0c490192024f54152816927c24eb2480d17b27aa0a944808541127924062c893cf02d24f8477a871912021684a288365166e2cf45a69443168151465e98be317562f5ca21c4a509a233da480c59102d224042c253d5a2f64f523e6c7370f994f56a2193d5289f1a2ca01c33d0e2511262ec8448a7ab0a949ea944327594f56a218a272756500c8c88425094a513c1b2868f28921c449ea8b40a89f1a3ca24871117ae4f562a093d4a89b1aaca25c5a10e39512634790c2a88b040409d4cf7a67217725d3cba706ca33daa1fc0c509993e4e3558f92a7ff) (ReplayFast.packedGroup 6 0xb2c41b54bd89124f6aa5dc1c902791e560fb82890f29514e018802f28a552e603582bd05124272a5ac2bd06011f5e3eb8752a8eb1a9431c54558c261a0431d53fd840a0b6485b53e791e6094c08080c3026d4df61698318a6cb4f9c9a3c1bb03354a4e24883b507f9213e32393250f1a213c33e523ba4220fb48e3c00d0026444240dc81b258618fa83ac3af286d4186243847b0bb9404635082b29e7303d409d49e385c2094a4eec1c70279276e400879e9383035c49049758b4617824b8c475095513de08884f692973ffc282494381be11e484e4931a4761a52495c05328e924962e29454922f0d5403990110d4e417a488c69f0d4e0c52183c3070dbe0b7424a9293050a00c483a843491e7423412848d3936a5172451c07305b20322449c47d074e0faa3dec0fd1295177e0a481451bed175e2c6937c8a3314644958937025a168439085d70bbe156c4de81170f7a1c4c28d88931fba234a449c5a103aa265c4c089748f7b0164387868912be38b22ebc9370a3224ac09685d70b421c8402b801700461c5449e851b13b6234c11682191ec9192e0a28ea08baf168438e86ab0a821754388893d20ce19cc34489db13c6234c4ee8603238e15b228cc93700b6015c48887bd11260c7c09687110e2a1684390851b0bae146c09689371e721764099836f025a1c3402d805900ae3b6c75683371dc614643db91f110ea1a2475e864b04ba239228dc0bd015e146a449c7bd122224dc02c80570a8e04cc75687110d12250a3dec9110e1a24dc05f80bd0a8204b42d085a30e421c7409987bd1262177c2ad892511260e1c48b93650f6e2004927904d22d20f042c8871911460d7c47948a38d4e1a84a5a868927f9224e05e80af130207bc9a388928f7b04cc09685a10e420dbc49b85a30e1a0c7c19b87b70f7a200439c932d0a82177c2ad89c120c20dac0a8835d114607349a38970a0c304b42d080bd015e45a41ae9061130207bc9a353658e4226041b7891706460cda4a9c0d700c524469b294b91302254c48854b992ae0d8c4884f3f8e1e3a3a79cc05b00ae3a2c28e8f3e8bbf008400b85de8baf145428985d71d0d11460b484509d973ce476554b7890a07d489154b5818202fc35086c692a70d744a9497586ba25d2a59c1cf1be152c619183349287250c11e88b8a4d749ac03154af8aaa4a0aa1ec6a1061a1bba4cfc1331d6125f6309805b00b250f249bc12d0b421c8449b835d12fa0df41b1899e940716545014ddf8586377a6e4c1af1b9147ae04791eaa5d7165497553c98b224f22766c58f1d9941fe351907e93fb03444fe540b8b22502aa45c6a5291549062c69240a6df03d4482454b8b26152a92cc3bb26dd444e1679112a3eb01b492c4ff9835247d2236c2591ff111ae236871708d5448e3269123264552b61858305019127ee4fd871ca957154c38854a98d8a1c7aa53cfe30d7a424433f91af0ddd529680390908bfb17042fe54a381d2438aa50c71f05ba47a41aa810302e5242e35f890a885f10bc2c0549fa9321c7c390839b293b0e64a4dc2d7253d52661c0837f0191525e1bf871f05ae4392764c48f0e39394e72981411d91525615c82b7060a0a12a49c04d00a20662237c06f00ea11baa48c07100ea161aa0dc07100de02b405b941a9e9703447a551f383c647caa47c4d309e952361ae8abea917185c111863aa21f02cc8875489837205e2a43c1a1033a03dc93c5485837a0662a41c363175d52065598425155951fe1ad8b389f7f07140cc43d387a6136c2854f5780e201cc1ab45778d3a15da6ebcfbf1bae3d5aa3ac07528e937860e583529bb7376c7e28de105223d9a6edd47f05120a5c6ed547f9b960a347ae540b82ce502aa3ec2d1050151ee26f8706a8f3031c05a831293db010c4f6428383fe0a0a77ac70304023bd2a3bc1c302f14836016920ca8eb0ebc0194b6786d22d9aa39d46d1c2e05146ff5471960e08f4698546f861a0ae2a36c14102923a2aa35c2db050951a63498272a8cf0eec219546585be093aa31c17928854d062c884e702ce4d04a30d4370b0d4d062c8941d0b0610d40b3903082c7058c2c14fd99fb24d047a4545f82021c1a8adc04d22b52d9e1ae8b66a8ab137ca0e4fd984c651527d6cfd904ba3eb2a2dc2e1049d0bbe16682eea8b3059c2c34fd59faa09747d354578b363ffc01981190a0d51569a08f8ca8a70ca41d8545180a2048a8afc0f922bd50f6340866ca84709a41308f8ca3d716748f5541d8b221602190c321063e30daa0dc1ef033150663878fe69eb7020c0ce41db83b603240418f5aa817139c2c1540985ae0c62578c36315e146c61bc91b0a80f165c38c53f1802e009402d83e5082526366ca898d09ca10d29f1c49708314f2e29d91c30a6d4f260b48586a76b17e42ff85bf03b54ec63028694a75f131420c52f1a5e21c629d6c4d309a235229d5c4d116214dee26984d119b54bc61be839d0dbe1c7a902d2f12409412e10d904aa5ef078c9bd52f18532165c97892f6a6f7165c97552f785324bb62ae9284a44316e46ca51c7907648821dfc3bf21e907862dd91c70b2e154c97685fb03c24a1a36dc4d10e1a04cc36d852102a620340cd880125ed4de63f387f6a697135436d53098aba4222978c1e325d7157497552e78ce64b8e2ae8710a5234294481528f870a05841a94ec39d86))))) (q (q (q (ReplayFast.packedGroup 6 0x4e46b952a3837a4dc2943c3971b0149ee1d18d84a2ab036403147e581be1b44256444ba14e35ec0fe80df0fca1fd442f90d1090a12b4145864304a10a2e242886f22620fc41458d890b52112c6c74273859209cc93d86b4a2571c14321864528ba361a1ddc49307753a460358e90a193193424290d121b60fb40099322a14f037c166825d1165113e22794bc91f706fc6c746b38c8e097c3d1878d0f961acc3498d8911f64102490c6cd04be0afc0f9800503f235f416d827f050e2482359c6cd0c8e0afc359509b857e444484d81f303f20a1c9df8d7c9ff7191c3ce953091f7068c3f7849f1ff60cec6bb81a5035623ea7fdc49100b6191c12f926f1afa1e8c858873d0de2113c8fb8d848fdf362c6ef8d8720823fec3f78d829ff706dc0d788fb9b1e15f46ba47ef9b16377c6c381a30fde35d40d681b11ae6363c29a813c8fdf15f46c781b526ea35ca1fdcd8b0c860afc3ce875508ee11ec23c8d871b26363c34d8d77028a35cc0e483fa8f3b000400588fa8d37190c02d86670cb635ec6c882bf04be108c36291611b161adc34d8d888d6f01b423a87548d37196c6c886671af6097c32181bf0e36360c1fd8d730d6e0cc46c294df214e47da1fdc3fb0d351ade1d6943708aa4a8a34dc1390f3a03fc8ef444b88ee112c42f87e521a21fd41f690c9074210f4a1b444b85861b3c23b86b8875305746c0428b801a0b0c36780df08ee1d7c89587cb0d6e0e9c1d183a90026003406f847708961fbc428869b05160bfc1ad8ffa9bbf455494382691bbd4a1e134915505861b3c06f9334a2ab191416186cf08ee1e843f286b882bb068c8aa8d7722ce00bc07780ff01fa550c09e8d751afe143c0d881af1b1e360c8228393250e361c38d80b3016a0cec6c983870d9e16ec2e2833f03d605ec9fd859d0866362444987db0fc243443b988290ff2057435b84251b8945560d288b71ae90176242864d03f201ac166912307da09743ed90d11afe0174aa1875880bb035402e8d7722aa03bc8b35543916e35d40d181a5035e04f46bb8d8301ce4a1aaa0c4230d961b346c58d7f05aa21da6f8c64d074612141f94bbf96be0d7c1b28bbe8a4b1494383452f8a5e42326cec147029a053c6f84d979b2e0a441448d9c9b2f365c1468e96aa7f54fc5148117144154fe0878111167d058e2c88162aa7b13545c14b5f86c60da41ae8b5e9cc34a347304e67aa7a399c2218d8aaa7b111421f8d88a637036498d8970aa7700c4104857707c954e61d19264843f43cc1ae821eaa5b1a1ca96553780a60f92092c049024954d63fb87e7085525c621f8970aa672ae41ae8ae0aa630b341308754aa5f06ec86c552d84aa4b0c15b54d184c2099c7a44de39502045c5244dcf9bc609841348dce9bc753446f14fd5a8463f52a90c26729870984788498589a626142b24fc79f8e548412e8e349f2f040c0b84f479e8e3e5a22ac4550ae2530a9c8c01900524e4296ec6a125b954ae25285e488df1a8c237552989a6044427855238976548a704cdaf1c11549e2ab915c88df16641ef846ea723089c9c8552589761a7c3764b83884a2e0c2b2552380ea01bc1eb846aaa4309841348e2aaa3f0a441468e1e9eb31c0c3344f09806e3c22701cf591c05546e6da8eeb0302382a211c423067a19cca8d889d0e253d1e130826904ce3d1aa8ec1811b6d546e1be93f49c0f19cca01496992d2381a312cd790c4a3612a8cc58b0b0d545e9fa9510a2a321ec8a889f6865300c401783289ffb1a8c31c469589aa10947fe88550d2944262cd93cea10b16641ef908520fd3cfe7458f3f1d010f8e35283e32211545607180928447185c111907e8aa30d3c38343b98aa20ee2a89c37d2a234b3447b550f8afa408aa86c36b14f1542e55a8c19042e2d129dcd3c727722e6a85ad0b5162554261ae8c30aa0f101c2fc4b7fa95a2dfaa82c1e30bf54296852862688bf117c90355038c0643f211dc0d31126110411d55018b9a4742a7fc4c90de9241e3858906a9fb278c9c686eea93b06e48a153e986fa43dc39093e90e3d415e1a7866b20ad4fa6a4e93e88af31a2438943bb877615e421d541986fa0e627fad4191fe953ee2a09088a94b1a8434394a4a9f31a9431d54a78b320f7c282467f8d7a19fc34e94a70dd9526e24d949aa9ef173c3904de1838a3782a7ac4df28cd52c611e94b09f2f3e5c12e82591ed53e5e7aa82631f2d1dfe06b82bd03ee00ec144826305f61dfc10f54f381ae09a436894b483af17640eb54f181ae0af405554ef8a4e4c2aa76c1fd240553ae38e91af0e3d252e2cd894aa9d32da459c8219152940fe028903e854b134c30283c50c4e109415254e780a214129cfd39f06ad53963518640a9c703dc07d8582a9c301cc16e94a29b53060c0be8da8a9bf0b2c12351258c920b2c89248b3890a22ca8eec39723b953760668062a0f341e436354db85ba0a12a6cd4990e41535e2cc850c9c2717e407485fa9c0f381c6c34e059c0a35ea704cd8d1c1205fc70b4e079c2605fc7034e059c0a05fc70654d5874607e42429122a9a7534c5db821516b5534e10c8217166d4bbe97780c8a9a309746ea464b829e192aa67d08d049d5336016811ca99700dc03d54c98b261c62a63c0f302b5531695f827ca987124c9885117a22e0bea32cc6590e0d4c4e9898718a98309843249246a97f) (ReplayFast.packedGroup 6 0x4a861f386ab01d609146bd866f29aa09646c08d7925420e5c2fac2ab0bea07baa6ac6ab07ce19bc3758d7b0c86360480f92a105a20a1c6be886329aa1a4c6c2844f1b115586ab081b70356360c6bb90f305aa09149b85561890a0b2403595832ac21934778556180d60b2424280d90ebe1f8c1229560ab0703643af87e3048a190cab0d56107e235ccac0c50f027955ee23b84931b92362489887e110524ff46be82c92af31a4c35d54699afa07cc80ec2c928d137263218dc91de34e346bd4dc98c8619346c9849b11f70b5c363487da1463d82122c2451b1621f423c957a90fb3bc46bb887d00d235d40e0927a90fb09146c580d91b9223ec6bd81a310fa364413095790ea921f643e8d870812407291dc4031b093bc61228d8b01b2372447d8d7b034606e40de8d751b0601a4165875504ba09846c08ef11afe36444848d929b93372447d95791af53726321901d10fa361c47d8d7b034610242008d911b0a098401e912100da01a46c48d752526070ca7b487d848a362c47d8d7b034611dc43e8d73038e07040e481bb1b0635d46c78d77059601a42ec80dd0eb202ac41b90d10f8e1fd480c84a90d9248ec2898d8d1de2364cac086430c9236442078d85007a399c8909327047a3722ac0d24707da09841d18d91081e3612abfc03d1b0948ee47d8d7b10fa35cc0e38d830596068c0e08d7500d209146c581bb1aee03740e48d8f08ee02ac41385b18bb216c243ed54f048a362c23b88fb1af606e40df81bd1aea363c6c180d90a3a21f2892c4071b0d444e2088d8c848b09146c884112039278614e89e0848b23ec6bd9113247603546bb81bb1ae606fc6c781bd1b06560419882610c9214748928013048948ee88988fb1af609840d1957f1b0e192491d9579859655e46c14ffb84c20b347fd5113a226363c24195819b0e55fe202901caafb0a148dcc43b067e46e2abdcd8f222707240df9112aaf306f40e39113a4f635da47dc8fb0186444c80e51dd8cbe093a47dc8fb1de2364a47dc0c3216e49ec6bb91dd11f549ee0a28d72a3bb07f46bc803b040a35f4035820724f6068c0588d77037206f46ba83591b0636041a282c72aea47746c580d92aef11e489055759afa35e46bf82b105122a52aafc4832ac149ee06190b703fa3bc493d8d92a9df0714390527b9af2099c1318d912aea35fa778cef1203b3634945814f037635da778d01d1de235da80ec0c3028a35cc80e8d7b222753bcaaf501daaee444c6c881451ae610246c380d50346071c6c182cf038235d4034875921a24074207927b07d9407632695789de355dc8898d91018606ec0dc81bf037a35cc6ba8d8f1b0640746c08d7b2af6035c06c8d7f1de2362aabdc87d0a3a55e62048d86a22755e46bb81bb22264a2aabcc14f22263632abbc487299e363c0e4928aa227533c33986ab0186444c6bd901d1ae642dc129955f041214b433454cf890a11ec6c3912b880a362a889c64704c20b340d191131ae606ec6bb80d51ff5444e16681a3028a35dc0dc81bf037a35d46c78d8300d20cc412387dd0f121e3406b87c70f96444c6bf501d828a35dc0df8d8f090e3604094928b0186533c06b80d91afe362c1cb911f1b2244ac80e885f21a255842028d86aac314741f854cf837a360c16781bf1b1e121c0dc8d7500d2068c061875f0f9640746c894cf2ac21ae26e4cdc91af9533e06186c9203e35fc36784111b1540760de8d83059e06fc6c784870162030c89586b90d921b3480e8d7ea257031406186430c8a093c4da94cf1b0e0824292912aaaeb031406186e32ae719743635329a7fa01ac6be5183853a0c5a359c05b0846032493782df05aa35f46bd8d7f00d607e48c180d70d664ca2ab8c2cd08e61ae2ab7c02d21bd55b606c9120aad70cecaa7556989320ff2ab3d5511afd55960e38138aac7124c6c755618c86094aaafd0b7005a04eaaaec0e7201d213e23a83a5085518966bc8625109d460e21186490c8e361c8c18d92aab7190c16c8d7d05a635fc1708d9305764af4a5e882921a21ae43668d910cbe4d3e1f88d86801f1f2c35c400983660cc40048759217e436c007824880130024005934eaab30b7c8538d7aaaaf0aec16982d51af6360c0fc83310ecb09243b29304a3471b3c8d142ef89020bbaaaac51d2aa71c6c6c7545f81fe517aaa8c0e72a9f05146bb554d828a552e09b8d72aa93143c28e9334a3df06d40d881ab1ae635d48f78d76aa8f1f6480282551b0e190c1f855458a6a363a80cc4792031550e6c5833b080a35dc0a78d8caa63425c6bc54bd80d60b1c3ac53fb8142029c23b847508f211ec6c38d891b1e364c03a929329361a6c6bf514b857e0b146bf914b1af94efe38d8d92a73f072409c51ed9afe098c06f82c30d9e095417e82891af90a2e14584ac92ff0cec131879780764552125c24b040e08140fe82b1056e0d443cb80e7072a4dca3cbc20503fa0adc3538717040e0d5c1588d7d0496190c018802d005201640d081730abe1e5c6c580eb22c64a9c9778d8f1b1247b424781391b2635cc349851d08591e5e103820506ae00b40fe82b70e2e06840b98d77050e35f4321833f03e611dc06e897f1b260b243cb497f840a07f41588d790c86081c104897f1b224e7c6c48267007647f2879c3911b011e5e03590f30f2e42ec86890ff07e2069c9bac50f266b)) (q (ReplayFast.packedGroup 6 0x14946c544c38602364c1878027004209142c480c90cc635ec04f84c286870c046c9830f004e008412285890192198c6bd809f0686361c261c0cb11650d0e1808d9309020c3c0138021048a162406480cb03a2360c3318d7b01fa35d408080ff013e00bc1a183fd0c861c1c32b8d912a8247d435c81a510be35dc86d955d048624846bf43438602364c2408027004209142c480c9019603f46ba806901fe027c28790451b1e06c42b0914501550c061878027004209142c480c9019607446c186631af603f46ba80690202027c077802f005a1c6c6c781b12b2e362423f92b101561e843bb89f7067e0a146be8e910c861b1c1c386c907120c241808d7e861f009c010858903a2360c3318d7b04c236441878d870812363412e8d7f13d6561a187c027004209142c480c9019607446c186631af603f46ba8069013e03bc017830f1b26193412e84851afe27ac0758d771b1606946c080ab1b6646fc3bb91b91b110c3e01386631af616241308d910042091406483431afa03fc0808655005e00b4383827f0d8e187418786a10c5e0ae21a1c02f01fa03fc0808589004e008412280c90cc635ec1308d910caa130c06581d11b0635d4034809f01de1c6c6c781b101561ddc1a195971b1116260e88d830cc635ec07e80ff23e21e9c2c4825d1afe36041ab91be8b1347c43d38d7d01fa35d408095351b0e125c24884991b1e16246c48d930ac21a4c59055358cc635ec8f887a71afa11cc07e8d7500d2027c07795351b26126c24a8d8f1b1206c4055877706870d0c4fb553583f211cc07e8d75013e4c8c326878d1d221f8c0d895351b1e0e9c99fc4931b1147c60e88d8301b2362c06b80d51afe35dc2598a04a25f09846c091f11b211e9e239809f075211cc3318d7b01fa35d4034809f01561d643bb90d10f4e364c89784911b0e1934a9a83a31b0a03bc017802d050a09fc19f815f0abe10e4353933eaa6b11cc1f6512f81fa35d4034809f08e6198c6bd80ab0eee1e9c6c9875921a203bc0168d89050a0cfc4fb8d8f092e361c326912e8f4f03bc016849b092a363ca9a8d8883a303f46ba80ff01de00b41b781d10f4e1ddcaca849b092a56646c755958f4e1ddc0e8879901fa35d41b786631af6040407f802d2b36190c8ef86551b0e364413095952b4706bc04f80ef005e0d1474895a182be11f4acfc55f2b3b10ec6c4559b805e07443cc80fd1aea01a404f81af0cc635ec07f80270042091406484c30eba1e6c1b780ef005a55bc6be81f91e620db413855999b1227dc1a29594ab2f10ec21a858f0b05130e2618d8f090611fc6c38d891e0b3c14ab444c38fd6361c23b8d8b098611f46c444c38d8e130ca1b47eb8a6a55a23d3c1d10f3203f46ba81af00d2040407f809f0042009c12280ab08e603243f58d8f0f4e11dc23a8d871b1214d48ef92928f4f03fc0e880fd1aea06bc034809f0cc635ec3cc80ab004e0084122847301921fac6c787a70f120dbc0168d8b0676458c6bb8d7f0716097418086c90d8e190c3d195948fd711e424195431b0d1e660108027048a032c06c80c9091e362a0e8c0fd1aea06bc1b780ff01de0084013802d048a364c3cc80cb01b203246c5848b091a12246c38d8f1b1215840e887eb10fe5656ab78d7c83a303646c5848d1b1e12246c4856101421ddc413815b0b5e05ec2e981d1207235da816c0ff01fa121c24284811b1e361c6c4904525251e666c980fd1aea06bc1b786631af601a407f809f01de00bc016956f1afa07e41a2879904ea1a4c6c4959101561ddc0af855f205a1c92ac8c02f0042009c122847308f610d45d38d8a8f3301a404f80ef0f3242ec3bb90ff02be1214240855f1b0e55de8208d88aadf0d4c14246658cca1c1aa9ac9f729ab0cfc14244cb8996364c242864300d20ea4397409f813e0aec331c02d216d132e3318706813f0aec017801b0042009c01682451af60b3416582bf058a364c6c18d7f1afa452c6c594d513d635dca9a93ed069a09fc9c084cb1af21c6c363803b04b2363c2ec809f020249ea04fc6430152027c38391df1b0e47f47e08d89087a26a2a9acd7b05760b146be802d050953566bd82c51afa0aec0168285059a364c24a8d890932361c1d3849b1b1e00841628d7d057e35fc1658d83014603bc017801b004e0cfc9f6834d1aea27dc3ba93811af207d401d872ca2970b346c98245091e452a8a2c8270b650576052815c8a5f091409c45258baa150423c80d9048a20dc3fa888329aa4a2c21e90170abe56048a2420783e614bc6c78207041214946c685d51b2608146be84031b0a0b2482084df21190b2623d849f1b12399ca6a8693074a54d20f9c03107fa4a4cab48473092e36246c98d8f00da07cc6bd82051afa1a4c1648409080636346c2928d0baa0e94a9a8882859308146be82c903fa35e46c780d91b22099c01d9577036a06dc6b9956f1b0507ce24b8d8f08e607ccac88d910d9655c2ac9c1ab203155c632382cd04c2090c3c687cb2ae1564620484031b1a361494685d5074a00f44418fc10fee09643f38d79085607fcac7c6931af91d96166851d0c9a1d92ac6c47b090a12046c58d871b1201d443b558b88f60b3c3ac55899b0606cc0ae8d72ab0f053c6bb49e185a227824a9c25d12a556160a28d732b0714aca5d54d581b2127c6c48e6708ea12a2871c2d721c5) (q (ReplayFast.packedGroup 6 0x3e0808d73013e03bc0078473092e124424584991b1e36246c58d93036a01b406c875f217e1ff428a8d8d080210246c28d910d9625c2007c101001e40d43a180a11af60bb46bf928b0802102412f4343805a11ec1a142ed805a091417682d306ed028600790350e861d9c851809f084e130c6bf80a105d9130e080809f05de09846c8840925150bbe1778062884f09744a982ef800a0902007c1011ae600bc12284c31b06109c05381b5034e06b41768d8f1aee35d46bf8103020a0bbc6bd825d0b120ff400791df1b160cec6c984070d6636422c4c101099714a4945400f85da35fc04f802f07fa190c8ef82471b261e34367800e85df0b7c17744278986360c0808d73013e03bc0178021004e04d428783fd0c864a2c0a28401080a10246bb8d851b1636444f5803d01b24fec21344c3820235cc04f80ef005e00840d982f90a1e0ff4321928b028a100420284091aee36146c58d9127f600f406c82ed084f0ffc6bf8d7b0da209a433391210de623ba1ffc2610f3a1f72176c1011ae6027c077802f07fe0b4c16a82d11af6360c6be81b300d60bb43ac80d91b16101494543ff820235cc0108027048a0c3eaa880c885df009c0108245019204046b9802d036a069c0d68d8f1aee35d48fd81030cca093a0e8c1011ae6009c12281d11afe0bbc6bd830f2aa244f21bbd58d24ea364a1acc2d30cc50c3e0e88d7f05de35ec16981011ae606cc035809f005a11cc24884990eba36246c988290d261aec321824e85df04046b981b300d6027c198830f08e6125c24c80ab1b1e364c3e3930683a304046b981b3013e03bc01781d11af60cc41778473092e126495e8d8f1b261f2498341d183a235d408181050cca0c021a1c8f91b250c3e0808d730366027c077802f06620bbe17687c506ed0bb63b190db026a465c7b041d1820235cc0d980ef03a2057c2af957701de04046b981b303a2057c04f806b0abe0c3c1768d7b066216ac6c781f9005e0bbc1fe850f217e4c1421390e685df190c1778f611b261e2434d87c723f235da187c4970922363c2b08d8885db027c0808d7303660bb495e8829005a23e46c983010c86197c8208d911b121b3434986b4860300b412842ed805a23e46c984812aed07460808d73036601ac04f87750eee1d0405581a51af607441708d9308f6362c1ff840704bf36148fb8d9083a311cc0108027005a0914064824f0cce364c23d9542834b1de43e4879b0eea436c0fc833104e2090417691768203027c077802f01fa35d403481d1034a0c046c982d705c60b746bf8d831afa035c1a2825f0202361c3f58d8f1e0a36244fb847f215d09d60f78d76820307441808d9305c235ec18782dd1afa07e404f801b05ae35fc12e82430c92364407e8d7505c6360c1a280ff06b2069408080ef005a55d413a815f0ef21e6c1388287234a08aa13ac1d10602364c1708d7b05ae35fc04f80d7034a03f46ba80690abe09d439f90ff08fa11dc6c48d8b12a64054abf42758abe07441808d9305ae0b8c07f80fd05ba0d646ba8d831afa0d1400d8d7f05c235ec12e9575061e07e404f82430c923644063802f005a42ec3e9827104ea0a1c115843b0c3e18d46c48d85074e109401e83c8861f07441808d9301fa35d41718d8305ba35f41a282d71afe035c0d280c700d2027c077802f0f0a436c3b995a10eb1097e0e883011b260b846bd82dd1afa07e416b8d7f01ae0b8c6c180c701fa35d408080ff013e190c8ef86551b0e364412f95a30f16090a180c1a503a203f46ba8069020203fc04f83011afe0b441698d7d1af60c3c3c283430c861e8c1308d91098640cc6c344c3890a43fc06c80d51b164a846bb4343861e1e140e883011afe0b4c6bd80fd1aea0b446be81f9034a01a404f902d21fe0d0c6c3806126450d0e0e883011afe03f416a80ff0d56031c01783fd208a1c92187c0fd1aea07441808d7f05aa360c1688d7d068a0b4c6bd81f9034a031c04f80ef005e42ec3b9827502be1a4cacf4301820203fc01683011af60c3c6c3866504a10c3e1808d7b01ae00b407f8101061e03f46ba80ff0202027c01684cb04a10c3e1348d910cb20942180c25d01ae0c046c78487034a03f46ba8069013e1d64868875d214609141878d870c9a4c8c009958107e50c3e0d280fd1aea01a404f91211ff600f491d8d908603035c04f801b005a0c0423d8485205a362c6c3864307fe101c6c28d910d9a47dc31287450f52213417e91350cf90c0606b81a501fa35d4034809f0eb20744063802f060243246c343018a6a0ff43218754834b074406380b301fa35d408080ff013e00bc0108027013a029c0d881a5035e363c6bb8d83205227ac16f8d931afe35ec12e83011166361a180c2450d6614d46c8903307f9074607e8d75020203fc0178021004e09142c480c90602364c1a18d890986361c3d08d7701d255746bf81d10362363c29a83fd0fde40cc6c841d1804e0084122858901921e846bb833b0602364caae8d7f0d9e11ec18780cb03a2360c3318d7b01fa35d4034862f21351e861a18d890602364cac880fd1aea069431783431b120c3c0138021048a162406480cb0cc635ec034809f01de00bc01680ab0eee3a44abe8d7c8c5f130c6c383431b120c046c986631af603f46ba806901fe027c32186472526364429690450806101c6c68d8f1b0a) (ReplayFast.packedGroup 6 0x35cc04f864d001210b46c1869305b635f20b3c0c700be05646c781011ae603bc04e80d901ae362c6bf82ed05ae0b4409a8d931afa1d843f3834280bf0b646bd81591b1e003c6c381011ae6091428785171b1a017c06c80d702ca362c6bf80c70bda0bb416b82d10ba2364c6be864d1ec226441a1405f801e361c0808d730a2e363428782d91af605646c780131aea0084013805f034e06cc6bb8d830bde1c6c6c9816722c2362c8538d7f253e0e5498a41678bde02cc063902306fe059c0f6405f820235cc099805f1b0605646c78301277d017e0078d87020235cc16c8d7b013e0cc412383011b26057c3ac90ff0e82436c12483e905de0b646bd80ef046e017c3954249813e1d6486d90d105b235ec00782491b0d0c0616c8d7b001e361c04f864d06e605646c780131aea00bc0368d8909260c02123c1591b1e004c6ba802f018e091c03683599b120c062be843a848f0c046bf82d91af6027c3ac90db048e364c16e8d7d04ba4532123c00f1b0e027c326825d048d0c0616c8d7b001e361c04f82d705a2364c6be864d00d642847b042d982b2363c0078d87020235cc04f82450cc6031c16c82df05a60b846be8d831afe364c03581b301ae1d7c3f6834306b235dc180850f0a2e17442f78d8c86030c0432181011ae6198c1698d7f01ae027c16c8d7d00d60b7c6c181b30eb24344007934e86b3198c18082d91afa01ac04f82d31afe035c0808d7305be360c0d9875d0f920e2caad81b302660dd21a1c0131aea003c6c3855f0afa21fc6c4430f8926543a0b2c021004e091406580d9019212346c54159805a05646bd90b91b0605646bd83591afe035c0808d73036a003c6c3851d005a0944aad90b682b3512c0ac8d7f020235cc0da800f1b0e14740098d75013e03bc12282d70f32057c85f81d1066235dc6c1839501ce0e1c0b281e682bf004c6ba802f005a01ac0368d7d02be36220e8c10124f50696326825d0141056606b81011ae606d40078d870a3a027c12e80a10c9205646c8415f892a0a140b7843a82b304046c0870f2515028690891c707e5004e05080131b2604046b98021004e091416b8799061e004c6c981011ae606b4034800f1b0e027c239849509361d7c6c48d8f0fc60562050c0131b2604046b981ad00d2003c6c3809f1afe035c0af875f0fc6028424a849b1b12363c0acc3a70a3a0faa050c00f1b0e04046b980131b2635fc0ac80a11af60cc46c1871b1b1e147406b81ad013e01a40af875f105600bc2d9855f0ac256720afc1011ae602846bd81590662360c0098d93001e361c241955282b335fc0af800f1b0e04046b98021004e09140e88d7f02b2360c06b80131b2604046b981ad00d2003c6c3809f01de555485f415982be035c01681a509860564a6a8d7c834b003c6c381011ae60084013824503a1057e06b80131b2602846bd81011ae606b40078d87013e03bc01780c705c60b746c18d7d06620d140d295a10985004e0508d7b020235cc0d6800f1b0e027c32684850026057c6bf80d70b560cc41b88d8282bf004c063800f1b0e02846bd864d020235cc0d680ef048a0b4416a8d7d1b0607e4aab834506621d94287851713a216ac6c78d8d0f0a03643b98d8b26c2057a009c00f1b0e02846bd864d020235cc0778021004e091400980cb01b2035c1a180c91b1635fc198848d0912360c6c08d8f1b120e448cc91508027003c6c38485014235ec32681011ae606b4034809f0eba1d7c85187e30b5618bc6bf825d2646004c09983f28c5f04046b980a11af616ac6c083311b06003c6c38485035a027c034875f0fc61d7441490ff0ee61934077802f048a0e441c3833f0d72057c364855f063229bc05a8d8b087618968988d888b57003c6c38485020235cc0d6809f00d21d7c3f1875d214602846bd864d04910dce3ae875f21461f8c124d1a704910d0e0078d87020235cc0778021004e091406580d90192362c24684891b1e1f7c6c440a1860200b485c86431b0602846c8865d068505660078d87020235cc03481ad01de027c85f85171b1a14746c7875d0f9243fc3b98ff906e605646bb838902f6440a261c00f1b0e04046b98069035a03bc04f90bf0a2e363428e8d8f0eba1f2487f877323660d148bb817b1ff20e248818d768687003c6c38d93090a04046b981ad00d2027c077802f005a0d646bf80d7216e4ff487f875d018e35f43b98829068a057c2af843b2af236220e8c47308ee55ac06440a18202003c0a9867301420b8433140a19eb219a43808106801f003c0808d73025e04046b9800f03a235ec6c083311b060d0c0508643013e00bc00d8021004e09141b885ab1afe0e441c393ed0986098412c8d911af2195c38381052701130e01381011ae6003c1988d83013e0284321834306e209146c085ab1afe0e4443b8d8b01b23a442618d7c8b570d0c0508643013e035c12e879d0ea9130e92e8d7500d21d521b8c2d505b635fc6be80d704ba3a420e8c3430142003c0808d73005a199c32f824d27fa42dc6c98d911afe35f416f86cd01ae09a46c181b303a24af41b887a929690d0e00781011ae6130c6c5847b08f2364c6c783431af60cc42c4c71b1b05130e2028377880e1c42176c1011ae600840138245235e03ac6c1913d066235ea12fc4cb1b1d028600781011ae605146c08d77060235ec19891891b05)))) (q (q (ReplayFast.packedGroup 6 0x362c36482ef2a5a35ea177c28708e60b341c582591af20a746be956103f20d0a05dc2d908e6040402f83731af64a1c6bb80d50176362c1778d93093612541ba8d8f1b12434403692ad07d343cc6c142ef88e60b341c582591af2360414e83911afa5624ab08db305dd02ee9438d7701aa11cc06380c101760024122815922c612248a58d931b1e36240d5806d0eb2434495b887b26e90e2e06c88b286eb056424a86251b150dce16c871727fa21b415b42d9a8f2092e00482451b020e5c1b841f380be361c0638d9103e6466c02f8473018e36440048245050e1c64374937305420aac6be8d7900d607dc12c8d7b1b02407c1c88d770342360c06a81a9058e1d749c6824d0f36092c13882d8868709cc6c78693267d07ce02f81011b0e36440f98d8b068646f424a8d8922621f8c3a39155007646ec6bc434388e6361c08081f31b16036439489ef1b264c8c6bd83431b12124c6c79561262635f21a1c4731b0e04040f98d8b01b227bc3948d93264635ec02f8d91083a1274500957a83e7017c0808473018e030405d8d91048a056437591630912364c18b8d8f1b120a1c1a18d7b03e635e44f08d7d0d26218a1a1c3a706860fcc3ed90bb049a4ff4a34434380120914aa441f3874e52da0f6c3431b0504060808d7b00be36440f982c91b2619340f68d8686e355346bb43598baa47148aa41ed820235ec02f8d9103e60b246c982cd048a016c20384090806362c6c28371228e07b46be8d8f00d60dca164c6e3281107b6122805b228e35f46c68643059207b494942c99b16091416485d30bb609d20f9c1011af6017c6c881f30dc60d621b8c4970922363c6c4806d06e507ce0808d7b00be36440f991bd06b3364c3268d8700be364420481359b1a053c09a41f3820235ec321805f1b22091418283591b1603641b88d8700b6100c6c2803d03e635f403582c503f20dcc6c78497019201c401580751aea0ff46c4853508ea0e949b58d7286e7100c6c284091b1a47bc29241f380be3644201805b0012091414e914700aa0fd41fb81f320610dc66e490f30e410d666c881591b26193489241018c864e3202fc05f0c863bc402f8423048a191c3248d931b0e0b5c5be405f820201646bd826111ca3604080805f00b60164339866f017e1c6c1c88fe30631017e02c8d7b04c2016c6c3805700be00241228d8305964a2c92384772a9a36046c58d77072e4362080c10104c2099c6bd886d1af104061ac8d93084609141b88d7b059a0dcc064810105aa360c04f8d73251606cc19894cf07fd0dc61ba84230012091489e83f91b0e21b46bc837107150dd61ba8ef0871700ec2398009048a47f40318d890e7a124c3ec8d8f2a920fc21bac3591b2609141668373228e35f408087a321621cf41ba8d87090a491a1bac063007a027c6c2840125150dce1668423048a031c2398101248e361c43b84970922362c6c78d890d961adcab881b1036e07e46ba8d831afa0d3494c81f51af10dc609b805e86b3108c122800f05ae362c06480d908e6126424a849b1b0e36246c7913100da1f8486890a30d860d648fe803b1af24b0c6bd92ad0f46360c6be9299069a0d249c0435984c2099c6bd92c31af10d0e1ca8d76860355146b942efaac63622176c0090a5d0b660b88d74849311dc8c642479b0e35ec15f80d908e6002412290a71b26125424d8d891b1e01b41d38246840b364c24a8d890936363c1d3806d01b211cc0048245040a35f415e8247a3de1d64868954907d508de6bf86d101ae12642488d931b12093c0fe82051af235f413290d6840f081c8ee41ed8a6a4a2a0e8c00921be4a2a0b3c009048a04dc9454165893e097406b83fa82bf35f40d494bc82b336448898d9102b235fcac3848f048a03a40af825d1af60b8432e906282bf035c370848f02be059c6be873d02ca35ec170957282cf018c01e840d1b09059600490b10f46453432191671ae60cc49128d8282bf03a4247807305ba403c208928a82b336442088d8d1b022424ac34135a50e35da080c05f013f0024122813680bf03546bb80d71afe03646c582451b020e5c86c928a802706ac958400f81d6438a004c02f001e361c0098d75001211cc241847d06b2363a004c00f1b0e00246c981591b1e059c0808d73013e017c09a816502be45040d9858882cf00246c982d91af605646c78021004e07446bb949b04ba35fa004c1011ae6553c0f6813502b2363c01081671afe017c0808d7305b235ec0b2809f001e361c32680091b06009c94f839501ce124ca3c831913e209646c486c90fc235e4414829d2b1e1ad20f6c13502b2363c0078d8705b235ec0b2809f1165059e0078d8705b235ec32681591b1e04d40b2805f020235cc04f8021004e097405081a71aee45848538d8a826b017c16c8d7b001e361c0808d73013e059c09a81ed1b2619340048d8305aa0b6c6bf8d7d04ba55643d18d8b0f1a1f8c95b8df11b1240546c24135818e017c16c8d7b02b2363c0078d87020235cc077809d01b2035c6c58d7f05da0b5c16881351b2635f43b3864d10f907b602f82d91af604046b9809f01de0b8c16e8d831afa06cc198915682cf017c16c8d7b02b2363c0098d75020235cc04f80ef0afa3624036816703da364c1718d83036644e20f6c167002635d40ac8d8f0afa36242af805f05b235ec0078d870202) (ReplayFast.packedGroup 6 0xafc12e80a1248d000e00191a9004902863268100804b000c02b80a108fa00946c440a1800a362c02e805f1af60afc12e80d701420694080c64902b2364a012c0051b16091486080051b16017402f8d7b057e097406b88b31b26056416e86491afa1e8c3c690b10fc61cf41f7800712a5000e0028d8b00ba017c6bd82bf04ba035c6b98d81004a190c0808d9302b2108c92390bd090636246c7954f0be204d40018d830a3640a2001c25d0662537c3c490b1206a1cf417c800312a504d60028d8b0be2143c28b8885061e36342b8819f2231040602e805f1af60afc12e80d7116500966b9805d00be35ec15f825d01ae00946c9864d090a069425f81330fb900966b980051b16017402f8d7b057e0974172824502b219cc32484bf217a40f46c48d8f2a9e00946be87a321621cf48fb928b08163612012d4e1264e00944ef9436800b0f9c02e805f1af60afc12e80d7048a429c12384771b2604046be807305ba032402b8d73026a22243ac91212282436c0028133048104d60d9815f1b05040602f8d7b00ba429c6c983e7048e04046c182e3026a057c6b991cb00e235d40d8955282bf06d4aa9415d8ae605ca09ac05f1af607e4035847700ba0afc12e80d7001209143ac914121b6143c12081332669040602f8d7b03f201ac23b805d057e097406b8009048a04043ac914121b6143c1a18240820311dc0d98d7300ba017c6bd82bf0751017e02f82e105be1c7a02fc05900ba091402f8d8b2182362409a8d870202098c47f8d78826b017c6c58059048a122c0648423080e3642080c05f1b16016412281011b1e123445180c91afa108c0ac815e820311f4036805f1b16016402e80d7020205646c982c323de1cbc890864300764aec6bc410188fa017412284230192123c6c98645058642f405dc15d1b01017e02c805d05ca091402f8d910846032405d82371b0e377c102824e8177364405d83f91b0d02ee321847300ba1b4413480d7048a377c6c9849b092a363c6c491310fc243443d487f90fca22042e98d7703de0e24a7983031afa0a1c7b1405f80ba017c6c384770176190c32e8d9305861b3c080813504c635e422586b8826b035c8aa8035000e00f401d886f1b0a35e43f0863503fa1ea4115828705f90406367847701ae1cf43a387d90ffa0a2a05dc05f1b0e01741728245257635e401d826322aa1d143d491ed049e0814831405f8cbe081c32f82450932418a02ecd7f00be364402e80bb1af6197c9c640bb8176362c6bf805d00b609140f6810108f611d46c98d8905ae01d4064410183da36046bf805d00b6017c6c882450202364c16b82c9019222741c893f4820335fc08081351afa0b1405d8d8b01b207d4035875921b63d840f6805d00b60024122824b1b1201d406482d504e7360c198954a849735fc08081351afa0b1405d8d8b01b207d4035875f0f9655e20fac1ed026a35f40fc82c51b0235fc02e805b0202017c6c88245014e562416a839101920b2418c831300ea364c36482871b1207ce349827283db04d46be81f9058a360405d8d8b01b235fc02e8101018e11cc24b84910932363c6c48d9303da05760ae81b51ae507b6349806b0ebe1d743e5879b0d6a40743648287062d04d609a8d8104b235e405d8d8b01b235fc02e805b048a451c13a81f3092e124424c86c9072e0e446c78d891b2635dc6c1806d059a06a480c41358176362c06c8d7f00ba016c08082451b0207b48a3813508e6125c24884991af2363c6c48d9303ea01b499282cd21460b6488841ed9b0202ec6c580d91afe017402d810100be36441228d7d00d60b143d190db2146092c0f680c908e6125c3ae8d8f05b305749818d7283db35f403a88e703da3622125cd7d00d6036416b82d51b26360c23d95892b1507b632d815f9b261a4c47541358176362c6bf805d00b6017c6c88245228e09d44d784910d9236146c4803d263502ee6bf805f1b22101c02ec05f1b22017405d8411026902ee02f8d9100ba1bac05d937d1af502ee6c3805f1b220174375840d1b0a0e8c0ac8d93090a04041f680bb21a244bc0f683191b0635dc16880d502bd07b602f805d1b221bac1228259062a17d46bc40bb890a448ca5b81f91af227846be405d8176361c080805f1b2209146c580d908ee01746c4913121a21fe41258d7d00e6451c89e8d7b03da0bbc36486e30956364c94682cd071626bc12c8d7883db015c6b981ed1b660b2c1f441ed834e06cc0f6424b9b0e04046c5805d1b1211dc12583731af60b1416c8db3075235ca1b9c0bb048a016416992ee849701746c48d871b1602ec02f8d91048a092c6bd82d322d6418a125c10122621f6c85d847700be36440fc82c51b660b246c08d932b12407416a910c80bb361c6c5847701b202ec080805f1b2200241228075227a35ec02e824b05de35f416283190592360416a8d931b065624a5e90d121b60fc44e8850f06870cc499a42ef848a36ec8a342d988ee03641628d810722360cac48331297a436c7b0427585a2460a02ec0bb048a01d489e8d7b1b16361c02f8d910dc6364c166838b04b235e402e830d22de0c2202ec05f1b221b8c6c98d8b0dd21c64166838b04b235e40f98d7d2ac2363c6c0824508aa36141d1805d2516179cac2827483e70b4436e40bb9b0e040402f8d91018e07cc38b82d901760b2488f83191b26)) (q (ReplayFast.packedGroup 6 0x127c35c47258ad230742d18c150dd7163c33e46b98ad230742a4880f1062421c35c8a4a8837106c8ce84188dc315a42a38c1c8d9b3d0c3878f368d73233c30d46b78cd614ea32cc1d50a921782312c5690a9230722b4c6590c4a2eec2ae871525c60cf49848c270e121a3c61186030ad2292c32c85a125f216e42e08c1509aa055c5e7837d294218be83c871e8ad34b9c35b85690b2e1c64370862e8d6f19642dc8c150b76302c2df85c10dc2165c2d08949129a525c06486b706fa0e745dd80eb0bfe15042ac86cc8d6f19642df85c1129225342cb949701921adc2dd86b90b722aec37092f91856076c0bc8b4b01ee0bc48f980e501c64d442ef88590bfd1b860f186590bde4a1236ecbbb0db70c8c83846b78b2e078c176819d0cb216844a4894d0b7616e42e085bf1816305435b9497241648d42ff85410ab22eec366c6db17fd1aee2ac85068d7352ec32c46b7a95a078c1ce819d0106526233ec7190cfa1a8c3538b4b240a43c235ac59720c91ace2cb9504889f490422787c28d37164c4e6467d94960db438c86a71695199e30189068cb3157439086590bf217ec7098949129a1c74332c48f00b919662cb86588cc70df4533465994ce260444f451f840e1c3c28f46578f6a1ffa32ac3c524ce4acc313462f8e2e25244a6855d0bfe17ec26384b30b821c5419e9499295a0e72312c5bb1815186e5a5835f06da2f3c14c8a4a8b8f171c0b145f58c360a122f8c3d724590dce1b98d971b3517b607381ee8bb70ca41db45b38a7603d49e545ab847a162609983388ae7094c16f83508ae319e45e9452f9e4a14960a28ea88a37180c102438b87161c82265c3c110b5130e846945a828715240a144bf864621d224ec6ab0d9e4bfc392449190d62124483448b8f660cb20a1ca9b0d1e1a245c38b8916aa180c385823d167e08642b6831f1072210c3da87b30672050c196448987ce14ea225c043078e1f5c03e442d822e2e1a213c229045a1a8488543ff86ba2b921fdc6df0e310fd60f6861d20b24b221f9d49929ee242a1f7c65d13c50fa6361871c87530f5ca72438b87360e64a4d871e83e3124c0f8417782e205dc0e2858086eb367c769437380ee365c74a82971d650dc603b828d1bad0d0e6f18111021e2ff204bc0e1012d0cee8c78720862b405c1808412861f3ce487d94f7026d0c0e1a287948603122421942fd88fe49f217cc0c501621bac26642efa2aa11dc44542ed833a01240cd42e3809e012c0cf42d9878a2dba166c04927290b2607b81b902e50b16070828b8092024a139c27304c6096479142739e260974788425faa721214399424b83964242123c4a50da5091641d87ad1e6a18a2120c24104ce530c12285d91e9d09161308f52848309047908f830bb23df2120c24104b23cbc2ec8fbc848309647dc423786fa43da103c6a1061a1bd2102c3c50c4d07d635382b883e30ebc21d41ed805e007c08e41d18222045c52241a7834e044408b8a4c834f2a140878c00834b044408b8a4282cf01d4249929c82cb12e40f8415f9d8e05047284159838a2f7209ac1c502f104067298147029a37e205dc3d529ad02a65ac8369176902868be8198813f0d7c5e4405f88f206dc41b405d85c64a92012c12126a1001e23c80d3088215840ad877b0eee1fb43a78429000e01f2004c1c32909001606e91cc8007027c6b9954f000a000c0738d7f0582360c15e8d7d0586364c15f8d7b0152027c6b980091b0e009439e95552a8d009600180e71afe00141608d83057e35ec4bf95308013001415e8d7d0586364c15f90051af5001604f8d7300065544004800508f2363c24f80251b0e027c00180af01da132c9fd4025813e35cc00184772ad50026004809f1ae605146c091891aed002604f8d730006559c00180cb013e35cc6c181b300121d6486d88370e7a00946bd8331084d0096012803b1af207f400180b3216d009604f8d731b0606cc00180cb001220dc39e80b311fe00946bc40099b06027c6b98003016602bc004806b00da002c6be8d8900ba35e40ff892b1b0a028402f873d216202ec47f8d7a81770cc412040a1800602cc12e90b71af5017e0018009048a029c19d837080bb027c6b98d8304c64ca46bd83311181009613180030196018a002c09f1ae655ac001c0031b0e00140808025092e02ec6c74025820202846c580031b0e016c02f8d7b00ba091409a8d73036606b40da81a71b0635d46c78d7724de01c48148d7d1b261b3c012928b110e17bc8ac413585da04040018d87026a35cc0da825e826b04d46c180031b0e14b40e841358202000c6c381b3036e0c02080c0a11b1600140018d8700b6017402f8d7b057e097406b8009048a04d46be81011b0a00f405391210e7a01b400590b11b120904248926f04e5040609a8d7d00e600140018d8700b6017402f8d7b057e097406b824502021d640368d890922032416e8d9302b2190c3ce41598006361c02f8d7b080612fc3238d90826b001402e805f1af60afc06b806b0eb2040602e805f1af609740508d8b0e82029c6c280031b0e10040b340a7807a4552050c0031b0e10140b34005813e4a2c0018d87000a363c23c912a800b000c6c385292256029c0018d8700ba017c6bd84751b12059494940038012091400280a7000500960048245025e552a002c0051b16017406b805f1af6) (q (ReplayFast.packedGroup 6 0x25d623a8441095243b403f49718aae254e2c9850c8a173ffc285494d890a434a4a4c4d5199d250e383892189ce139401943759b3e0dd46d084451db905963538164921b01ac0368fcc921311ec36784ac91f3129436c86d70ce61aac388871d0a8216844c448ef8bfe06fc2fc48eb8c121ab45c146658e4217ec33285f89167051c79548b1836a250a451c4950869041e0b784e7020d227e3cd920123c9222e03988b0911301a489d4887807609647e0401388ea0374009911c8697070c1a58f9686a30df41a8487f86d60da4870487d86d628aa43dc47b234521dea8f800290e31c7ca4d872090db06640d0859128ed21ae03582bd0eb1218e5c28143171513ce279914911250896352868d044a522c1e7485f878a4e4c102467183da19c242cc4dd0239213ea53870120fd213625286d88ec31a1c3b047eb81a61faa112c639111a08943204849a9164e0a414c05b08310c0e06b83028fdf06bc0d68ece8fd711043f547ed821e04445e147eb88ea44523f0c80120ed1f7e70c81411d1d1f7616582c71f111f4e382912c8f9703fcab2417782ee161a3e4c7c9178a0d8452047c986d61f1e1ae8a628f8b4fd482f466581d21992187c0f5061d1f0e03594f08f5306fc8e44765805a1d923d3c61f24091d863b090908f4706bc7a547a184ba4aba279c47d09e51e7621f884e8d77164c35d479b88ee46aa3ccc287177d1e36037913e8f170c348084789806e53723c2c6a128dd1dee34f890c8983165426042c583220b12164c1850591117e072845e8ef30e0ca504767809e45923b2c01b26811d8699790068eab0dfc8b8472f81ae3d02394c5cb23c11b86070920682b315f40ac46b9809e420a312c11d02420144920461b8b2a17fa2f1c28d299515a601d826722a905760e280f7031a0572068c0d1218a01ea265c1b71f850b7e16f8252889f113c5f0889f0ad2186c60e84cb1816178c61586a11fd648ac60a8bff09aa168c39486588bc7132c6058569089e227c5f0835b179e198c5f88625184e186c2f18c1d094a1ae45ff84d10dba308c352871903aa16442f2872f18291b763018b510cea4acc10246b98ad23074227889f17c20d6c5e7866317e212942658c0b0c4a309c30d85e323ae156c3528711184619cc3018abb05ee1b644348871107620d431385dd0782168c9208c14899715a4227889f17c20d6c5e7866317e2189461385e3183a28ec8619449185619cc61184a51576180c17b86d910d220ec9d9862709962ffa312c5690c3625244a68625294a30aa312c6b90c4919f635091d68cc7404c14c45e38dc2302c51d8569183a30ac3708c0b0a922ffc8d68bf1094a135c2278be103aa150438887610ce6168455d85e305ee48dc4194625a1162ffa227c7550c4a302c3318c2b0ad2307433e8bf1094a1d942d085a30e4230545dd89dd02661b745ff858d0ab6113c77146dd8cfa2fc43b285a10dba20045dd8981179e0c8c3128c0b0e1a15a460e875509a241345a888750782308c30d86010d4a1a3c31c47658ad230743318c2b094a1d542ee8831101e189460587651776156c82984d117fd1d962b48c1d0cc630ac25287550bba20cc39b8831101e1ee43128c0b0e2219cc5dd824720a61aac37e871f06de41c23aac6250dc2302a375d12d056119f6375867c8dbb26045e787210f6e1b7233ec7550cfa292a3aac75506c22f3a3aac569183a18946058c150b46135411b837d130217445dd80c3038a151c8298917101e292c41890868e4f1c144c0857b208d1836301860d0e4d1b763128c0b06de1b72312c62517fe3ccca248cf517762aec6118c270e16180c3b286ab0e3e0df43aa8bcf0f6e0d8441d8a4b0996189a3b2cbbb1e6618945ff91ad17e2198c61585690ece30723b0ccf50e3a27ec5ba91fe8c4b18943b08a4b0eca19f62ce867c8ecb198c6158569183a2fc479987650e3a1aac5dd8767848e21ac4248f33289233d46118c270cce2aea3b2cbf11e6615a460e8663185612942d085dd106220cc3dc8737048e1aac38f836f06fa2eec5e78abb19ea309c3b1c70b29611d860bd8569183a198c6158949129a186c533837d13021c7ca7b85a10b8a173435594ad182a0e740e685e1105e20cc40087372a522ffc3b08bf11e66091a3b0c5990cf91d7612792c30c2e18ea3aac36f06fa52c45e7473386221a7434694fe8cc715a460e861b061a1a8451d8c0b0dc2198c40f81cd0e664f4c0ec87550bc220c44078feb1776504460a4755929225342d0890b0e451cce3318a4b285215a430d8663103e073451d8c0b0dc230742f08831101e2eec4f3905317fe13549cd8c148cc7198c2b4861b0d421ccc7f58c148e8b17248e847339476302c37085690c3630742d187330bba25d424f81cd040e487c38d86850a3e2aec1f78c271f7608f45dd47339476302c26a8569183a1cbe2d18728884f1a84186842728dd1cae34494028e4b492499e89d705c223fa35cc6b919ea302a35cc569183a1ae42d0871d0d561cac611872517e22d444028737157619ec123472b8ad2307435c85a10e3a1b0c2d18c1524ee1cac5f08981179e0d84525859112c6186a395c389113e0d6c4c68bce8d7313442b48c1d0a921ae4611927717e212942ee87299062203c8298bba8d7313442b48c1d0a922aec5dd867b20a6203440793b3246220c45f883c10bba) (ReplayFast.packedGroup 6 0x5c0b34d7b802e46426bcc01720b50fce00b83f29aef005c860492b802e24aa007c017001d017600b805c96ff005c5bf488d802e22326bac01729b119fe00b867e9ae7005ca75494b802e252a615c01729c1309e00b94169847005c9774c1d802e52b260ac0172931302e00b94a29217005c4854bff802e526a5f8c01723612f8600b945683b7005c0ed4b95802e2e525d3c017174d2f7600b93ec97a7005c9fc43cf802e0f3a5e7c017253d2de600b926e93d7005c4f549f3802e483a4e5c017241526f600b91609333005c8d7497d802e458a184c017061125ee00b902a8193005c064495f802e400a019c0170065255e00b8ffe926f214c42349259dbe3b843878ec49237005c9da47a7a0421e9a472c5c511c923b63018709252123a630290c691cb137c39083812816249409b86f10a7d23868f1858491bf246c12348d5878a48c4464c82f10d22d62463c2190cee3e421f0c08f23d6067c20e83e0917f10944bd456581fe437a152c425078a134c15286730e22150487a88050ffe215c40a93b1289a1592152c3c5084a0a94a26897a917300b45bc445188a24f223dfc16906a91d462c585fa8dcf4acc93345bba79a091a28cc5b90bf50f4600b88e11b2a09ec4904271a9120682096c1b9030a079a080c3d10f7d02fe1a68174815f010414881f700f61d44138405b872a4a8a02cc0e72159015e075913c804703d409c4021a8be04e200bc059002e154c2dd4017815e01640108017017e04740f1812d13e614640968059015e005c01080bf023a501c02d81010b26231c0f185ff0dce1acc2d0840d25d64c8492084cf028e008c47288ed1192235447588e88047016400b8021015e02fc08e81e3118e096401180570c9639e228cc68900b504b602d8689015e231c02c8017004202fc08e81e326b204b435985a10202164c2ff805b0d1e103499084cf0a3222e445f88e52686237c18f870d0c0620442904519918e016405780170042255c05f811d03c64d6401190ee817f01640808593118e14344ab805b015e02fc34492f9081a17fc1c9862e8203016c46380590042005c091810126ae04b42a28689126d04b602c930912bd040600b80af0042048c46380590046015ca39810103c645a46ff89992685016e463871080b304b42d094af0a31008e00b8023045a0164a24851880b3008c00b8227045a25f44de89cb00b2268c2c9934d22d2016c47288c70d1e04047e3405b937a164c0118017045a089c4d19169269a272c02d8059118e1a3c7318e330c9239ca4e5c541139604b42d092830a31272e01080170046089c11689bd1346164c08e897d26ae272c2a2944912bd2efe1d183c6820302bc02b8101072e51ca5acc989289a091a590c25d1d6126f600b8023137a089a4ccc059133209641318e2a937b005c0118fde9333016470d825d1c3d256671582591c3d24de4e589bd12b202bc02c80570042005c0998ead26ae27cc0f1811c8f07167c38c40c18a8a4132057c95701821c3c057460d8b1a48ba057c937015d02f634b8e48815f18343c18957017e02f412e8999270e02ba306c60d0f0602fc05e805926b23d449b8935a8c1b1e0c05f80bd0c1a24dc9b8899904ba098c94449c5829a051c6fb49378046005c116868f018118360608023126e18345ac4937815e1e0c02c8699829e09ca306c68f240502be05780c1017e36ec88f868d22ba2c842ca93f0815f03043c1860d017a02bc02c893703de07544e28b590d3209cc3488dba938b183449b81d5017a02bc0f7878300ae51cc9ac869904b23c7a4ccc78300b226640a38f6704b23e524ccc05900ae105e74b82591d4d0c4e6ed814706e50306011801701821e0c02c80af017e0c4c1138f46818303043c180bf082e02f49b88999138a1a6402b8b59118e51ca34cc0210d3249e24e2c059135b548479082591e5d030606086a1280e030420b86a12992266405f8783017a4dc40108017023e45a47ee49998c1a075449b80c10aba26b220bc0c10d42461420b40c18f0602fc057805906323d1c060933a882f1e0c30680bd015e016449b81ef03aa2712060c0af0182016c463841708324b8c4cc4bbb8abe10ca5c4c55f02b52df604a819896eb1a948eb4b6f82663a2a5acc0571b3926b602d93ae934f1ab422741f5811e07d24d1c6a5280d26661eb84cc932f1404a2846998d3214624abc715118f15542ae851890531a44389460d8c1a26b44638829126d231e46385d30a31231e3068a3b1359183630688c6923b1ab4369460d8c1a04b42ae891d132e16ee2dd9282923b1834096855d127a268c98489a7017e1b24057831916b216e44cc84d5123a180c2b6883921fa255a5acc12d0aba24f402c8017004608b47578f6904ba3d4a306c0bf0d92168438e80c10d8e1684a5793090a31182e305860c9697180c33a862690531314348855d10512c862c995269577077c7ad4a35946a0dac5a64a858e0e0d3ca624a6f86fa4fd49f447d38e061c1433692fd1eb10b6e16d87d294cf560c531c9dd0e41292e1eb8ffc94030ce412c832c93ef0414a1249f18ae250e436a49e18b3614324ebd15f09fa1ae24e8c61703fa18ea1f9c3f329321c7a4e6c441103926be9dc950a8307380ca8d818302fa369a4c8c35d16c10a261448dc6931b019c0368dac80271764009497f890a0fc2349c6930f39)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec49a450bb8c06194285cc3c5256a081272fce5f02820dd2768c1451da10dce0a08372a16310342ff50af8c06193c534d24d0c5110de00f803100ea250c21b4a29945229a268bc62d24a20f1468b50ad87fa104a853cf4108253a3e40092c48a7f14e4204853e9ccf3d9412c93528fbf1f7c730c149028a380272fce671cc2397a436c86d073936a67008eb10292097474783971d81060e0c182591b51428616a8316a1373e8c0a38ea89fdb55b489080cd1bd136667498ea505223662322c6450c8e19247f646459f3a19147d4424d849a42e41ce4ebf9d7e3e541318f50817b421412e80bca10b38cc0a08eaca10702cc06181e8a0ff0a74a17506583d2030c18b497792ee3bda831c039006e000a827c48d0bf52e968658ba48a172774a5d872089232b140998b0288e303a4266446f8922091a1e9c6750c06217a111d08508de0f7c2cc86a307a611c4025850b0446024405a80e50876413a826c4d9209a0ebc2c3505f887e11146f6435988f20d6282dd483187d14662c585188df31be427a50578d421d821f0d07721ea04241f042b780e601bc15b4a6d97b20dac5364949a6f62522306c3df0c19413626c94610bad41161b18bb0a0832f5c1b48b72a07b1a341d4503586ce4e5a819c36317f140c61b58abca05b33fc2528d2e97bf08f45ef502b86d628c2663ccc7084a333a6d3c5cf1b4d28a61b3836514513d6609e925f1e724d1a5bec13d24be3ce405881bb16f9368e30490fc92af0dac54447f392ae09ec10747998f321fca0b5c02702d536361be8d8c87a3368c1e847a78b3a1e9a484c0df1211178e06685e28b6311e42d84c2783fa309a0ebc0dd03ad13f627e8f58817f070c05f498d8b22488a3d4c0e90f511d960178764869301a44c642db86920b6a27fc19309fe0482814c34d20ad408e017925886b303641ac487b858621ea3bcc0c30ef11d7606993688e4b1a0439242d385a61d721b8c2e506e100160d580048b6306ac2d84c27803a54ea003c1b1000d075e0d581d696e34fd46134a6996e20db4534501f87620f9602883e480ab022c02a501d810a4d8a4a4c94919994066600835d194d2a5e54b94048b9b1c7c2e68c14a02b0df431749f78e2e1c1c8af89f6a023264459f835f178526461b489909fbf4c745fd4b6d85322db21f0c3c107c12db65b68fdea01f0a6459d500782763ce426e9384a00b2a6c1798ae89fcb109476f4a219fca28841af8a38a0070dac5084fff86d64e627fec0f70c493fee1b58a8c9d93073c2f24481891a3b220f9c48103e53fe60e481c70e4105ae017801b184e2f4c13c816b01913efe7df85d09d5f12d435f86f29c0b1324757496992d219246d4ce051b5254747764fe786be2f2a083c327020d3f0e7e18a0706d228227e1c36b06da2a423ccc2990f312d7e5af835f06ba2cda5afcb4f06d22ea2270c02f09c24f2a59dcfc317960d7c5a3479996be1e64a3f8b3a8997121c2654fe586da0d8459c43f987f21742769ca0706d62a426c2c30d1b092dae76982b2946728cc5b54fdf969a0d7c5e84fdd81ca15d27e6c36b14153d6e35a915b23e528d651a8f5b06da29327e1c35d06d22da27decaa306d22ada7ddcab706d628627cbc0f5273d3e4606193dc9ed355a48e7871c9ec7457c08f4f618096013c0d04f5b86d228d25b5cb4906be0db45e68299149128ce1b4835d06d62dac14c8a3296db0da41ae8a3505322db231ed27928a218f27acc0fb28a13d4e5788abc90931a944244f4f818602c418b43ff87fe2af27a5cabd1e870dac50f4f418166031c266476da5721db42664df7a4be37da79ace630de932a61ae8ca89e67093ca2d93c29e470f3c20a4f138166024a782d5690dd93bd6883804b1de34a4c2354edd95720dac50d4ed38aea0ad23c1c69d0f0518ee3818ef50c753b1682c915e97c3007cab443cd879a2f82115c031003e08aa2e3c4df0b8d05de0bb80f70b0d3abe18886f4952b3abc1ae836915293abe554835f15213a5654f8ab29d2313643834e63896a1324064499993321bb2729c1451d8d387ea7385069c271c5c3774d7f92be35fc0644e0989362dfa362c6c50d860322701c59b1b5537e6160805e9bef03d47044df1811e16740ce43e18b3a0f82338c671286d379e1be89811b02408c0e2881f27c115ae2b5938e8677174419d4de58cfa0a624bec37d27ea19942e0837d0ef203240f285ff073a1de44be4de3907221442774ddf8b3240826edd4e30c493726a6d82b49b8f06ec09e4dbb809a0c6a6d9c88b0e3d36b68e0837d27ea367c0ce816118391efe0ef81d92046222c3df4da78b9a03226cfc37d055a0a9c8e0818706a9366e0ef81d9072643dca5480c89b2f192c78f81471cf13656247846a9b270e544384d919dc63b5c21f8ede9b1f363c6c88441087e37926c8cfe5088a379a6c7cde91fde110c7f34d8d91ee3052138c271033d362e39093f30e3d076e2df85c106fe076a332c6650e39362645b93649b0f024423543f3aa020fca6c2c37d27ea0e749e981d91b07242c38f4d8186fa4f7c4c04d7f83ca17fa48dc6b3123617044be49d78b72260248dc5971235005e00b89d68a17005c285488b802e222a6bec017293d250e00b89429243005c4904a6f802e29ba332c0170cc91ae600b86b890e3005c4384225802e0892424c01710910e2e00b838a82cf) (ReplayFast.packedGroup 6 0x196c4d4947b252520ae0748fa11f4a11e4065806723623aa40da88370ebe1fd441584a9087a11142208f9b1f3e405c2af85ad0a2a46de2008fa2a36303a47d08fa508f2032c05a80b3015a46c4792955d1f1a00dc8da8f9f076a46dc4448eff237a018c7e08747088a1ff47cd91bf8fca100c7d351bd815a3f6407e925f0a5a14cc7d186b92373053471651b7806e03a47d080cb0e7a1fd403184a90f4211142018f9aa36b00dc7c6806701d23e8423c80cb016611044ba84a91f820a1c14687f51fb23e24444805f252e3bfc1a68f98a363019c0748fa11f4a11e400291b0a3670a1c14b828d1e92489c7c451b181d23e8406587f5095211147cd8401235f053c7d151a9a4523e22074c0e9234f02c48ce4f978a5e05242958f971c590fc6792852f029238b4011850f0a5a0fc47ce51a580fe01f4146817b25523e228d1c0231c594676792852f029242a4716519b8e3a46dc38f456b85e2085c2b54921924251640195199818a172c4ff42f585ea17144ff51978d1e522a8c8ca11021e2aba8c7ce2904b238d28c6c35d157936ce107892096f32de46d946f98c56201c37c448b90860c7c24549b9937208a27edcfb704ba3f6a8c2c4171d7d3fa62fc87171fd21b8c3884fe98d22461270ec55d0cc90a561d2844305fa0a5403e4877a956157450184b920b90dce1b988771c391ac600e94cc8143524c050464d8d6210aa1f8d1ab07e23fa43268f9aa313077c0644f619ec2089a13dc27b05312fc65f88169157516d62a985b4a30f08dc35282dd2307260c8bec4010e490b761be86a50e3e260431788fb01660b741ce82b5076617aa8bbc6fb0ad93eb6383902f020624aa7c7cfad04d209847c7517181c215d230ac6f1245a1a3430a92a7082945be296813aa2d72e1c9d18bfa9e0b071c0114dc186ba2ab24fac299050113be7828414896308a434e940705070a64141444d8b7212c203bc605078a08146e086730422081ca1e878b0f0a127c355826d00ee13bc4fa844c8ea3155c05d45b58b6a1d428b4cf4d26f2268280dc445203609221c3c0b301620e1a7a6c475087e220a4fcc8b9205d0b8e8ca82e2882f105c4fc826304ba3d328b2c1bd037e1c82236c14d08da458e0a38df49b3b3674a3943b7876e3da228bc5450a8e2c1a20bc9f90a2e105a34cc6991d7d38ee71d81411d6d45869fe8f46863317b40618318a28b3f1c88fc14d017942b69fe938d0561423e565813316250c660738318a07b0b5438f4ef585be278c38f4ac1958204cc57545df8bbe09a43ef4e89847a04cc6fa4e159c2a05047444c279f3a120c7d249ff93fe1c7240dc1ed0a110b4e2388412849f1a74169881b184e093a2f8c4bb24ee0f5c81e85f1241a3bd44464b838c122e0a74ac1bb123538e641789889c1338248a28aa49c13085c10d8abc953f3a5454f82171685253e959879e90ef000c43b82971c71246e0109059027112f641e84f4896f03ac06484b7062d059605a84bd2159023604683d902c90f361e6894a90b3423c42c80ba885f172421748a782ce4e92260c37d251e47a44c08e090e3d0fa62e483e88963229c4a784c1096235d20edc1db060a246a28cc031230d076e0f188a70d66439428c91c103b526e68ca948692e30c344ef469b897216541ea869b0aae26e44b885ff077642642354a2da23e0dac516911ea2b321143335157805e05ca8a8c23d184113d61e284f4a29b0c7c852504da482303a6d6cb4106da290204fcb67013d199e33b866692fb1634826410189b604023dfc49b0f7d19c611b897c8927124c3384b958e2e36b2265c2cf0995037606e959296db1afc5ca4a3596da28d248dc8a71235016e16a805a9bb716346ed9232a2970dac8a4c35d1419451e1ae8ad4a28b08645a65141878a18b289fc369153544f6a9f836d1461235e19488d6a27700741285139941e0dac556497581a625d2827d04f0bfd05be2c6816f20992886352887f90fe28823cace2904c6392a3bfc77f06ba1e52858c40f216144d614c8b5ea25f134ca0747558eaa0a025a2cb3d06be2f0204fc09f168944ae2e28980a24b1a94a2a512386d6294a88fcb4306da290a341c6832859447688e8ab494b30dac52c4a8f86d62a3a88ec36b142d3ffe88e8a44921f3ffc487511d86da0dac5a25113838a0322717ce2f04b23882888c0b1287d443645c908ca20f163c8da461d85e23d9a015c02900561872274c027005613a20e5c6bd0d0e072a881c0b127dd378e6f18ef6a1e71a1c37942e385c65092878d3fd1d5919a69c6839c8c1b1c3430643f98ec63e4c33341cb8e3a50ac38f866903960fe2498c6ad084a24c2877d2bf22fd43b61bf94a8a1cf0c8c97a50e3884a2452870c23d19652a1e56584a5158524de5438a7909aa29ea48ac915126e15c286dc4d327550ef62688543077943664ee813d0376207a86bc305072e257c2ff50d3894a3eda543c4d309a22a1a865c7ff0f6a0ce2408c23d133d18364089434844718341114ea5847a04cc7524f219e4205147514e1392160c2470945bb8b7654aa82ed3e3083505de0bb8435286e0314922858289c7138c82e4fcf900a10947e750c1a38643023adc75b04621c7a863c1bd0e41431630190b8a183437c39050bf82ea383e0e194ee82c7172c0b142cd85160b3405a90ac8bbf177c70781411cfd387643b8e1ca17b)) (q (ReplayFast.packedGroup 6 0x17bc88181590abe10da289c8b72135110600287030e0a02cc143828d088110de4d08f9e804710dc7cd80e91f4211647ce85130a563e8c4a280231ba1144e28784371f3603a47d084591f3a1e6c3ed874b007a0e8c17780050e0a02d405880b3015a14ec29789f3179e37447ec84450b5d11662948535213511065428f88886f10dc7d1852b1d5200140a08e2d01f2265a21bc541029e426c0a68f2507e345d471643a7835e06cc77f88b71d51092601b8f8d00ce001406591210f423f641009268804703847928437235d00161248fa3000a3744070814f1e4900161248fa3000a03a47d080b1074e3e6c84d814d128a38b47ce853500450e9e1f880ad016a001405983a71e4a2f3c1248fa301d23e84058909b029a38b401180f50a620ec435c856887e300140748fa1087a11021d3d1af049311646e880e91f420ba47ce8477000a02d405980ad0a263c945e78f8d0a4a0fc42b483a7042202b405a80b31e4a2f3c7c680e91f4211dc1f88673006e032c1d185af0e9a1d4c86887d50ffa1e6c12483c91b8a12ac38490bb249a240a2d7c0ad016a02cc5e78f8d0bde00dc065881d00fa0a1c146817b1f1207aca0c92968ad33e347a483b521f227f2292c43d000a11646e880e91f4211062208f9f088a41d47cd4513839a10a222cc00501c210a221bc52b0a4910a67cb8f2485d31024389400581d23e8405a80b101663e9423c80050bb217547928fa313e6039c6e88f8d017e3e74174840907e303a47d080cb1f4e4124368912685d3001405f8f9d016202cc05a80e91f423e942ec8f2513e637442ea8fa3088a10047cd40bf816202cc05a80e91f423e942ec8f2513e6374405f8f9f07e202c405980b501d23e842ec8f2513e637440738f8d236602c405980b501d23e842ec8f2513e6374401b80e71f1a17547d18479019620743a6875321a21d043fe90490f1212ac17491150b521e6c1d3c40f1f3502fe0748fa10bb23c940738f8d016202cc05a89f31ba211e41d38441017e27343a6874921a21f3c44985a3085102fe05991b2800b03a47d08fa508f202fc7ce80051ba203f479280e71f1a00dc0068f9f088246d44ba82e71f81003601b80e71f1a00340748fa108f2032c21b84a91f821fdc7ec874b103a0a1c14691a8886f03a47d080b507e310f422293db1f35037621e844501b903f600680e91f4211e406580870ff212a421e8441088a3e7c06ecf9b075e228a043c1cd01d23e8405890d1029e14bc0a48fa31c5a03d4011850f0f36004e4cb8f9a801b03a47d0847901963ea40068f8d01ce3c940438f9f074e110425480130ff21fdc06e87e70c99021e7d4800d1f1a039c79280e91f4202c404380fd11021fd441085b10a5e052428791a281fb00347c680e71e4a06ac0748fa108f2032c05a86af20363e6c06e87f9104a12a42d7843d0abe4c4206ec0b121a225fcaaf850f1d5205248d140879e4a06ac7d4806701d23e8423c80cb016203743ac86cb21a23e9c0a78fa3081e0fc2006c06701d23e8423c80cb016a0b9416189090ff21fdc3fa87410e9620dc02f8889076a06d47cc8eff236a3aa401b8f9f01fa469421e844524be3e6ca7a902f1255001605f8f9d1f4a03a47d080e301c23e3479280051f3e01b40068fa905861b3c06e400d9f3e0e9c0708f2501c63e340748fa11f4a1aac043800d1f35021e23c803d1e9a10fc7e087f90fee004c13482630faa1f9c15e83c91bc61e72006cf9f074e01b40708f250356038c7c680e91f4211e4065800d1f120af443580dd21a21b441f58fa70a26021a006cf9f01c603a47d080b3001a0ed41519226876b3f643cb8f48801b03a47d08479019602d4059873d0e8e1f643fe9131095a190c36486c6800b038c7c680e91f4211e406580050e7a1d1c3ec87fd001a12a448483a1087a228c7d4400581c63e340748fa108f2032c05a80050952242421e83b51f51021e2078fa2801b03a47d080e31f1a24247d48479019612a421e89a9095a1b240708f25035602d44378643264e3e243e188270b5e157ca338706800b038479280e91f4211e406587f90fea43440438005111200342978eff07d6143c92f408781c63e3405a82c31f52021c1dac435135210da043c0e31f1a0af47c482c31f5203a40438fa0817f03a47d08fa508f246c405f8f9f076a15a46e880e31f1a0b0c15e90171f523e243fc88a30e82021e043845924523e6c7ec80a68ad33e948d880bf1f3e03a47d0847912721d4c3fe90170ad124e67d291b1017e3e7c0748fa108f224e42b4cf8d01ce3c942b481491c5924e61da82c3202e3ea43fc88a30e8210f43c482e7103915a679280b10ad102fe0748fa108f202c48de87f90fee1d043ea87e70e9602fc7c680e301ce37447928441127238b42b4c14f0a5e3e8c2968022817f03a47d082c105860af47cc8f890ad2374405f8f9b0806412205fc9a113da157c2b0817b017e3bfa824c7a10f1115a67c480e91f4246fc7d385691e920a8c82451bf81d23e8433984031f3600f421f80a7074a1e741e482631bc546f60748fa1019612a4220843f1ba23e6c07191bf1f1946c60748fa11f4a11e44158dd101c603847c691b10fca405c7d38f9f08063d347cd51b19e4a03a47d0847901961fd4444814f0a5e3bfc9308fa2a02f03a47d080cb095210f480b80e91f4224243f28fa91f4e) (q (ReplayFast.packedGroup 6 0x17a01ec00d1e4a016c7cc8011088a034c0338005007a05ec4f687490ea61ff425586c9062e0aec02fc3a7106d00f60068f2500b63e64008844501a6019c002939d007a1fdc3fa87fd0fce1d2c4f6807f010e0c5c15d82d105ae20dc02f8f891f5206cc0d78fa50d263aa477f87bd1f3d021e0ee801101a6019c24f8309010e3ea4167883700be06cc0d78fa51d523bfc2db9262810f2ffc1fd85f31fd101fe0068f2500b63e640339143293a068c0dd8f4f1dfe1d7c84d8181059e38b47d484ff07f500f644184ab0ba61b2483240339f3201c4039807527ea3bfc7c4846b068a25ba011cdd11f1a00cc3ea8f8d1ba2008c019c4450e9a1fe440e89fd1b8a0a1c1468f4923523ea2011cf8d088a010c1e08067001a3c9486887410f1241248fb8fd904c6008c716804f006600f47ce807f26de14cc296932080ff102484d403d9c5a003479283a308ee0fb45df879b07921c24275850f0c06047c9b7924b030a3aa44238eff035a21ec85d40339c5a03bc07a80f71d52426c77f81ad10f610247ce83a308ee0fb43cd83c90e12182c53490ba80470034792814d02823e8c754802308123e72011c3a30f360f24287861f27162412008c47b08f23ea45ff8fa4801b07340a4814f0a5e38b47d180f522de00440e6814f1f4610a47d281491c5a14bc07a80d51f3a00cc77f8023001a048427585010bae3e6c01e83a3023a07b40248dd102fe0a5422584451f3e10f41808fa0801b071c0bd80c31f4a06ac07a80d502763e6477f8c270a1e149c00692bf2add008e01981cd029e3e8c21481491c5a14bc07a8139004637442a693d480473bfc6138f9d1f4a06ac06a817f006e03d409c850f00d200144cb8f9b23560a543ed90d100463e7a019c1cd116e14ba011c74b0eb227b415d8d771f41004e033827d29b60a1c7d4807b059e1cd2008c0111ba207340a78fa308523e940d581491c5a14bc07a80d5233a43ec45b8f3922de030c77f850f1f3a309c0bf80131dfe3e6401b80671f4a001414a91ab1f3e1f6c868874b297a1d6403d8f8905820b3c1438f8d1f520c1c18b40118e0607340a78fa308523e940d581491c5a14bc07a80d5009246740e381c11dfe3ce48b780110a9a3d8a008cc271f3a143c0348f9901860124037817b001a082c01983a107d643443ac82c11f1a0a7c13f400d9f3a3e2479894bd00224d9a002d1a700463e9400280b5016202cc4f980e71ba23e340558e2d001a1dd403f8287051a11047c48eff0362082c13e818101e2464a03fc00d0e9a02c405980b513e6374401b808701d23e8406591e5139a01fc7cd8f9f087a4c42006c0ab1c5a02c405980b513e637440118fa5000a43440a0814d1d523e8c07f89050a26143c7ce80bf11260032055c0b1016602d44f98dd1006e039c04380231f4a001438280e91f4202b407c82c91dfe06c405580dd04021ae41d080fd1faa08b4113861f0c6a0a1c7cd844523ca1f5c1e440fd800a02c405980b513e63744033803701ce3e340748fa100463e9423c8fed05820af47cc82db1f11037605880b3016a27cc6e88067006e039c7c680e91f42008c7d2847901963f647a487891fda0a5c39f82c30e963ea44e6807f01ba3e7a055c0e71f1a02c405980b513e637440748fa1009e01447ec8f491f361e2414b90f923c9021e01180050e0a03a47d0855f0156021c77f85830e2e163c07e8dd102fe06047928e2d01ce3e34081804f00a23f647a482b91f360a5c2228a98820700142af80ab010e3bfc07e8dd1030238b407c80230bae467a07ec023000a157c04385d71dfe02ac0bd80e11e4a05f471680f90249021e05880871ba203848ce4087800a02ac0bd834b1f32040c0588171069e1f747c480231f4a06dc0748fa108f2032c07e8f8d01ce3c942ec882b297a021c7ce40fd800a02ac0bd8103016205c41a78f8900d60d2c7cc87dd00463e940db82e5051a03a47d080231f4a11e400287030e0a032c01b956d0fd644547ec8f9f088a3eb47cd40ab81d23e840118fa508f2001406584371ba2019c07e8f2501ce3e3401b82490baa02fc7d18f9d036a144c75480ab298e3bfc220852500f63e646fc8748815700dc03387750eee1d043a780ab0f120b9c03d4525800a0d2c0c281411c59144e07f852d120906d601180bf1f3a3e940748fa10baa3e8c0d881b51dfe4984754424981fa3c9407384371ba2008c7d28249014a20ac8da8f9d001b00347cf4249819603a47d080231f4a11e421b8dd101fa3c940738f8d0a52144c7cd80050b5a143c2928ea90f963e6416082488a5300dc4128823104e1d043a587fb0f1201ec17884ac8a4b008c7d2851d0a2a46dc7ce4513888a45e44f640fd80463e940748fa10bb2073421b8dd1000a02c4297814f01fe04e47d1852d01fa3e7221bc005016210dc07f8136886f03842974023886e008c00287030162008429744378046001438180b1086e3e6c010909b081e1c4a21bc4371dfe02c405980b513e637440748fa1088a019c0568bcf1f1a008c002870300423aa484d8141035a17bc716887b1f521c6c7cc82c10a260a1c14b828d1e923e2414190428a2703a47d0844500ce21ec7d4800501621c0c0108ea9006e20743ae87eb0e9a3e747cf87412526196c8244437816202cc05a89f31ba203a47d08445015a2f3c7c68023088220743a485130f9e) (ReplayFast.packedGroup 6 0xa5c7c484b11e9100ce0038fa109763e6c7ce8fa702f600446e88037019a3ea4a9c87db0fc61d2c3a3807d00f61e24221828729a23e7c30a822b254d008e0038fa108163e6c2028f9d074610447d3842302f6003479285f7002237440668067000a00cc82487891f1a534418c805b004609d40ec8f991dfe1f7400781851f5238b412f8141036e00fc75440338022374401b80cd000e3e84002873d0e7e1f643a5926500fa3ea421e848f0999008e2118f9d002237440668067000e3e840068f250632016c0ec8f99001e06bc7d48645059e2532009c121023a03ec2824011801a3c9400881911c5a0504754814d1f46001c7d0952f2b0606ec0378013001e0e543914013800e3e840068f2500220644716814d1f4610147ce840b1f360e8c2088fa702823aa4ac18c27030e3bfc02381bb007201a4078806f1f1a3f5406b926b224227bc15d8c0b0c8900460038fa1001a3c94002801103d217dc7d1909b029a00cc7164011800e3e8422f8f9b001a3c940d181b9037e06f40dd8eff1f4a3e647548069028238b48ec82c51f1a10f422980d705823e7c1d2847f0eae0bf2003c0110026001c0068f25000a008c0f485f30b2a3e8c14591b88047004c003800d1e4a06f40dd805f1d5207ac0a0839923b238b2008c01300223e7423b8007001a3c94002803d0ba6017c0f38023013a01640028013001a3c9401e805f03ce008c04e80a50712001c1438719232a0ab47c68fd9222e0ed202fc00d1e4a06ec75480132136050471685570241008e01e85d3002600447ce8477000e003479281dd01b2008c02cd099012e4e9c716843d003601340a084a91f363aa43fc83a30272434428783ea8047001c06c838900223e7423b91950e323d2415382ad004500f60068f25000a004c0f481bb1d52001c0a08e2d058a408484c401380223e7423b8007001a3c94002817b0322061c0ca8e2d1dfe03c406c8141029a3aa47d181bb002607bc023803d1f360e8cac18fa500b23e6402f958107d5017e03487db21a21dcc3ac958b02b60aec7d4856113e612547cf4059832a06ec01c8719140a04f4287852705de3f547ec804b0c6646541174047836200feac18fa4807b0e2406c8719009a00148a984671e924b0418d82a700473e347ec94b91f11004e003800d1e4a0644716814d1f4603640c38eff032a00447ce8477000a17bc7d287190362004c7cd804d22a6119c18d8095076a3e34153874110d63e22009c007001a3c940c38eff032238b40a68fa30bde3e940d885d302823aa40dd8039002203c40348f9d0026008c7cf856122d1008e0068f25000e065438c80d9032238b40c38eff01e205ec0088f9d08ee117423182e31f123f64798805b1f31004e1d180d908ee018c8908fc124d61d1c15d843f13de1ff44f98f9f095a12543578fa88023001c24f800d1e4a00440098e2d058a42643538023006701248824023a136116c84c804903220b1484f9024802705341748fa28023001c0068f25002238b40a691b6802325ac162400780463e6c009909b0802008c7cd80132136103c6e8800d1e4a001c0dc8eff037e3e940098ea900463e6c84d81411c5a140407981bd1f3200cc05b801101a6019c7d3803d024205ec0c981d91e620fec02c8f88800f004c003909a807b3ea432286cb0995001e0118f9b0066004c7548dd101a600347928005028238b4028805b1f3200f40f385ed025a05ec0c985ef1dfe1c647d280f308f2001c7988f9f1f120ebc16882a117a60a0201ec00d1e4a008c7cd803300263aa40a08e2d00b61404028803d1b62049a01ec033001a3c940098ea9000a008c7cd81411c5a016c7cc81b31ba2034c0f4817b030a496c77f80f3007a3e9423c8f311f120b4415089f4807b034c033800508023e7423b8f311f120b4444581671f523e7c167873524fd004e0068f251b8e003479281bb215238b4009852d0079004e6e8800d1e4a06ec8548e2d007e22dc77f8181006604dc01380110a1e034c7ce801304763e7a009c00d1e4a06ec8548e2d007e22dc77f8181026e03bc017801b005a00140238f99035e3cc47c482d117a6004a023c1bb026e009c16a88a713d500f60a68fa28067008c7cd8dd1001a3c947c68037007a05ec0238fa321360534716936f00fe017c7d38fd50da200ca03fc50f20460eb47cf823b1f39017e0068f25007a008c7cd80471f460534716909b26de143c07a817b1ba200dc2018f9d04763e7c27e80750a6e1ae42b4843d20e9011e01e817b1ba200dc7c680471e923f648b690f922a9011e01e817b1ba2008c7cd80371f1a034c029840f20921cfc3a585e300f63e241439100807b008c7cd8f8d007a1b44023403d80463e6c01e80479f4e103c7d1909b029a40fc716403d8ce63e340118f9b1ba2019c24f800d1e4a0014a11803722aa00cc3a3911908021ff461387e50ba607a40d181bd1fda0b047cc4033893e00347928fa3213610640a683591c5a3e9422c936e8047374422283c1093e00347928023007a016c019403d801a3c94008844501a6019c02d8f99007a0a1c8f287530e961ff444184ab0ba61b2418c80472286068c0dd90ff1d52426c3ee8141054238b427f8718808f0034792828723ca1d247cc801103b2307402f87dd059e0a847d4871924b62ffc24a81891c5a3e947cf80471dfd017e7cc80d300ce)))) (q (q (ReplayFast.packedGroup 6 0x216c5f5851b00b90a360a08ee484eb09d43958c1a8117200440b808a8517097c13a8c1b1276415a13ace0704e909fe9eb8c1884fb413402e427584ea306413cc68f280509d6301928517b6097c2a085550ab6301402e865517d6404c81a425f9ffe0a6404f4249a7a60e740df86c4845f0f04115c55b2481089e33d8ab4841715c460d41ef9fd611440b4898d08c60d520f3c66b0aa1070676081411c9506e64838f930ec506de5e48c3703722b740db8cb927ae512402e8cab03821c34268813313b632ec04f880d0d4a148c1f38724836f2f240db8adc83732b745e481b9197206de65e81b7197e30dc10c921b03ce210c02e87b326d906e69eb81b883cf422c01141bd8cf6086431692d9065906e602e94490a8a32aa0dbc1bd15ba2f2451d81b9211632ac65e8cb900ba06dc10c811709a212f464c41bd95ba32ec51d922b195601742688c371792231c0de8cb8838f39443878e6c838351240decc37047a1c2c1908cab02660ce43db89db27ae0172011d22b037a32fc61b8cbb0e16180c56e823d0ab62f2419082190382299486a81290266166c2678cab0a0a008c29d41c1864215b419c87b5107106f665d8cbf0cea4f5c65c41b7979206dc7e5830d16cd06e6835869d22fa4eea0dbc363192506d635a9407112243920d9c4d90b1a161c22b897c836348fc2ac8ffc83470dcc54d418b92a216e42c58e1c8303398c879417da7fe50d20b8c4972501059e24084cc82c71c541c9872082b7199c92688b482872474a1c85708273371c4ee839c825b355c6a384251a0d049e096868d098a1a742ae8126826f373412c8dd4825b1a7434587110bce1c62093cfe90dd904961bd839c823f07fc07e4103a9a62a9c549821b159903f613f929b207503ee480879e81f3164c38c8c150b7e12cc46d40f58222043c5d740f39d46098c76040ef977a08f455e40eb8b8a1c82074c27906f20d52073c13701fe138a06ec23d0009034e309917d0c7102fe83d89888157152446a40978ab654da02ad3eb00a9022e26983e080bb2c1c6788b8518be022c02e8d3128e202ac697867717f2086405f830d0d42025c34894fd1ea902fe5838c5f17f2017469880ab1a5e180c0458d350ada0d7441c8c9f108a0df496f866681572fe46788b850d4a34cc05594491a3502ae02e8d310c12317c18f870b28e204cc19c87b710ea0dac26a8a7d1fd6349202ec0ab1a6a317c5fc831f19e22e1458386892186346c386805d24ee4cc46978d250cf6086426a88e91a65017669980ab1a6a317c34490c31a3604cc3868b0717f20c7c6788b8521ba02fc38b86a51a5e19ec10c8605243620e4421835d0e621ecc64f84d526ba3494084805d02d226341718ea2817f02ac69a8cfd21ba317c34490c31a3604cc3888b071fd634942128a67282a3b8433d91831a5d02ae6788b85138e415a052ced11e75025e04b839d17f20d741be8c9e812f2c1c62f94712712001404b870f0aaa346c6e38133013b3ac41348ea6812f2c1c9c48cf1170a025c697944912c61a3c6e391450326048204bcb0718be51c49c4800517f20e4c698861f0c064e2c8b39279228a1a4469a856d0e3e20e43559158811740cc668405f8d5a0bdc4f8405d916e52eca22858280b31d8477a40579562085c5a040478b3a011c38c4055862e30548674047808e113433184e709b21674972805f21da0fa402a90b7003a015c02e839d00b2021460a405d83be07646114059824621b202bc05500be0fa4876859d008e1364353869f089a198c9728f4f1b26015c3c689cb00b24d8a02ac05f07d243b42ce804709b21a9c34f844d0cc64b9402e917b04521d6c3828701041e424c4a18055010e3d3c6c9800f00b2272a043c6891e8d017e2ce804709b21a9c34f844d0cc64b9402e917b04521d6c27384df0e0a1c0477a9199041e04e44a1808b00be415476682ed1afa364c7a3870f1d7e28d404f83130285017e2bd857f0e3a36544ff405d8d4e11343318a9480b3062c2bf846a808f011c82a80850b3a10bc34f805901d611ac2be89ff0e420e442bc405b9d32051478a4059808e077c04281630b3a02cca488ba701d9011e02e859d2922058c217844d0d3e1a9c8bd8c15019252a402d871f05ea1aac17088fb1afa0e7474a805900fa011c04386730e1e141402f4087808e1c3c75f405f8a821c448c2807f00be26bc10b81431c1101fe68e85491a9501f6ab4832928b9017e2af843d00be01f43028ef712ee20e4422807f1bc62e94333864f0e1231ca03fc3e7082e13ca03ecd5b0a8e35b202fc05f089e01f41b4814280fb31fc5cf856b1ad5017e2ce8ef712ee20ec20e88690b0e061c96d846a80b7016c02ed2210cc5016e3538a9480b345ec8098228808f3d1c261804704d2098c7c240479fc2099c7b6403f873e42841cd403d8b9a1c7201cc19910fd00ce6218ced0ae233ba011c40321850046670867719bd003624d80c8800f06fc0f44005801a3c94002909b1f4605341f84005802237440668067000e3e840068f25000a17dc01181e92232068c0de81bb1f4a3e647548411080a102c7d38f9d184e3e6c28e83a307d643443f187590e8e0b3c16087dd0f123ea47c694d10dca09d2011c0111ba200dc0038fa1001a3c940028411080a102c7d3842300461b2425a80330dca01747c68fd51f320b044e08287051a) (ReplayFast.packedGroup 6 0x460426885d30e1a04cc99989e720a630845238813047a1cec19c832305322f2a176cacd26662ada04ed06b013a143c86c830d0a8613ac176938b24f21a448a242eda0d60c3404e8ebe844730949998c868413143ca5d854309d6174c99886a72206404c2f581212316385c6ff81cf0266296a0fcc4d103f22edc1d38bec83f3150c9969333100238e462a41f18242462c73841c793d621c20d1d481089d04166d6836910f902e6a9185f0805741b40be85630c19008650184b90aba186c0da802103ca0cf2010c02b219a12e42ca83b90b7e157430d841b136a041438180210ea210f40c585d316f2068c05c846b08d2409420989f30452473c00f83a1274e525c48881f91d7e07c40e341f987be11b40f8c1f9026902e60158595097204142ae861b219a06d43a883cb07b2402435381f101724b94859862e83e3062c5ee926d067a0bb443f41a3a52607c420941058b82431c2fe402b8ea2165425c83b9036a4b8c2ae92eb140640241db88ef0b421a9c48d81050e0e00ac20983b108ce088c10492bf067a08a47ad83c8820b402435382290b2a12e41dc855d11de246c50185a125c60edc97587510316174c38084e911720eec128841308ce42f4082819f278245fc0d183c99b260f241f4c46d1d7d068e3538229087a24441b9953f07ae071c54e8545034502f61f080bd04ba4d521f0c9c501790f7e0a38dfb1bfa37cc1ef8df4838f071c7198e251cd20f7e23a888683f3053471d890d038e1a5c06f9005021a045484281f924d50f5e4ac826304ba386a1bac14706e90f260d1831315262a744f38a06876b19dc40843af905e20c4400876b249e12440a843ad957e2b648398ad6874f129418343998a16267a187c359061e05347064395829238ca1bcc4d70b650d664598e7a869f3cf40a38e84869709641338f8a868b05146cc40d981b203346df43299b7236fc21f8dbc81534f5c0548c7a864b082c19280a900ba0ca48448c7c8653314c1e2862d10861ecc3018117064f0cb437e90b88417198c10543258152155402e8c6b022e0d7496a81b7100a1e9c41f914118a502a605480770ab62b2c845821918fa19dc52c8c7f1dee20e4428835d036e379480991d71902314c0d986ad03a231d2190cf6f14790c6e1be901523821c7c059827f03d10c1e2a38cf684471a3c8ed401387be088c427804f00250bf6a09843480bf19e402f4013802614320d9c16903650bbe8c88111022e28220e3cee30282071a176c6b503c6456c0ce42e986fa1c7a16bc68f05ad06ce0d9924085cf201c37f42e3867a20a216dc42502f904d655e8f431ea64634572837d0e3e23c411b898105b604d414c84c10e060c9419382e724060b8c8eb8b951b3e077c0ec887111160ac2171c2db231a2b94478813505321304381832705ce2cbc3828b3513020b8c5808b0f261a0a94a1b93c916450b9e5ba86a524f2514431f42e387fe04d433142db85c63d4c1ff8f4b05b6166c09a837d13021c7c0f7827f1b0205840cd42e385b6380c7a542e1860a18ba16dcabd15e22c3c8188a1f07fe2af409a8b2b06fa260433181ef0b422c0459181170a9226142128b3485af4c2443b42d1a71242b207fc0ff02750b3e0d694c6857b19dc1fc42958cf211ba13fc1e30f7d09f64eb8670836b157438a41359ea63d2c0da827d026906d62ac8b0f04fe2af209acf4b11e22af413f8b0f02331c4407cc6b30d6a52ec2cb81e31b3a046408d82950e0a136415e8135033a06d407280f8857b1acc35a81e31bc2076ca4b84b723810a562cb81e32162141213fc29504fe2c6a14acf43166a13441b48aa52026268c5698b01165e0c7c38683c50c0a1514974427f9e9609f60f1859704fa066c45b85531b3909f62a58b0f0212078ca5585b50ce62c8c269930928924bac5998b2f218a2c0213ac549040a0f1489b425f8b8e22ec2e1816901d22dfa117c4d325c2523a113c20b00ed05ae00d848f061a207c0b588651b91082e1ae81b683a318247a2409da71209543c5407784be09d40458c1f061a1a847e58a3b0d222ed486c8beb180a04cc04e8c1b20d6422c069844f0a82017460c86e700ed02765da8ab504be09d40458c1f061a1a84321823d29fa0272045c08b089d06e63db81b88117097c0458c190d4a08bc55a81d1130645f438841d1983608bc0458c19044e097c105919717d601745da8915047a19e41288425181e399409081d11c6908be045868f1831082e113805d04ea022c60c8bb504be4cc46078ab509a608bc33986810416306c42386090d5a1c2c873885310ea06dca06831d04da0d42117c22700ba097c13a9331181e134c0458c19156a1a945da86c9045e260c31c8c1b0c021ab438586790e22439c8c381b6845f022c1eb8c18844f022c13f420b811630645da86810415022e5da827d01160a545f582272116306c55a86ad122a056c212822f181d0a566ef825e8117089c602829517d6301402e84d10e1a09d412f9331181e1514099808b101a14842d09013148a26041b081b68117017412f880101164bec522429580ba18142a286548417082c55a427d84ea2ed4364825f21864bcc67a8555156a19cc60d86ad0ae2245411e815b108e10741e0883b10a64944a06821104da0a5413e8beb235a45cc02e8121060a0e449c681d120f238da13ec51b084a09f214ac25f23d6)) (q (ReplayFast.packedGroup 6 0x512451d803d078201141a180f5034e462c13a86030c4e056c41c86ab0f6a211438f82bd06fa1fb451c40458e2a430c201840d007a28eca24826b0212135c8d68dab07b64f1429d8455116e23cc192814d008a3afc1cb95151b5e09647db8fb31f6a08ec6e943258e2a053475f839702923c7a135c1090ce608449c4938b04d6135c1f8921c84d704241a180f5034e462c11e890310861e44860826b05ca447a07ac0f514a6045c51b430f86ae15941aa4301812245cc04942ff874e2ec2104cc09007a082216fc209181100f6833803c846708641e2832d0f5e1ec441f86f8807b08cc67a803c837b051c0a68df282873d3c092403d807a08cc16f81430e2219cca2483df05ea06f417f81e11ac90bfea24871107be050c16f867305ea06f469b8d0f0a9208141f58d5e837b1c441ef867304320bfc6318c57022e0f1411186fd03790bfe10c871107be0bfc180935d0f5e20fc90d8d3c86033404388867302120fb402e835d194634f490d8841107620d443488c911f20df4123814b09390bfe3888673022e0c7c10c81bd26ba0f143d7883f1a290bd66458d6f1a7e086408b848b1a2d0b7e97b90131465050e67a94491842050c3d38bcd06be404c5a4414399ea1c441ef8bfd28923084614894717de0f140a1854900ee165c0f186b307da42c42de90a9029e0d3a0a1c71107be512467a8ef50ce64ecc417886902860b7c03b85970d661ad438c90e50b7a257c18286a885bf12942f29219109908ce01e823321123022119c03d04661c44339868f0d1235446ac901303b6341c6a680ab06ba347c65791d7046e0df44c08b95048b09fc38f4233807a1c4434483691721018616f8668807b419c01e80610e2219cc347812f07be0da41198b5d17162e8c11e81170c0638249ae82450f5508ce01e90670e221a3c030812f07be0da433982330d1e0da417a860917410bd61ef868f06d22e1c5ad835d16d208f418f870b0ce6091441682ff066a0ce41b7812905ea133c96f914e85ff1c2c32187b710ea134c1028b9685eb0f7c3478b870a7614e420385a10d6a2e6c331854913122e02122c31f0e161ed442290fd0672194c2678129091108ce30182190ada09d44218b550f66045c1ae8327169e1e9c5a9420585ea2392097c36900ff2e4c5ab8275171d0186833803d07121c44339868f00fe0f7c119830120260184045c21918ce1c2c18f823d0115018610c860300c2316408b925125b20c9a030c287047a0c7c38582190c06045c122935d0f1e1edc42387af00c209ac19c83350cce194c41f82c1025e121410289bb05fd0c063218d3b190e045c11e830f20260c02187c71507260b7c0a1814f1c1a43ec1ac43019a26239438f87211ac21aac2d08d7109a62e0a119c71100fe0f7c347867320ce00f41198275061e404c180430f847a190c38a82df0726050c0a7830e8603239411e831f0e160c0467f8d0b09a61c7c35589551a210c0638a83a30c860c9418081e11dea53dc38f90f71aba1b1c60e8549094a3d047ed43a3a7ea2272180c23d064a50a4180432583c21c7c02e86ab1a72182414a43018c86134c47581e11dea18bc6b38f410a92434a119c23318c2045c0f0901318f63154472854918ee3a3c464423383b60864301856d10861ecc41d8869107221141928301048e08cc37b832d022e404c62643018c0615b41ae8841100e1aac18081170a9213c437e898686030ba461842338c0642bc32886d5048e1b4c1f3823305ca127c27084130602404c2a48c4c86033afc809953680ff1c44347867320ce00f403f8c731aaa1c2c18f823d0432022e045925080ff00f41808feb074609d46a2901323ae501c682807f1a3a352c1f5c8c9022e1f821d1cc6d0432404c8eb9407064a313c0558c5a860300f4353830118da313c6428c71043215b40ed86ad11be0c92180c6a7007a09d46a98d0503b6182435682951a9509d611e831f0e16180c10c856d011720e442187b50f660ce40a0935c807b022c51d803c82871c541c983911d7e4e2c93c90df1b3900f604587110ce6078403b893d07be00f42a483eb175e2fec301856b10c6404c4728be517ee12941fd403d81161c443218ef5127a0f7c0f0814311ca00f20a1c6430e2a404c3318229113a3afc1c88055016618ba01ec08b0e22190c77a893d03c201dc339827507f2248c5d68be517da2fa411e84d30c0615ac59e81431f6e0c0435586cf007a0c2c7ca4301847a1c2c491914f21ce0c742608bc0828708f4339849f080e10342708fb31f5e0c041d18fb508fa224c3ed87e7028610aa1fcc7110ce6078403b893d04ea0fe460888d517ed0fe60f080770e2219cc4648801094a190c77a893d07f22fec30183fb9262113a1fcc077094a02ac9628bb71282042411e83951f6e3cac7a089bd02c509d65f98c01182e3094301827487e3100c9e543eb8a920faa1f6c59703c6066c45b8d9c87d730041efc85b09ae4754201837881171c443478c070ce61a446068bb10ad62d048098be7134e1a4460686030ce62ec4497815b052a0f1404580f917e90f269c5927887770dac50943b986d22a4a1d3c36b14a90e868098a9485db151c6b24223878a2e7427a420986d62a2a0f8c36b155d02762a184eb013a088c0fc82ed0412404c0f842ed83f2174c8c0933313ce2d1c52386631fcd0276176906b013a) (q (ReplayFast.packedGroup 6 0x1fe8448b1680f3045c33a860307a642e42a490db03162c4a020c02d007a2ac4563831f008201e409a908b27ae2c5c58a870b00fe2bd458c86030cea1ab4046931f078222fc5888feb03660d7456c408d899e136442e8b1110aa074203fc02d007a010e0208ab12026010a03cc041005a00f42cd8ab11d06010e1b48a9c808300b401e83bb156100f6016803d0082010a02bc3532291010e67a8a3b04d6452a020c03d005a010402b81e10e2201e41b48aa115f22ca446e81170ce60d740db8043163a134c16c868f164901e603c81e100b901e61ef871080af010401e92f70415010601e802d0ba6010433183a0808328ec09a871107be1a3c67a8673008215245858b0911a22bcc30184a506d20d7454d8ad700862c344988b04808328ec388868f026a0f7c67a8041094a2bcc5618afb15fa180c466836906ba2a6403c8ad4808328ec388868f026a33d43398041022e015c5968afd10be181459840578e2219cc1b4835d00ae2b0c4668afb15322b54301807980862bdca1984d321fa1ffa02bc35d06d2045c1e988e315be2a8c02183eb163d010e2c8825f1176170c5f8404194761c4434783df19ea2c24585860315e604d43888673161a24c41028b04807b00b402090670e2200f4556804300ee015c3398135119219cc34783df156e4ecc55740578a920f7c557404383c200f2020c02d007a259c49e803d008233d455c4041956e04d4227828f20262a4201eca3b19ea28241b0826b155100b6844802c805f0da4a9f402d8e2a00f4020893d005a4e2c09d938910f200bc6ce8397223d00be017803d008224f401682ff047a4e2c09d938910f20f82017c041041100b6020803d05be010401e8043074e08f40218715007a00b43588251008224f4285805706b20e5c7a3802f0d2204ba02bc0570c9500be0178715007a00b435882510242010449e869905720e4c38b83f522be04743128e1f05921c141a987c880871c5401e802d0d620944020850b176208f4021805784c6015c75f83971ccd015e0a3814f1cf60e5c75340439efe3d42016c715007a0104017802d127a142c021839700fe2f9c6038079011a015c0de81411d41023638a82d1009901e6520800300f20d3c5a0407f8e2a00f4020802f005a24f42858043072601fc4ab82190cee0dac52a8275151a1a440de8f8080ff2a2c6048c6f1a0e35440878219000637cc710807906622e441688e1a808701042858d9c805b24f4020803d005a21e49c5813b00863672024c69112e1010e38a8041005a08a4353803d0a3200bc1cb82b503fe08b41ec808d02ca45940f4402d8e2a0104017802d007a010c353933105720e5c024944524be3ce47b78183148229545458a89126e231a024c02f008601040168ddf0189010e020803d020900b64f1825504a24e249c682d10ef600b409d8313172201fc5a0402f807a24f4017825504a24e24129938d003a02cc180402f808200f4017887904524e2c28c804b045a04ec1008203008645c46ce4043808202ec9989348805f010401e8043005e031405d804910b1031601e87150242013609c8d9c805f04ec09e801b005e02c4062809107fa1a9c81088d908c2104a021c041007a011401e80430dc2013406c40438e2a010401e804301ce04e61cb83e881cf010c6ce4045827604e400d9514808707b41664041807a512402280e7235a0104358887904a2010c162815480871c5486180e709ae00f4022804106f2100c9e8815d0e2e46b492081ed07ee10cc3588251080e512443c8043072e45d475f82b906ea05fc0e48b3d042e2fb20e4c219042a2e020bfc1471d26097474b415d916e057429f415580920366a8a86988087039c8d690c3007a01140208379080649040f683f708661ac41288407289221e40e4804301b2053c78e8f19088a0ca206ccf7b20be3dda021c715007a512407391ad008a01041bc90c30806101c3588251248207b41fb8433039221e426b84eb1476010c0aa80d9064229445398a7504ea29da0aac14f1b9503660bf814f1df9010e1a48f1101b23c747758f1904e63c6c6da847500860e441d28f031e2e0f1c2258155297e1f420e4c4d7057a072412c83051e4e36dc7768f2906b21fa429a8f2c860b053c74642bd84b20af40a78f271b6e110c79442bd9f5e417c7db41c9864208645394041a35a135ca2490c30e2a36ac90e840307b623cc15e853b278a4f2c0e48455004e4e2c1938397072254540c18e2f00060d24182804114620a1c60e8473066a06a4192433584b23832192c0cf00f60f9ca5f8748860b38940a78e0a81cf0d5c01e8121008a512451d93e7060a08a41eb8f4f01cd0c161ab8045007a0cd41928715113a512409083f107220c2c1828da70e4103be0778c2887e30e7419390de87cf38cc0a78e0c86af0cd401e81211b390cd601e832510fe00f438a9449008a04841cb8335069e4e241ab83e1a2c638ca1abc12104ba0f821a7c3d704aa094412982d122e600747894335a2ce0c9e016938b04a20f5a192c03d147609aa15ec8b70d6e14f20dcc255136a15ca022d449147600f40848045243a0d0c07a81a7231609d40dc826b86fa03ac3bc862e837351248c580f5218619cc0dc811114c108ee1c0895e837328fc51c83230c061c2c11d88390c4e13b44398875109606e211dc7b5108a0af2022d0c30ce6) (ReplayFast.packedGroup 6 0xdac00a4045802a00c4011802d0a1e0234a2291a1008902360168715006248cc00a808d026637fc0878ab309aa00f46ef8aad1b3a0e4c767870d00464f5c8458ab71572180c05f83c107b61b8421382d1026a3ab433a832f214902fe91989530e22142481c8691086611c46c8408d802a0dac55340798c92191c76d95691dd100f60118fc2802b00c4011802d0a1e282c09980151e721ac401e88611d424f5c518403d804600f450b802d141600540f68a09063e00c46ef8057142a00ac836860102a6452c03c83e306fa2f4a03cca190c0a287202bc02303da00c42c6862509b249040b78176807b00b40118a0b0266143c00a8f390062164c01e8a151bb606c426c951927ae21e47508a312042124a01ec0231f86157c0188593005a008c50581330a1e005479c81ed2042283c50e84391fc9005638a80231412282c18f802d0062143c9198a15007a044c0858015142e401c35d870509ba36741c981dd02e6015a00ac1330e1a223ca1a802b02fa204c1d5873b20e20ce416581fb002a428c121860327ae286201ed233142a282c099850f1bfe52ec8038e710b46285a018c023005a143c09082ef0062145c01e8a0b1412285c5088133266637fc2d08a62807b00c4016851700460bbc090836b0a1e2a9c03b8133039e37fc6e38e168063008c1778121005a143c01e803100f22a9c504813313ce37fc2d0813b027a371c0464079805a143c011803d00620bbc090879f06ba1ffc3da836b14162834099831f20e237fc1b78078808b00b4287813b1b8e01146fb408d9bee17ec00d80b10b2a024a01ec023005a1514018c1f11421008e016850f007a151401185170922234497b859703c61acc827915d26123d642d0813516160fb498691cf01b61444018819d038a525c6bf403195e64f543b28b0d11d62c12011c02d007a151c2cd93d721160104011850713c2133c1e084f90ce60fb45928acb00ee2c9c301914c804700b4287803d2116151c01188e702322c9a011c715005a046c01e908b27ae151c046839303c606141d18b2500ee0f340188bd306ba008a046c0bf011a00b4287859b1eb2475c08d803d211601049eb85471df201841e68031018a01dc06a84cf09aa144458e80db2526473ca0e40d5964a180c08480d521fa04d43d586a1135e4d7206ac675063e180c08d80d701aa429206dc14f1d0d035e18f84cf11da08449e3835d0fe606da06ac3c1263d031677c802d0a1e046205fc02d007a151c28788c302322b2a046c147007901fe1ca8f2a80f3497c07f835280831c243868ace807b24f4020802d0a1e01fc556803d13ba497c07f8353228d00f603c804100fe2ab418f8afb005a1c34046803d1df20e247459067026a02fc8eb8aff0c0a03141e080d50ce61c4206acaff0c0a429426a8af706ba06cc56a40c5955a0c7c016850f24822bdc015871101f22be205fc0bf050e2ab418f88cb0e1a2bcc26889db0f6e203443490710672148429180d503520b2c241909d0eb2530486486d4817f2bec55682291532086c750407fa0ce00b4287850b011a00f40bd871507123a2c05f83911d7a036c062807f1d42039c06b82a70efe3ada03fc3890e2a02341c88ebd050e05ec84b8ead01ae0afc157807e81cf369475e8211226643c415840bf817e031602086a901ad02fe046803d073a031475080bf050e3a2c767817b01aa035c15682a11b4a3adc03d82c703ee1d343a487810f26087a06bc03d1b3a023402091d70e323fac98683e5032e3b5c6d28443062a3b7a062d38b055636748eb9278817f00ec01b8ea10552369203cc08d007a0104016850f154e2b3456180c501ae01e41ce881f01ce04d410e80bf23763a82073c08d007a00b455380d71d16143c02080c5050e2b0c0bd839d103e04d405f8719055a3694067807b0e9a03663a08788817f16442cd859715922b1456585a3017e50ca06bc50f13ba497c07f83532919031611481031d4204ec00d8b7c811b02349c58229005a04cc094803d1b3a49e48eb82ab00f20e72046c02d007a03140ed808c818b00f4016813300822b0c287908f00f20e745538ef9011a207c09a81451e3e54ac19583af06ba385c8eb811b157e0a84a0f83cc811b04cc09481031ec901e6553837d291900f638a8041005a143c1c48393072e371c0ec81df03c600f403c81330262423c553808d018a06540c38719054e0d54a4640c5805a143c38a81e307120e4c1cb8dc700f2423c020813315862a9c1d181d9039a1e14158813504da2b44a95882f10a60d746cd816306365034570408d95862304143817b24ae03140468deb0282035c1608003213a064c23984a11d0613346f740c58d2e39247eb818529da480c7868f9503fe1e1c7e2408d9e120aec15f82c111fe3eaa03cc28702f63b3c75e82c100f23a8492b807f9e12369203cc2c102f644a46d28191030e0ecc1538e77060638ea01ec50f1b8e05ec11480791d423b3c75e89af058244a46d28191030e025401e8e77006a035c03480f10fde448403184730b4e1cf477387711712174203cc13307722a9a020d17b20260102021c23128fa0e72020ca950f4e3ef201ec2291bfe38940998102805b00b401e8043005a00f4020893d1629010601e802d15ea2ac40208b03158e2c6403f831f078a045c1b48a9d0c0a1c2c03c822f16362c443508feb0775))))) (q (q (q (ReplayFast.packedGroup 6 0x28c2017c02f002a00b428787150e221c8438e89810a160e441f7918502e2196c03e402f808a00f401740458026011c2c68711005a143c88187170bd600b428794bb0ece3672017c715008e1c5c016850f0026163488185eb297600bc8e0889d017d00be02281ed005d011600980470b1a1c4438a802d0a1e0e44003903705f201140178503082500be38a802d0a1e52ec01740478e2a1c4402383910e3243dc38f86e9211223ea023c02d0a1e004c02384d91f221c4402488ff216e0134358850c809300b42878013008e13647c887150e22136c26e94bb00a2446c0248e83211218bc1c98d9c80a300b428780452976461400a404d805a143ca5d8015080600f48c240498452446c31a850c808f387c283811d22be42249eb9058804728f45f289e71759004e00985932612001c016850f127a011c0118519259654dc39089fb1ed208ec2094047805a143c38a850b26123bd400985930b2e0484017c04d0029008e2c993090bd2417434785192a6e01142094013802617fc827893d00464b2c26382290e320aac60a839c8047008c009802d0a1e1c540249309002a01848c28391074600ba018c13704ce09846e1402f802617fc26385fb22ba1c542e090d700a9008e00983770bfd004e49e801303c61c541cb802d0a1e0124984801503da1ac443c8251230a3d1c0229506802700b428780492612004c0108023008a0ff425985f88047005438a85190099008612980c711a5004e0f281e30e2a0e5c016850f00924c240038015002615d4049913b2309004e0098715072e00b428780492612005416880bc802708a438a802d0a1e012498480151dea0132003c00705ae004c00393090041004e017800700261a6c0904013a5ee001e016850f0e2a00c4a5d802f002a001c6ce839300261c643518229009a008c1c983a31b363bd2011d08304a61c4432e871e80271c5c2ce858f220617aa003c0070b3a16640904007805a1c5401180770a8e143c018802f002a011c88180130452001c3318967113a015475f803da1123bd2003c2290a1e52ec003803c808f011c009d17b00260482023c0510cc6011a028d2430241011e011871500ee00b428780312976227401782290a8e00547f5804728a6014427e84570b0e24848f3908d1ccd00c6017802d004601dc2a3803122f608a42ce850f1eb200540b18e6721120182018c02d0e2a008c03b8547005e005428780311e7204843588861109e00f41cb9083216e3afa01ec5471b2e28c4a6981cf16dd00c6016850f14c602ec018402f805a143c810859d0b3200bc53180318242058c6ce402fa04216742cc812120164cc4353802d0a1e52ec88180c48047008c2ca9021005a143c011859500920054018803d00ae4c2450192eb097216840f2869b01aa00bc94991cf003e0f2c6c3402f824200bc71140d5843228c4a6989e722d5015e97b80228093371ca5d85fa807b0b5c011403185ae08a2011c049004624f41144023a112012402b8031004600b4287893d007a0354348877b0976106424c841a81ab1c549c68391005a40ac2878f4f027a02347128f731ea23a8419880f4807b422402480570062008c7e5802d011a005406a82152a7e392413282571ce638cc34781b9007903567128f672a7e0bc40d34079a88a03fc383404980621a9c024933100ae008c016850f0e221a3c34489f90a324b2c9c5822d027649a4025816500f2104c2578d75018b17ac6ce4079880e3bc2024c6a7056e4cc402b8031004600b428780792976440c2f580a9009202fe00a802d073a46140b88c1480931c4434480490e2a0e4417040a9a21a093203cc93d00f1027e9fe938d056501e600a802d0e2a1c4433987210e3a0e441f7807907ad02362a2854700b901e6287918b01ea43ac10c870d063e181477b836b107224dc398405780621c542ce866322f6015c92a9331011e0e5c138938b03e9015e38a8015004645ec01680310b3a198c2878f5900ae01e4114811700ba151c750946d12ce04cc1cb8b550c3a319a03cc215043210b202bc2290a1e00f47128e231be6145471385db008b42248e7403180460484809802d0cc600c42a3809e8063008c090859d22f6198c00a8031204200f2018c04500620482022c12124f2404c90640238b32005401693d7211602ec0848711204219cc11480230cc600f40188b5f26ba1ebc3d5883f0f6a01041768ef70a8e35aa020c31f0e1a16aa01ec219167500c638a802d0a1e3ce4750817b002a051478f8393072e06440c28f731d7e3d9c6e58efd27fa1e8c7ae4023a7ae1664810802d0a1e02ec79c810907aa48ac845810110b21ac400c816504a2008c01686b104a2151c114801500aa3afa011d3d7045200b44d780a926ba1ec439c864b0266054400a802d0e2a192c0998e79072e05fa00ac02d004600c400a8547007a1664810869b223900f6018802d002a151c011803d00ee010492081b112f90106018802d002a151c01e80770b26422c55c93d7156e180c55380231412010455984d5008a055c13e8aa8808b22f42d08664807b00b4018908b00824f5c011803d008a0dac18f8a191436283c50a8a1d0c0613542128695289a474a022c03100ae48ca01ec0231f990056022803d0062377c02b802303da1ac4016850f1e72422c1288015154e2ae40998ead00f2068c21c8924802b) (ReplayFast.packedGroup 6 0x202440087b50f6620bc041808b21da023461a8adb063e1c340998a00811b151c4c08d8106fa16840e29333210e26243e28c512026295a045c6c9008226047c89014808330d456d80411965022600386890e1e3bd45378005186a438456d4083822e2bb4a018c430d1e0c7c4c38ce880bf3bd406e40338ab6422c003803317b22acc6098bb300be113a019c55b000e422c9eb86c906c62bb46758ce900ca20e4422803280ff375c1b882911ebd01b62e485cb061101ae3508feb16d501a664e8d2700d601741b18ccf06d629ec3d3806880d71574003931880d3001c2a08d2b160a33ec33d921b10762322033c48d222500be061837b02c204940cd819d122e4aac1aa401b82ea05cc00d802e80cb19dc9634057a10626f2029c39303d5014623392d1034203dc4cb40438d3a08442bb868b0c2e3ccc07e834a80030004028804311420dac48f404380020d8c021400180a2014c000400b822e0172000c00100160d9447e88f48017000447e891e8003002c3318065282a0004033805700060194036806b1bb20d241a68161069201b403390370e42083438c81891b7a01b4033813f029636842958dec80af01a40008349031a015a034d41500cb00042c8800b02d20d240ce8663262a4f6c115866300ca26340b48349041a4c34a1b859102d206744c6940b0b0649e438282b913d60d4a000c001001725b448f835b1231000603f808f050e026c005800101460194034806d00d6020ca0a8f07054e0a8c14f808907663bec8928f0b0c3e3bcc12a8f0104ae08843c087a5071a0bea044c06500fe020c046808a8107020c04487291fd60f4415385c906aa0e0c064408d811e01a4036806b282a3c1c15391d7076601a4036806b282a3c1c779829f1e160e344c7899b13260a944d5408b934a0d8c49f407f831e015e106871880a3014402ac55d000d014e106940680a30144029805500ae001c036855b0aaa26fc0be895a80af015c003806d0aaa24b40be891280af01b403492131032200ca194055800e01542aa89d480ab24cc02a89c306d622ac10691d680ab001c2a0806d00ce045c3cf835d100a20244bc87f10ede0dac4b088ab02664ccc3318151089226ca029c05113ca014c4ec80070a8201a403b835d036e25944c085a12695014e00385410a9e01dc02e8117136d0146028805305363fac44a836112320a6c7f5889506fa260411f891301d6168449389e71259014e1068feb06d608fc44c88a511360df44c080eb0b424ccc454405180ee01441b588ac80a308347f5404d86c62ff2024ce3f02823aea023ceaf1b19010e1b38894807b4d1470a402f96e2455c1aa402da2160ae2010c6130395005e35e8180802b07641ce400d837e0032003d0890e221a3c388867320ce005c0098007002a00b40178043007a02340238021184a2edc610804d17d9011e5d78bfd17ca01346004021807a00b400a80070026005c83387110ce6010c0108bad17721b745de4021807a00b400a80070026005c83387110ce6010c0108c2901562fba010c02d0e2a00f40998013002e02340039067002a1c44339850f0c0608f432a8bf3008e20e43ff8b4b0c524b541e082110212008475f839700fd011e11e87b5108a0ccc7c98666807b00b400a87110ce6011c024803d005a004c00b8015000e419c38886730086011c024808d0c06143c045856d06ba20ec0288c95189a06e4099823d0a163ab2028c02d0026005c04688c88093011c0168015000e004c00b90670e2219cc021802f011a01246308cff1a760136099823d094a3b8c9f38fb6809300b400a80070026005c83387110ce6010c04e835d0b4201244c08cc2809300b400980170f3e200441788050e6e005400387110ce6010c1ae808d00922d6464d4049805a004c00b8015000e1c44339804327ee0272023c02d002a001c009801720ce1c44339804305ea011c69b81f906ba16844c08cc0808f00b400a80070026005c83387110ce6010c17a821906ba00bc287808d008e318c6808ca3026612940dc8ee31fb63dec92f813d061e0a747a740478432134408b898704460c7c62b404380ee017426880431aca343410c81170445010e384803d18f61e7c18f8133047a432a01ec94f258d00be016850f000e004c8339111027a005c017938b24f212042388d9c805f00b42878715000e004c8339111027a3d041298711080e00548c2839121ee4ae200bc017002600f4920802f0e2a00b4287839303b240da010c021214e094a00bd089002e00bc01e931f13c2046c77c894b00c2083c009827b002e00bc01e931f13c2046c77c894b00c2083c8eb84db005a143c2cd8f59002a010c1508f69230900f601e90890e2a1c4400b802f005a143c2cd8f5900260054201918523ae0e5c1c886310dd2365c17089af0a8e399a00bc017005e1c4431991d6802f00bc2cd938b04521464965801723ae4654155802d0a1e42247b4802f263e475c3829241008e0e7496884c128ed011e2099241005a143c4428162802f1c54965851904524e2c017859b00a608b40ff820104063a4400b9195280209c2017c02f002a00b4287804700a61c4431a8879271608a4116813b03fa0804101870709f61c6415580bc808f00b42878007002600bc40d908927ae3f4443c938b0d2204ec6ce903907fa0b4a010c0210cbe1c42022c9af039e)) (q (ReplayFast.packedGroup 6 0x1bac7a380da811b22742bc408b872615e203fcdd700fe0a246ee40898e3e0e4c4b9406d850e3f1c09a806d1c6a38ac3688e3080db000c165806d1c96391c7228e4320c65304251897480db0bec06c87a480d3326c1ae8bec80cf235c21d4009805a002202cc067038a25ea027c6ef0e3e266438e402d8d1a0224a01400d801a2aaa00ecb6b29b60074049802c8097010c67083631811010e003855d1a9a001c2a08c090ba6156c58b8d1f022e31bc18f836b06ba0da45458caf172208dc0218d85230e3542021cc090156261c6838d59220e379a01cc27900721cac66a403999a630fc01c8cd917aa09d457440398096323c01c8299145100e60258c3f008633547418bd520a20c7c33185910071012ea1086a1280e4142021c9950ec21a84a104039999e017451d8ccd1292335c38485a30c12331c8e940338e1a04cc3da880b20e2510429040318b460c1a00dc1330a8e54ac418876b0f72203c0a89071286a04241b781ef00650026345812700121e62006cbdf1755002600483c10d3a18ec07580e701ae049c00d8711076e50c42a0840b01721ccc1ee8d8d14ce1c844c592390dda025404e95170b4201b40e2800d0e321aac01c875500b2022c2cf817b0332042454a9011006226b406785770c02049c26990f5130a1ffc40a880b0ace089c027804b014a3c840578042809f04b4a1a8c572a7a3222025d0f50ffe134c025804f04c20d12027cb5721fa2d02025d0f50ffe202c2698709028a148201cc08d02da4f8200dc127003623dc39983f280131a7432092cf001200e405883f3280500e6034869d0c824b3c3998038801302e40044039a8620324485903d0ddd002634e863901ae03e4093803928621904380804f259e4834446804b0f060a6407d8009067503ee3908d8b1f7d00e606a869d0c76190408f83510c7250c4967920d111a012c380804f212a039c27784c91cc635d403381bf007103e634e8641023e18ec03483511fd621fa078cbb1047a3022045d20d011503ae34e89d11e66039e9c8867e81af035c03440db86e63b4a06bc69d047e035a027c04f16ed035e34e91d7024e035c35f887f0036379a06bc2e90d3a475c43f40d586fe4822069c207181650f200dc98127c20df489582990ef2173c0b993a90035000600088b0818f000485540c5800204aa05fc001106d02f6000872c8177000484e40ab878a086411986fb0dfa18ac95984f4813f4e2404f40a98cf619e464140a384963f8a04ecd8d2a2e360a04dd1650702207a023d12d11720a12020c00f1ae500860198021182e01042ae80468083305c0208d61127a51241b1835d19de32dc1be8d81230e362c0a14041982e01042ad80468083358c3028c171a5a0104023c00726ed010660b85551a924eb43cf88070dfe31e2010c6910042016434f86a117c628ec9718047153e0102023c09d013608dc6f34041a5c648ac51d804118062fdc03b808f17d10106971922b105228ec05180a9008e43dc8488de70081011e1c88046815302c48818fe31b020102051c36319ce336c6678ccb011f20f45a84059804250c451d906724564b8c0478de714ce54443b08059008230446018bb315660ed46094041995232741ae879f0cae010204dccb5089d023e91592e3013a419c2a08a3b011e028c24f809b06c62fa46088c0317ee0a2c933907b115d026e91590670a8228ec5ec899d19b6332c667894919d21d849338605013633aa051c09d0dda1af40518bd919d6336c6658ccf129233a4304809b24cd028e04e836317d230446018c1317ee0a2c1de86771565023e91592e3013a28eca9286bd011d027698b844e811f023c5ec8ce719d6336c66789490c124cb404dc7ff21fa310a047c36306ce259c52140218042513a034c1270f310086044808d11ee1a7434694310e66363451693cf1c2644240618127004200541f980b9049e02343aa850b00d22f1c6018c1317662d0c2278ab304de3a92046c69d0d1a50c43998d8d024e4fd41f98de6811727e479140898d3a1a34a18873312c64b34a1e8207291630540b5822481071b5c17291c080d30d741b48b64806700cc034893515662fdc0458bd9000e15542ae850b180601dc5d984d10266023c3898089182202345f484a5060e168438e872113022f1c04d839306c219e40548a430106304a04dc4a50a821b244648ee510023d04888924f0212302c3ef408d800e15545d98c030a162fdc559917b24ee04840d28c131dea3a22044c08b17b2001c2aa808f0aba01dc5d98c0302662fdc2858ab30d9219ec0558be901122f1c04682f11686404c96b408f97662acc344870f00be304a046c077000e150449a87131d820e446c98721206e3cfc0e28f4f039e37c45214089800e1554285855d067e198c0448121034a3802045cab30712500c5d9868918263bd411e833d000901a61b1803300d1020e2aa933d01a6100438b86a50d0627e47b0406980d2004e2ae801325d901a60348ce700ba001c2a085551a860d7463a81b70e1a04cc4c085a101f501a603494490aaa430c0038673199e33a4055835d14da332c3318c9080d301a468c8cdb1622045c2a48c69063e261c6a280070d920da45c69187195101a60418b05199e48f42858c5d00d2001c099868f01163bd469486790f99022e34780d30d4a0a6480840838a8e045c3cf835d0ffe) (q (ReplayFast.packedGroup 6 0x29c0528691220e02a405186f30e360b8c057c0010739028e05287450dbe028c38f40a98d2225ec7029402814f0294348910700de01ac3a2872113f6238447b80a30e2e3cd2052c6910b961d1405b80b11aea500a051c30924e101be46b82fc80d7441c348806b061a500a035c0270992006403540278d2200761039402803343bc3ad86a100321c842b787188033441c877875b22fe09dc03981ff0032466c38d925d070e1a8427282fd0b0a164400e86e3280500663a28c15000e4cc4000878501ca147a00bd091004e544c00c80a321da005a013c6bd0032009c35086850ddd009e009879880331af400986872656006482b879880331af4343932b2456002432180130d9201cc00c802700de01d421192cb0246506c44b8e291cd639d471e8003052207dc0f940158e3200540ca8c2b25a502760008d9f03390256a05802081273fac010408d8b020082045d0f709021afc837408986fa0d52043c11125f6151483e40438aaa001a008cbd719c600440048cdf20821a840438cc906d629ac7f5867d00420a9401c401198822f5c13c8cdf19c633945758043108e15c4025827919be33940218869105e19ec0438cc90022337412386ab0e3a1684a7d8988802309e4008408797ae0da41b58b73202629aa008d309002101b64c48247109a121c161806c808720043d68219008619cc33d8ce50e2248ac2a08039276e045c37e832c8087086441d8ef719c50046021804b19be022401c8559002204249c284cf010d004666f80110432012c92888430f664d7462040898096134c043c8c71881020e386858880ff412c8b5407d8b1e0082036c9892a5601240d580ba80d31344173879e80cb1a9402bd183000d012606f81d30bc9011e11e80dd0e1e38d200dcfdf00aa2fec630831f00ba006c69b80471a7628ec69c8d1d06d6182453f802b06d200845c385911d05011e5848c61003634dc11e8ef500ae19e419e80070e1e15541cc8d1c80372fec02489c900ae1a24a0180471a7642241be89810e3e1684355801a80af015c6508a6f1fbd015e1ae8bfa80372fec2a08555003601261ae8ca0803734745fd805d06d629fc3318c61205a33fc18f85dd003620cc0e6873701063f7a023d0ed21221af405183910301010e0c58020805300048e0402386fa09144c04001800e4594000837d14de26041d1871f072e1c3c2f795830aaa156c6c0827f0e4e446402b81212106032c0708107261600a418d8023230e4f6499e93e120520f3c37880431cbe44e2021c1211f1e373c7e381a72a7e03d417882931f0d008e53781211302001cac1870f00463f1c8c581a70cf600d67e3814116420702011c37d0e3e29bc003870f1302560c09080230b420bbc01a85192a6e0bf472f8ac3155a2be457a933315e500d6083872706fa29bc1d189810712023415c8717006a411c2c386f10fa500d6321815903ce19846bd806d1cb200d472e8e410e5e396a011c023130100a600389810bde45946c0872714de0df438f827f21064c2c88c80e12b061c3c1cb83a30012034c011c22927c240a47a3808c8003001c00085ef0052459401180090d1e51244b980891dea0e4c1cb849b20f240dc03e8471210639947f58a951e8e18dc20a40238052011c1c9871f000e155487b807d000217bc8b2870f046a364c77a855b0092008c02185190792025c7e3841523162db423840439b263d1a011c049008e001c3878029046a364c77a802304223d1a011c007000217bc2aa855b008e089c0218049005208d438783930e3e1aac77a85a122ca019422780690046012c5f38bb10cee0f140ad4023811e2fcc5b6802280d330045fe8baf0d82034c33b823d04523d52032c6ab0002168401481cd00ca01a403f835d194501fe08b908080d3180c33b9251107221044228807120e1e7ca8440658096180c33b806510722114483835d1865010e024804707261c7c3558007000217bc2aa80290ab616840e68227000e15042f0882f106620ec39b80430b761b5403482631a29010e33d8679015234dc021933318410126023839321ee1c7c003870f0052155411a8d93000217bc2ad8a670b4215048b281cd15c6089c03f808b026a021c024408b8d82034c5b689f3050208a409080da810f19d4a99407f962a2adc56693331611011e01480070aaa00042f7855b0b4215040e68713105219cc023813515c6089c024c5e12a6620c4356880f0b7637041d640478052001c2aa8ef50ab6001411a8d9314ce3f649c5927904ba0122000c71d000e1c841c9871308224a544fd802922ca0e241298235010e35d448594130d1e15542ad81b5081e299c0f480010e2e06542c88d8f008e0ad41148fd900fe2a62000c0050e26104433987190d520a1c045804904ba0002045c9fb1d8a06448f3930d0b0a409c35c86ea8003057c0248e5501be0afc17d80010f4a3b0c3a080a6810f1c74390839313f600a405a88290d8d00a6014808b0e4100a6014808b0e3d00a68768087216e00a46c988ff201a4594361871b049227cc158887e811b0ac406d4087800e17bc2d090ed22ca073404590910e3e43dc23889f3011a364c12495830af21c3c84580871442460a043c1210a82024c3788401012a021c7e38211034e43ac8c5867b1dee210441a85e12001025672f914b1559024e090866d082a1c0430c85f52a6e) (ReplayFast.packedGroup 6 0x3ad475991110081021e04380891252187c00c805500ee000c0218007002e0004067850b18022ebc38784a5155e04cc33d8ee5222201043ef83c901e5021e22786050032015403b80070a82134404783c5077a499c3ff87b51016021c386905325d21684191801902661c844c0836f1552096c1994087802e2ef433d8aa68033005c021800317ce015403b8c0d1762113c00c804b0c121ab414a8ab08033010c00c83c101122fd40018be7078a301c02a89830d4a2d041b680c31481006602a80770086000c5f38c0d094a02245fa80070a8202c45588087080a102c8888019027a301c33d92311db220bc0a2952a810f010c003805500ee000c5f384a50162021c5588579011202d420087d307620064462901f180e025c09d93450cf60a340594019800e015403b804300062f9c25280b1010e02245fa85410032290439286a51682030e14c835f178902d6021800700aa01dc0018be7094a02c40438ab101122fd42a0801914823fdc33d8c0713061a0c3528283089e0a645a08fc904de2f12058c541081e10447fa40878086012c558867900aa01dc0018be7094a001c0788ef51f72102c7d840038006404c02a8967146a021c044800322f601543319013089e02c459f8b471672134430280b516921c2433a86ad166e439c54840b58006113c809917b01622d1c302808701122cfc26880550cc62ce42ce80430d122a4433d8f59166e04cc38684bf0f6e1d6c36d83411d7102c602a800322f6404c3318b3b00aa021c001866322f6404c227859d00860a3c1af8bcd0d1208a455482170cf63d645d481331d45021e00180550cc6404c0218bc506be2d02001c0430112001c00181210162028c004868f14960ea43009389089e021c5fa8a41181a012c5588bb1022219e4023408780aa01dc0218089010e28fc5fe8aaf18022ebc0e78679026608f47978dc71d61021e0218007010e28245268a49146e19e4099823d14ce3ac2043c05500ee001c2a081cf016a4bec043880517722ef442587090cf21ab406a864e8147015403b80430112028a058c05500ee000c021808924ee028e6038bfb148e02c45db4053802e3bd407780048007005c021808900aa01dc0018c0d180229340e780871779000e044812100aa01dc00385410146014c061867b01a6073c0888e111cae0db484190390812103c2088e4f1c9a394406a889f000645944f940d58222073c97d880921021dbc28e815081a715e45248ef501ba28da061ca09016b015403b81cf00862ac40438aa680a7015403b804300a62ac45048aa70163073c0434053800e1c3c02a80770112048430f80430a8219ec0588a41146e134402985a12b06414c40788311cc21782029c0070e1e02240908053039a1f7c0218a67000d014e003870f0086014c09d813d288a371c9c580c3261626b2029c043148228dc099800700aa150479f80530e4102c608880b481470224557867b0112010c5fa8a3f019e2ebc0998aaf000e1c3c02a8077039e048430f85410a16380479f903922ca014c39080b126be028a067c0890af22ff45d7805f155d02ee044944681731b34729870f028a3b92005c00b00ed02de003870f25c6285a030d18f04ce018205ac5d301120484003870f0cf602d40e78e1900860e5c8418dc711fe00d205ac1cf0167001c3878e19072e1e52058c089034e54fc1788121045244f47b583971e9e04f43ef40af84a64cdc98540ada11a0932054c397034201446dd40a78e1a04cc18f80070a82045c4ed87690f6e054490b8336814b45dc4c34075826a0864661407180e201d2017c701005e2122051c07d2041026e05a80b3015a026c80e402180ce50dc010407580ea019a050c15313d20112018c4d50061026e0ec91888117022c7f7409986f60714092907f06a900fe1cf871901c60ab401f40919bd23f4c14b8f7081173fcc2b08f0e8113156c0034081837e4d7a039c55f0b3d01ae2af81788043160c01040678b0e008202cc4310041013e2be8020808b05a4010402f89ce0082016c5910041009e0ec802e803f005c4ff40138026198a00ecf5709810066764907b09ed005e3488017003e006400e401f803e500c34f871700024bc200fc0130f32006437a921506fa4f844c0831127ea016200cc01f00323614a014019a456004c00c8385003e3a0c38f87210dca172c4ef859e803f00641c280c31c1e1f1200cd2151cc6004c038807301121e6401692dc802f1a44389833d24561a4401384bb000e009c38980190116019ca88869f009e1aac4b390bf002e3bd400480130dea081c0e383110e320c241f98ff9008a1194048801f09dd0116090854108d60f04200806b008a03d48c583430cee056a035c12100423b743ef89691462287450883bf1431011611489ad231e0114030c2611c35009e00080070032004c01380b11c1e026c1c0871f015e1b7c37287190b3e1a4451d801700c2028420a85db09dd01863488a3b0012005c7628997261a13ba013c8290d22022c00c8a3b0026035400095110012005c2e883091cc6032438e80270dea03b4030841f01322f8420a40618e2e0204a319059261e27da00cc009002e1d1400c806b220e01bc34880a5014623dc1718001061201841148d79182a132437980ed0e3602046d9941c814701ac47b80a50d221d1405184c912161c7c60a94028147)))) (q (q (ReplayFast.packedGroup 6 0x19e41288047149e012611b82dc804f258c0018027009e012402c8a0f00fa019450e943309a6286c6d187fe80b31a940019013012650cc26980650ffe202402c8afc809f1a940038541009e015404984d320ee01943ff8809164e01663d98040809f02dc0004049804e1a9400184a50092024c0328a1d143618240348043142501263528001000e1c3c001943309a620143ff88090fe21ecc9ae80410422190489283c1088e2cc2013c6a50006282c02a9013012601945658ac315a250cc7e78ace803b00f4001835d000e150401393b700b20154809801d00922a1c8098003000e15049db8801105e016c02188090f661ffc9ae804f094a014457a404f80aa000c85a80690c0a2ca2024c03d00b20154809800306ba001c2a08027276e0074400882f00b6201439b87ff06d21b24000870f0712013c36980490d5610147a080af0cde019ca818b2700da2bf2033c0070a822b3c1e98ac2809f010c00180070a8200f401393b7100220bc1ae804f157e509c565404f8006001c2a093b710121ecc400882f26ba188c034804f284e42d2024c0430002001c38780030a8202241c48e6f0da61b6479c930d07920b0c77283e51efa423c7fb821d042601b4830804907860314561405ba02601540038541164a2b7c02d8afa803b404c02a8801105e201441f800700061504052801d00ce010c0318d051a96016c027406390121ecc001832d0ffe1ed40314067800e150461c8c7b00b6315200ec003063a0c7c00e8c3880b3000c0038541007a009c9db8805107e0dac02c831f1416029452d40598006001c2a0803d004e4edc40487b30ffe1ed4196804300020224090800306d6001c387805900ce282c7dd80690266188c30080791c01019e00180070a82261c52d806384b2020a013c00306ba1bf4268802700860166001836b000e150450989871511009e26884d3099e000c80980210086013a010c02d00e2404c022802701d22aec033802100b2032202dd3f71311010600380010e1e000c9ae93a121f900f602a80430082000c02d82990079016e001836906ba13443cf87ff00a20a645a740518006001c2a0831f00650106001836b06d20d745128a23145e28ac9fb933280770dac0014019a4a6000a000c00306d600640448a6f0002000c1ae8a61014e293a00cc043000229bc3e38002800300640008013202600ec0018b5f014e0102027cc97195a02ac56c4041808600f201fc043196100f61ae836916c500ee0449010803f0d740014019807a00642bc804300aa007c1cd839f05aa20a40bd800301120e247a793eb062e1db406580e3033a0664016930d01763c149af8bbb10c2519404580051d96016c12c803b00c61cf43a187710efa0d740eb8e8124e63bba01ec019105200f401f819c807b1c4c0448a6f0086142c38b868f26a202ec0cb83c929290066537804324be015400f839f1052000c003871312e600f4185822906ba06dc02d806f020601d4a748019094a086c682403d800e1c4c207804307360e7c16a8ef90386010492f8829062e0324a09803d0e3206349a8403d8086007c1cf800301120ab46c7835d185e32540538c96803f0e6c1cf82d510520224003859d202601542bc866325ca00f40e18ba727d60c5c04d80850e3203dc028806b08d6013c00f403d87360e7c16a90131052312200cc22900060224053813300fe3a62001c0190006022401e8be509a2248c02a80770086001c00b80010a162fcc5d68aad010e127c046905313ce203451e880125aa030408483c1011e0e2c38f870f0fbe105433c867b17de2fb4330947505322d12047c0190006022401e8be509a22eb402a8077011a414c409873b06de0df436d8bc0811b021c00c8003007a010c5d68133002e2fcc285800100aa01dc00385410b4217643908e811e7e0e443688e7e810f000c01e8aad00aa01dc00b8bf3175a00640448be509a20c1c2d085a30e42260438e836f17821aac36d87b70f76200439b92fb147a00b43698b450cf6258c5f6406f8ce6104405c403d802e023c227801900aa01dc0038541010e028c25293e5007a2cdc89a937e807b015403b801909a20c1c2d0898110fe000c021898100de142c00080550112024c01680950d52023434787010c7a068401e80e502cd028e021850b000600040438019011e13442278055000e15045a68bbd026602c414c8bd10eb60c8c13780331cfa1ffc0a492d4810f021c227801900aa01dc00180430002142c0518bbd184a04cc35280b105b6024a058c05500ee022409081a729662932051c08f010e113c00c805500ee001c2a08089094a4f940518bb712c602c401685a101ea28dc0e790808147006402a8077000e150422784a527ca000c000808f09a2021c044870d060e16842d485a70e4226041b780b101462f2c016809506461b6ca2180330f6e054c3ff882d10ce1f0425f92d52a5623e41a3860f0c22045408681d3017a21aa058c98101121c84021850b00060004347948b12c61a944b9946b005a0e4415992d302423f7401e408f810e113c00c805500ee02240018043000e15045fd80090d1e30045d784a502664f94000850b155e023ca458963049a00b451f81cf1cf6098479f408f80060004044892900aa023c014829902860104090803c811f02245578c01167e0bc4494844f00aa000c3ad8bc304de) (ReplayFast.packedGroup 6 0x4ef413188ff1ee1002e00083191fa606b40f5817b262a423c560813505d60bcc03d87490ee202fc16785a501023fca003c0010679000e82d8001802e0224000801b034e002c003800f249e1ffc268800306d6005c000801b00a2297a007c0430002006c7fd800280170154000801b151e000a003c0890002006c00c400180aa00048098967003628d2000c0070006045c011801d0156002c0008009201d001e044800b0002000c14c89908003002400e8001000e1c3c044830d001e0f249c580150726437c2ef4015861a1a8400380010e1e50f41038015103d003e186800700021c3c00e91610f15002e0118089003a006c001800f0ffe20540058c67022e02ac1ae8c8718760a644b18c8d225e00b2005c00f10121ecc3ff8023003a006c0018089063e007c02e800b046600846b4401f8006003c40487b306d21ffc405801b0112007c0108b8b12c600b4a1a80431a45008600e801b000e00043878003022e4d741ae8211146a258c35294f9224a00b4381809f09a601847a38041031a0e441a98cc4803f0074001800f063e008c00d801f022e08cc031802e803f0074001800f10121ecc1b487ff1016006c0448d3b171608649ae90190086042469194350041003e0118089003a006c00080070e1e000c014801f006234ec02e82190086348c099800f006a1284253803d004e00ac01680931eb23a6c75188c5132e09a40548e96805704cc3868003003a086418f943502fa00ac836880d1026108430387ad0e764d7419c90710226042c11c81af018d009e04480230052007c018805d00860f2411480270036022401d403d8112006c0218d23026634ec1e0843f02fa00b47ac803d079200ec114403d8006007410c8001000e1c3c74e86f10829003e04480230052006c00f80311a7601740218d230266000c00e821913a6001c000870f1e8244442058405027a00f401f8ea304c209a47498e97001e02ba01fc001000e04cc00e870f01120f2447f8da9000223fc044801b1a76274c001831f003a001c38786770c4234fc015866f005a302c4dc403d803a0004003870f1d363b6447f82611d5500d604480230052006c00f80311a7601740218d230266000c00e8219000e00fc28c8097007a00d201fc01d000e00043878e9f1b8e560ca2280ad048100f604480230052006c00f80311a7601740218d230266000c18f8001000e1c3c1e48229271604ec7728621005600ee0109018806b3dd476a938b027500c60018029063e007400d811725aa08cc017c0431aa900a600d80030112319c08b92d5008631ca00fc023003e258c01680430112006c013805d1a9e002c96a40278036000c04494331a820b6c691401f8532007c00d80030112329c08b92d5007d008e044801b0006005c6818117004e4b5401140278006006c62c831f0112340c08b801d00c6008e0218d08803b006c00b81348037008c00d8055003a0a6435280570d92012200ec0270046006c8bd801d0112015402e8003003e2b5c64a8ca506d212945b089630d4a00b402b80430062438c0254027803a022400195090046006c02a80270d4a0a62013c01d0112015402e80070046006c8bd8c4d094a1504049804318ca4f9462d4023803a0224001912300060c7c01180010112006c00e805500ba001c387803b14e21a8c38c807d0086292c53c86010055008e00e80890006009c0119002804f007404491230005008e00e8089121e10f400d86a500ae008c02a8089000e0004387801b12c601cc35280570242007400190e9139e34f4017803c80470074044805500ba000c1b58a810c12009a00dc04300460074044805500ba000c00d802900b20dac4878a5320420c7c03e802b0c0a2a0a014c01d0112015433190132021006e00e80890035008e021801d011200d40018cff008e08641ae8c95189a19ec4d88cf906d604cc538836916f60004003870f046e2604533802300523a8c04c8c1c806b011c01a804f00860074044800300aa017410c867b000e1504464883b1dee348202cc01d01125434001404f806a007404480431a3900d600e808900360074044805500ba1294023867b0006086400080550112001c287801d0d921c3c02781290266257401a8f7d080a3d047908f79137a14747c14035800202240948047000e1c3c1e48035051a39ba01ac00100aa001c364870f0069013e023867b0006086402a86c90002001c3878089009e0f249c5813b1dca00d67a087df11fe0e5c01a404f80aa1b2400080070e1e3df475191110279011e044801d0006010c1b58a1116060d7456b913f000e150400e808900aa01743318af3094a028458693e5012600b404e4045900a20fc052403d800e190c33c88f3008d007600181170039009e35682948043024c38b8001008a00840cd819f0e0a0a9c980401d8006001c2a0835d06d600f400e86a5004e013c809809309a6015483b88050ffe202440088570f6620bc02c805700b626242d180650086012a032c0070a8219e4464405b902a1a940db805b281e35aa02dc041287631fa02cc0070a8241dc40487b30ffe134c352805918a601940208d0c80b3134c00194330ffe20243d9804310161a94364805700b201040248c2e80b3012ca1a8c56809f1a94003804f0086460c0018a5d00960c7c031879e809f00040448121000e1c3ca4586c90c86)) (q (ReplayFast.packedGroup 4 0x6d4002800d0036134499c8658803706d40128005001a0d8c32c882f1002030496a83650782042459b93511caa00c400488cf00a612945d64005836a0014006c07706c601dc017801d00360d7406e81b9036d00162d08715004a001400b8015026a104400484a5001a002c809800f86c62ab2006c00b202600a2002c7150ab615542a08005002200ac000800d002e25cc3cf8117003e0114010400d80021c542a0831f09a21e7c01987fe80030004006400583aa0d8c4b98ef50e421c74029800506de1aac17b800f071e289a012c7150ab606d40138024801b3bd4002400180020032018c0010f5100be0008cf2805b000461e401180020042015c001007100a60008ae6804f00040f5402380022eaa010c001188d007e0008c4a803b0004577401b8002311200cc001185900560009402801f45445db400b80022a5a004c001002a3cdc0da81eb221e05ec00c8de9001600dc36480091732094c002801d1fa6003c00d401d800241a49b88e830376064c0af401b9bd23f4c15f80d1050e08a4048400b8002005479b81b5003237a488783191fa6003c0054019800207ac0ca81911b12057a00ac14f0292394c7f88e510aaa3ce2005c00b1d8e371c8ba8e51029a15547f8400b800207ac01b80cd0252051c0af8ff1030a3c3c2aa800a801f) (q (ReplayFast.packedGroup 2 0x299c38a40018af200940da87150aaa156c002800d00060044015800126661c542a0802306ba1e7c00c8801105e005c009801f131200b2001c1b5004a00340018715002e005409a8411081e002c00488cf094a003a001c7150ab6006c001805f0099000e38a855b0005006e38a85550036012c02f90448037) (ReplayFast.packedGroup 0 0x1c38a85550002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34889 : (runProg 6 (evenMask 217) (s34889,get4 s34889 0) p34889).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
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
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h4 h12 h28 h30 h64 h68 h76 h84 h90 h91 h100 h117 h124 h127 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u124 (R u121 Z3045 121) 124) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34889 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z4698,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1846 100),(R Z5379 u90 90),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2507,Z7051,Z2507,Z2507⟩⟩,⟨⟨Z284,Z3866,Z284,Z284⟩,⟨(R Z1073 u117 117),Z5016,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1993 7),(R Z5491 u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u124 Z2694 124),(R Z7192 u28 28),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u65 Z428 65),Z4215,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1207,(R Z5145 u84 84),Z1207,Z1207⟩,⟨Z2177,Z5712,Z2177,Z2177⟩,⟨(R u121 Z2961 121),Z7326,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z657,Z4399,Z657,Z657⟩,⟨(R u127 Z1589 127),Z5262,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2342 u125 125),(R Z6891 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3491,Z7562,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3750,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z887,(R Z4921 u90 90),Z887,Z887⟩,⟨Z1876,(R Z5403 u90 90),Z1876,Z1876⟩,⟨Z2563,Z7086,Z2563,Z2563⟩⟩,⟨⟨(R u7 Z306 7),Z4071,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1106,(R Z5066 u84 84),Z1106,Z1106⟩,⟨Z2032,Z5545,Z2032,Z2032⟩,⟨(R u126 Z2813 126),Z7211,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4271 u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u57 Z1242 57),(R (R Z5168 u84 84) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2212,(R Z5757 u117 117),Z2212,Z2212⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7409,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z704 u94 94),Z4443,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1659,(R Z5299 u117 117),Z1659,Z1659⟩,⟨Z2401,Z6911,Z2401,Z2401⟩,⟨Z3545,(R Z7592 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3782,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z938 u3 3),(R Z4943 u90 90),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1928,(R Z5434 u91 91),Z1928,Z1928⟩,⟨(R Z2612 u122 122),Z7119,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4131 u84 84) u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),(R (R Z5089 u84 84) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2071,Z5572,Z2071,Z2071⟩,⟨(R u127 Z2860 127),Z7246,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u12 (R u4 Z548 4) 12),(R Z4292 u90 90),(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨(R u30 Z1449 30),(R Z5199 u90 90),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2242,(R Z5783 u117 117),Z2242,Z2242⟩,⟨Z3353,Z7479,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z742 71),Z4558,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1712,(R Z5329 u90 90),Z1712,Z1712⟩,⟨(R u127 Z2437 127),Z6942,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3591,Z7637,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),Z3823,(R u12 (R u4 Z158 4) 12),(R u12 (R u4 Z158 4) 12)⟩,⟨(R u4 Z980 4),Z4969,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1965,(R Z5467 u91 91),Z1965,Z1965⟩,⟨Z2651,Z7147,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z362 71),(R Z4167 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),(R Z5110 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2123 121),Z5620,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2910,Z7281,Z2910,Z2910⟩⟩,⟨⟨Z628,(R Z4339 u91 91),Z628,Z628⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5225,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2310,Z5825,Z2310,Z2310⟩,⟨Z3424,Z7513,Z3424,Z3424⟩⟩,⟨⟨Z799,(R Z4608 u117 117),Z799,Z799⟩,⟨Z1757,(R (R Z5348 u90 90) u117 117),Z1757,Z1757⟩,⟨(R (R Z2477 u46 46) u64 64),Z6988,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3649,Z7732,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3715,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R (R Z4905 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1852 100),(R Z5385 u90 90),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u57 Z2518 57),Z7064,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z290,(R Z3903 u84 84),Z290,Z290⟩,⟨Z1077,Z5023,Z1077,Z1077⟩,⟨(R u71 Z2007 71),(R (R Z5499 u91 91) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u124 (R u100 Z2700 100) 124),Z7197,(R u124 (R u100 Z2700 100) 124),(R u124 (R u100 Z2700 100) 124)⟩⟩,⟨⟨Z440,Z4231,Z440,Z440⟩,⟨Z1217,(R Z5151 u84 84),Z1217,Z1217⟩,⟨(R Z2186 u122 122),Z5722,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3032 57),Z7338,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z682,(R Z4407 u117 117),Z682,Z682⟩,⟨Z1606,Z5272,Z1606,Z1606⟩,⟨(R Z2347 u125 125),Z6895,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3503,(R Z7568 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4927,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1893,(R Z5409 u90 90),Z1893,Z1893⟩,⟨(R (R Z2582 u54 54) u58 58),Z7093,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z316 7),Z4087,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,(R (R Z5074 u84 84) u90 90),Z1114,Z1114⟩,⟨(R Z2052 u36 36),Z5551,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z2821 u117 117),(R Z7217 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z493,(R Z4276 u90 90),Z493,Z493⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5174 u84 84) u117 117),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2220,Z5763,Z2220,Z2220⟩,⟨Z3318,Z7417,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z713 7),Z4451,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1675 1),(R (R Z5313 u90 90) u91 91),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2408,Z6919,Z2408,Z2408⟩,⟨Z3550,(R Z7596 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3787,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z943 u3 3),(R Z4947 u90 90),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5439 u91 91) u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2623,Z7124,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z333 71),(R Z4146 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),(R (R Z5094 u84 84) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2075 100),Z5599,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2878,(R Z7253 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u12 (R u4 Z557 4) 12),(R (R Z4298 u90 90) u117 117),(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨Z1484,(R Z5203 u90 90),Z1484,Z1484⟩,⟨(R u12 Z2255 12),Z5793,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3372,(R Z7491 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z749 71),Z4568,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1735 u36 36),(R Z5333 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u127 Z2441 127),Z6953,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3611,Z7662,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3827,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u4 Z989 4),Z4981,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1971,(R Z5473 u91 91),Z1971,Z1971⟩,⟨(R Z2660 u123 123),Z7159,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4174 u84 84) u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1189,(R Z5117 u84 84),Z1189,Z1189⟩,⟨Z2131,Z5626,Z2131,Z2131⟩,⟨Z2917,Z7289,Z2917,Z2917⟩⟩,⟨⟨Z635,(R Z4350 u91 91),Z635,Z635⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5229,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5840,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3433,Z7519,Z3433,Z3433⟩⟩,⟨⟨(R Z806 u76 76),Z4631,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1779,(R Z5365 u90 90),Z1779,Z1779⟩,⟨Z2482,(R Z6996 u28 28),Z2482,Z2482⟩,⟨Z3665,(R Z7747 u28 28),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3722,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z864,(R Z4911 u84 84),Z864,Z864⟩,⟨(R u100 Z1861 100),(R Z5391 u90 90),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u57 Z2525 57),(R Z7072 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z294,Z4055,Z294,Z294⟩,⟨Z1082,(R (R Z5057 u84 84) u90 90),Z1082,Z1082⟩,⟨(R u71 Z2016 71),Z5513,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u124 (R u100 Z2709 100) 124),Z7201,(R u124 (R u100 Z2709 100) 124),(R u124 (R u100 Z2709 100) 124)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4254 u90 90) u91 91),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1228,(R Z5157 u84 84),Z1228,Z1228⟩,⟨Z2191,(R Z5739 u117 117),Z2191,Z2191⟩,⟨(R (R u124 (R (R Z3118 u122 122) u123 123) 124) u128 128),Z7398,(R (R u124 (R (R Z3118 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3118 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨Z689,Z4430,Z689,Z689⟩,⟨Z1637,Z5280,Z1637,Z1637⟩,⟨(R u126 Z2384 126),Z6899,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3515,Z7581,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4931,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1908,(R Z5421 u91 91),Z1908,Z1908⟩,⟨Z2598,Z7102,Z2598,Z2598⟩⟩,⟨⟨(R u71 Z320 71),(R Z4107 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1123 u94 94),(R (R Z5079 u84 84) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2058,Z5556,Z2058,Z2058⟩,⟨Z2838,Z7225,Z2838,Z2838⟩⟩,⟨⟨(R u12 Z500 12),(R Z4282 u90 90),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1358,(R (R Z5183 u84 84) u117 117),Z1358,Z1358⟩,⟨Z2228,Z5769,Z2228,Z2228⟩,⟨Z3325,Z7428,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z720 7),Z4516,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),(R (R Z5318 u90 90) u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2426 u63 63),Z6929,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3569,Z7610,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3801,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4955 u91 91),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1952,(R Z5456 u91 91),Z1952,Z1952⟩,⟨Z2635,(R Z7132 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z337 7),(R Z4152 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5098 u84 84) u91 91) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),Z5610,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2897,Z7263,Z2897,Z2897⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4304 u90 90),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5209 u91 91),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u100 Z2273 100),Z5802,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3378,Z7497,Z3378,Z3378⟩⟩,⟨⟨Z773,Z4579,Z773,Z773⟩,⟨Z1743,(R Z5337 u90 90),Z1743,Z1743⟩,⟨Z2449,(R Z6961 u28 28),Z2449,Z2449⟩,⟨Z3632,(R Z7691 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3831,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,Z5002,Z1044,Z1044⟩,⟨Z1976,(R (R Z5477 u91 91) u117 117),Z1976,Z1976⟩,⟨(R Z2665 u123 123),Z7167,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4180 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1195,(R Z5124 u84 84),Z1195,Z1195⟩,⟨(R (R Z2159 u46 46) u58 58),Z5632,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z2928 u128 128),Z7300,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z646,Z4382,Z646,Z646⟩,⟨Z1554,Z5237,Z1554,Z1554⟩,⟨Z2323,(R Z5857 u117 117),Z2323,Z2323⟩,⟨Z3441,(R Z7526 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z810 u76 76),Z4651,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1790 u3 3) u36 36),(R (R Z5369 u90 90) u117 117),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2489,Z7038,Z2489,Z2489⟩,⟨Z3675,(R Z7759 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z879,(R Z4915 u84 84),Z879,Z879⟩,⟨(R u100 (R Z1869 u68 68) 100),(R Z5397 u90 90),(R u100 (R Z1869 u68 68) 100),(R u100 (R Z1869 u68 68) 100)⟩,⟨(R u121 Z2547 121),Z7080,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z298,(R Z4063 u91 91),Z298,Z298⟩,⟨(R u30 Z1093 30),(R Z5062 u84 84),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u71 Z2022 71),Z5535,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7205 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z473,(R Z4259 u90 90),Z473,Z473⟩,⟨(R Z1233 u84 84),(R (R Z5161 u84 84) u117 117),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2200,Z5753,Z2200,Z2200⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7403,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z699 u94 94),Z4438,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5289,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 Z2391 126),Z6904,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3522,(R Z7588 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3775,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z922,(R Z4938 u90 90),Z922,Z922⟩,⟨(R Z1922 u117 117),(R Z5425 u91 91),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2607 u122 122),Z7107,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4126 u84 84) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1128 u94 94),(R (R Z5083 u84 84) u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u100 Z2067 100),Z5566,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R Z2850 u63 63),Z7236,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4287 u90 90),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1365 u28 28),(R Z5194 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2238 u123 123),(R Z5775 u117 117),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3337,(R Z7450 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z733 71),(R Z4539 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1701 65),(R (R Z5322 u90 90) u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2430 127),Z6938,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3575,Z7625,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3808,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u4 Z973 4),(R Z4959 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1957,(R Z5461 u91 91),Z1957,Z1957⟩,⟨Z2643,Z7138,Z2643,Z2643⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4162 u84 84),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u71 Z1167 71),(R Z5106 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),Z5614,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7270,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z620,(R Z4330 u91 91),Z620,Z620⟩,⟨(R Z1499 u125 125),(R Z5215 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u124 Z2280 124),Z5808,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3385,Z7503,Z3385,Z3385⟩⟩,⟨⟨Z787,Z4595,Z787,Z787⟩,⟨(R u100 Z1751 100),(R Z5344 u90 90),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2463,Z6976,Z2463,Z2463⟩,⟨Z3642,Z7703,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z267,Z3839,Z267,Z267⟩,⟨Z1051,Z5012,Z1051,Z1051⟩,⟨(R u7 Z1986 7),(R Z5485 u91 91),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2673,Z7188,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z421 65),Z4199,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1201,(R Z5141 u84 84),Z1201,Z1201⟩,⟨Z2164,Z5708,Z2164,Z2164⟩,⟨(R u57 Z2945 57),Z7309,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z651,Z4391,Z651,Z651⟩,⟨Z1581,(R Z5243 u117 117),Z1581,Z1581⟩,⟨Z2332,Z6887,Z2332,Z2332⟩,⟨Z3447,Z7550,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z823 1),Z4674,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1797 100),(R Z5375 u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2501 u128 128),(R Z7043 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3691,Z7849,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),Z4699,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1847 100),(R Z5382 u90 90),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u57 Z2509 57),Z7054,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z287,Z3868,Z287,Z287⟩,⟨(R Z1074 u117 117),(R Z5017 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1995 7),(R Z5494 u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u100 Z2695 100),Z7193,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u65 Z430 65),Z4223,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1208,(R Z5148 u84 84),Z1208,Z1208⟩,⟨Z2180,Z5714,Z2180,Z2180⟩,⟨(R u121 Z2962 121),Z7328,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z663,Z4400,Z663,Z663⟩,⟨(R u127 Z1594 127),Z5269,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2344 u125 125),Z6892,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3498,Z7564,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3752,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,(R Z4922 u91 91),Z897,Z897⟩,⟨Z1877,(R (R Z5404 u90 90) u117 117),Z1877,Z1877⟩,⟨Z2564,Z7088,Z2564,Z2564⟩⟩,⟨⟨(R u7 Z309 7),Z4082,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1108,(R Z5067 u84 84),Z1108,Z1108⟩,⟨Z2038,Z5546,Z2038,Z2038⟩,⟨(R u126 Z2815 126),Z7213,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4272 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u57 Z1248 57),(R Z5169 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2213,Z5758,Z2213,Z2213⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7412,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z705,Z4446,Z705,Z705⟩,⟨(R u1 Z1663 1),Z5300,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2402,Z6912,Z2402,Z2402⟩,⟨Z3546,(R Z7593 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3783,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z940 u3 3),(R Z4944 u90 90),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1931,(R Z5435 u91 91),Z1931,Z1931⟩,⟨Z2613,Z7121,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4132 u84 84) u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),(R (R Z5091 u84 84) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2072,Z5574,Z2072,Z2072⟩,⟨(R u127 Z2868 127),(R Z7249 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4294 u90 90),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u30 Z1455 30),(R Z5200 u90 90),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2243,Z5789,Z2243,Z2243⟩,⟨Z3355,Z7481,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z745 71),Z4559,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1720,(R Z5330 u90 90),Z1720,Z1720⟩,⟨Z2438,Z6946,Z2438,Z2438⟩,⟨Z3596,Z7638,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z164 u3 3) 4) u36 36),Z3824,(R (R u4 (R Z164 u3 3) 4) u36 36),(R (R u4 (R Z164 u3 3) 4) u36 36)⟩,⟨(R u4 Z982 4),Z4970,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1966,(R Z5468 u91 91),Z1966,Z1966⟩,⟨Z2652,Z7154,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z363 71),(R Z4168 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),(R (R Z5111 u84 84) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2125 121),(R Z5621 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2911,Z7283,Z2911,Z2911⟩⟩,⟨⟨Z629,(R Z4342 u91 91),Z629,Z629⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5226,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2313,(R Z5832 u117 117),Z2313,Z2313⟩,⟨Z3425,Z7515,Z3425,Z3425⟩⟩,⟨⟨Z800,Z4610,Z800,Z800⟩,⟨Z1758,(R Z5349 u90 90),Z1758,Z1758⟩,⟨(R (R Z2478 u46 46) u64 64),Z6990,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3651,(R Z7735 u28 28),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3716,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R (R Z4906 u84 84) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1855 100),(R (R Z5386 u90 90) u117 117),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u57 Z2521 57),Z7068,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z291,(R Z3915 u91 91),Z291,Z291⟩,⟨(R u30 Z1078 30),Z5024,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2010 71),(R Z5500 u91 91),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u124 Z2703 124),Z7198,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u12 Z443 12),Z4235,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1222,(R Z5152 u84 84),Z1222,Z1222⟩,⟨(R Z2187 u122 122),Z5726,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3033 57),Z7347,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z683,(R Z4408 u117 117),Z683,Z683⟩,⟨Z1614,Z5274,Z1614,Z1614⟩,⟨(R u126 Z2377 126),Z6896,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3505,Z7576,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3757,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z913 u84 84),Z4928,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1894,(R (R Z5412 u90 90) u117 117),Z1894,Z1894⟩,⟨(R (R Z2585 u54 54) u58 58),Z7096,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4091,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1115,(R (R Z5075 u84 84) u90 90),Z1115,Z1115⟩,⟨(R Z2053 u36 36),Z5552,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2825,Z7219,Z2825,Z2825⟩⟩,⟨⟨(R u12 Z496 12),(R Z4278 u90 90),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u30 Z1305 30),(R Z5175 u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2222,(R Z5764 u117 117),Z2222,Z2222⟩,⟨Z3319,Z7419,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z714 7),(R Z4455 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1678 1),(R (R Z5314 u90 90) u91 91),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2412,Z6925,Z2412,Z2412⟩,⟨Z3563,Z7601,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3789,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z956,(R (R Z4948 u90 90) u117 117),Z956,Z956⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5440 u91 91),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2629,Z7126,Z2629,Z2629⟩⟩,⟨⟨Z334,(R Z4147 u84 84),Z334,Z334⟩,⟨(R u7 Z1146 7),(R (R Z5095 u84 84) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2076,Z5600,Z2076,Z2076⟩,⟨Z2884,(R Z7254 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z4299 u90 90) u117 117),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1485,(R (R Z5204 u90 90) u117 117),Z1485,Z1485⟩,⟨Z2269,Z5796,Z2269,Z2269⟩,⟨Z3373,Z7492,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z751 71),Z4570,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1739 100),(R Z5334 u90 90),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u127 Z2443 127),Z6955,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3613,Z7673,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3828,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z992 u28 28),Z4982,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1972,(R Z5474 u91 91),Z1972,Z1972⟩,⟨(R Z2661 u123 123),Z7161,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4176 u84 84) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1191,(R Z5118 u84 84),Z1191,Z1191⟩,⟨Z2136,Z5627,Z2136,Z2136⟩,⟨Z2923,Z7293,Z2923,Z2923⟩⟩,⟨⟨Z637,(R Z4358 u91 91),Z637,Z637⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5230,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5843 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3434,Z7520,Z3434,Z3434⟩⟩,⟨⟨(R Z807 u76 76),(R Z4635 u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1787 u3 3) u36 36),(R Z5366 u90 90),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2484,Z7005,Z2484,Z2484⟩,⟨Z3666,(R Z7749 u28 28),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3724,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,(R Z4912 u84 84),Z873,Z873⟩,⟨(R u100 (R Z1866 u68 68) 100),(R Z5392 u90 90),(R u100 (R Z1866 u68 68) 100),(R u100 (R Z1866 u68 68) 100)⟩,⟨(R u121 Z2535 121),Z7075,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z295,(R Z4058 u90 90),Z295,Z295⟩,⟨(R u30 Z1084 30),(R (R Z5058 u84 84) u91 91),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u71 Z2018 71),Z5514,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2735,Z7202,Z2735,Z2735⟩⟩,⟨⟨(R u12 Z454 12),(R (R Z4255 u90 90) u91 91),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R Z1229 u84 84),(R Z5158 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2194,Z5740,Z2194,Z2194⟩,⟨(R (R u124 (R (R Z3119 u122 122) u123 123) 124) u128 128),Z7400,(R (R u124 (R (R Z3119 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3119 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨Z691,Z4431,Z691,Z691⟩,⟨Z1638,Z5282,Z1638,Z1638⟩,⟨(R u126 Z2386 126),Z6900,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3517,Z7583,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,Z4932,Z917,Z917⟩,⟨Z1919,(R Z5422 u91 91),Z1919,Z1919⟩,⟨Z2599,Z7103,Z2599,Z2599⟩⟩,⟨⟨(R u71 Z321 71),Z4111,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1124 u94 94),(R (R Z5080 u84 84) u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2061 100),Z5561,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R Z2847 u63 63),Z7227,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4283 u90 90),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1362 u28 28),(R Z5184 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2230,(R Z5770 u117 117),Z2230,Z2230⟩,⟨Z3326,Z7442,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z722 7),Z4523,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),(R (R Z5319 u90 90) u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2427 u63 63),Z6931,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3570,Z7614,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3803,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4956 u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1954,(R Z5457 u91 91),Z1954,Z1954⟩,⟨Z2637,(R Z7133 u28 28),Z2637,Z2637⟩⟩,⟨⟨(R u7 Z338 7),(R Z4154 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),(R (R Z5099 u84 84) u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z5611,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7266,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z599,(R Z4314 u91 91),Z599,Z599⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5211 u91 91),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u124 Z2274 124),(R Z5803 u117 117),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3380,Z7498,Z3380,Z3380⟩⟩,⟨⟨(R u12 Z776 12),Z4580,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1746,(R Z5341 u90 90),Z1746,Z1746⟩,⟨Z2454,Z6967,Z2454,Z2454⟩,⟨Z3633,(R Z7692 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3833,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,Z5006,Z1046,Z1046⟩,⟨Z1977,(R Z5478 u91 91),Z1977,Z1977⟩,⟨Z2666,Z7168,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z398 1),(R Z4190 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1197,(R Z5138 u84 84),Z1197,Z1197⟩,⟨(R Z2160 u58 58),Z5633,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R Z2929 u128 128),Z7301,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z647,Z4384,Z647,Z647⟩,⟨Z1574,Z5238,Z1574,Z1574⟩,⟨Z2325,Z6884,Z2325,Z2325⟩,⟨Z3443,Z7535,Z3443,Z3443⟩⟩,⟨⟨Z811,Z4654,Z811,Z811⟩,⟨(R Z1791 u3 3),(R Z5370 u90 90),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2493,Z7039,Z2493,Z2493⟩,⟨Z3677,(R Z7760 u28 28),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,(R Z4916 u84 84),Z882,Z882⟩,⟨(R u100 (R Z1870 u68 68) 100),(R Z5398 u90 90),(R u100 (R Z1870 u68 68) 100),(R u100 (R Z1870 u68 68) 100)⟩,⟨(R u121 Z2548 121),Z7082,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4067,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1099 u54 54),(R Z5063 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u71 Z2023 71),Z5536,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7207,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z484,(R Z4260 u90 90),Z484,Z484⟩,⟨(R Z1234 u84 84),(R Z5162 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2204,Z5754,Z2204,Z2204⟩,⟨(R u127 Z3257 127),Z7405,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z701 u94 94),Z4439,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5292,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 Z2393 126),Z6905,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3524,(R Z7589 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3776,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z924,(R Z4939 u90 90),Z924,Z924⟩,⟨(R Z1923 u117 117),(R Z5428 u91 91),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2608 u122 122),Z7114,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4127 u84 84) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1129,Z1129⟩,⟨(R u100 Z2068 100),Z5567,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R Z2851 u63 63),(R Z7238 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4288 u90 90),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R Z1366 u28 28),(R Z5195 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2239 u123 123),Z5776,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3339,Z7459,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z736 71),Z4543,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1703 65),(R (R (R Z5323 u90 90) u91 91) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 Z2433 127),Z6939,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3577,Z7627,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3809,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z974,(R Z4960 u91 91),Z974,Z974⟩,⟨Z1959,(R Z5464 u91 91),Z1959,Z1959⟩,⟨Z2645,Z7139,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z342 7),(R Z4163 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),(R Z5107 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z5617,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2905,Z7274,Z2905,Z2905⟩⟩,⟨⟨Z621,(R Z4331 u91 91),Z621,Z621⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5216 u91 91),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u124 (R u100 Z2282 100) 124),(R Z5811 u117 117),(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,⟨Z3386,Z7506,Z3386,Z3386⟩⟩,⟨⟨Z788,Z4598,Z788,Z788⟩,⟨(R u100 Z1753 100),(R Z5345 u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2472,Z6978,Z2472,Z2472⟩,⟨Z3644,Z7723,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z268,Z3840,Z268,Z268⟩,⟨Z1054,Z5013,Z1054,Z1054⟩,⟨(R u7 Z1987 7),(R Z5488 u91 91),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2679,Z7189,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z422 65),Z4200,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1203,(R Z5142 u84 84),Z1203,Z1203⟩,⟨Z2167,Z5709,Z2167,Z2167⟩,⟨(R u57 Z2946 57),Z7314,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z652,Z4392,Z652,Z652⟩,⟨Z1582,Z5258,Z1582,Z1582⟩,⟨Z2334,Z6888,Z2334,Z2334⟩,⟨Z3449,Z7557,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z827 1),Z4675,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1799 100),(R Z5376 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2503 u128 128),Z7047,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3712,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R Z4711 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1849 100),(R Z5383 u90 90),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u57 Z2512 57),Z7055,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z288,Z3875,Z288,Z288⟩,⟨(R Z1075 u117 117),Z5018,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1996 7),(R (R Z5495 u91 91) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u124 Z2697 124),Z7194,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u65 Z431 65),Z4227,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1210,(R Z5149 u84 84),Z1210,Z1210⟩,⟨(R Z2183 u122 122),Z5719,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2963 121),Z7332,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z679,Z4403,Z679,Z679⟩,⟨(R u127 Z1595 127),Z5270,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2345 u125 125),Z6893,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3500,Z7566,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3753,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z909,Z4923,Z909,Z909⟩,⟨Z1879,(R Z5405 u90 90),Z1879,Z1879⟩,⟨Z2576,Z7091,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z314 7),Z4083,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1109,(R Z5070 u84 84),Z1109,Z1109⟩,⟨Z2044,(R Z5547 u117 117),Z2044,Z2044⟩,⟨(R u126 Z2816 126),Z7215,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4274 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u121 Z1279 121),(R Z5172 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2217,Z5761,Z2217,Z2217⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7413 u28 28),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u7 Z707 7),Z4447,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),Z5304,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2403,Z6913,Z2403,Z2403⟩,⟨Z3547,(R Z7594 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3784,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z941 u3 3),(R Z4945 u90 90),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1937,(R Z5436 u91 91),Z1937,Z1937⟩,⟨Z2619,Z7122,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z331 71),(R Z4136 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),(R (R Z5092 u84 84) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2073 100),Z5578,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u127 Z2869 127),(R Z7251 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R Z4295 u90 90),(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨Z1461,(R Z5201 u90 90),Z1461,Z1461⟩,⟨(R u12 Z2246 12),Z5790,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3357,Z7489,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z746 71),Z4562,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,(R Z5331 u90 90),Z1729,Z1729⟩,⟨(R u127 Z2439 127),Z6947,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3609,Z7639,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z194,Z3825,Z194,Z194⟩,⟨Z983,Z4972,Z983,Z983⟩,⟨Z1968,(R (R Z5469 u91 91) u117 117),Z1968,Z1968⟩,⟨Z2655,Z7156,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z364 71),(R Z4170 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,(R Z5112 u84 84),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z5622,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2914,Z7285,Z2914,Z2914⟩⟩,⟨⟨Z631,(R Z4343 u91 91),Z631,Z631⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5227,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5838,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3427,Z7517,Z3427,Z3427⟩⟩,⟨⟨Z804,Z4623,Z804,Z804⟩,⟨Z1763,(R Z5363 u90 90),Z1763,Z1763⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6993 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3661,(R Z7742 u28 28),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3718,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R Z4907 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1856 100),(R Z5387 u90 90),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u57 Z2522 57),Z7069,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z292,Z3955,Z292,Z292⟩,⟨Z1079,Z5026,Z1079,Z1079⟩,⟨(R u71 Z2012 71),(R (R Z5503 u91 91) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u100 Z2704 100),Z7199,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u12 Z444 12),(R Z4239 u117 117),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1223,(R (R Z5153 u84 84) u117 117),Z1223,Z1223⟩,⟨(R Z2188 u122 122),Z5733,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3034 57),Z7349,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z685,Z4411,Z685,Z685⟩,⟨(R u30 Z1620 30),Z5277,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u126 Z2380 126),Z6897,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3506,(R Z7578 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4929,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1897,(R Z5418 u91 91),Z1897,Z1897⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7097 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z318 71),Z4095,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1118,(R (R Z5077 u84 84) u90 90),Z1118,Z1118⟩,⟨(R Z2055 u36 36),Z5553,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2826,Z7223,Z2826,Z2826⟩⟩,⟨⟨(R u12 Z497 12),(R Z4279 u90 90),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5178 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2224,Z5765,Z2224,Z2224⟩,⟨Z3321,Z7420,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z716 7),Z4458,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),(R (R Z5316 u90 90) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2423,Z6926,Z2423,Z2423⟩,⟨Z3564,Z7603,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4949 u90 90),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5454 u91 91),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2632,(R Z7129 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4148 u84 84),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5096 u84 84) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2080,Z5608,Z2080,Z2080⟩,⟨Z2885,(R Z7255 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u12 (R u4 Z561 4) 12),(R (R Z4300 u90 90) u117 117),(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨Z1487,(R Z5205 u90 90),Z1487,Z1487⟩,⟨(R u100 Z2270 100),Z5797,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3375,Z7494,Z3375,Z3375⟩⟩,⟨⟨Z758,Z4571,Z758,Z758⟩,⟨(R u100 Z1740 100),(R Z5335 u90 90),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u127 Z2444 127),Z6957,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3617,Z7674,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3829,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,Z4983,Z1023,Z1023⟩,⟨Z1973,(R Z5475 u91 91),Z1973,Z1973⟩,⟨(R Z2663 u123 123),Z7163,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4178 u84 84),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1193,(R Z5119 u84 84),Z1193,Z1193⟩,⟨Z2145,(R Z5628 u117 117),Z2145,Z2145⟩,⟨(R Z2925 u128 128),Z7294,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z641,Z4371,Z641,Z641⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5232,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2321 u61 61),(R Z5847 u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3437,Z7521,Z3437,Z3437⟩⟩,⟨⟨Z808,Z4639,Z808,Z808⟩,⟨(R (R Z1788 u3 3) u36 36),(R Z5367 u90 90),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2485,Z7023,Z2485,Z2485⟩,⟨Z3670,(R Z7753 u28 28),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3733,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z875,(R Z4913 u84 84),Z875,Z875⟩,⟨(R u100 (R Z1867 u68 68) 100),(R (R Z5393 u90 90) u117 117),(R u100 (R Z1867 u68 68) 100),(R u100 (R Z1867 u68 68) 100)⟩,⟨(R u121 Z2541 121),Z7077,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z296,(R Z4059 u90 90),Z296,Z296⟩,⟨(R u30 Z1087 30),(R Z5059 u84 84),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u71 Z2019 71),Z5532,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7203,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z455 12),(R (R Z4256 u90 90) u91 91),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R Z1230 u84 84),(R Z5159 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2196,(R Z5743 u117 117),Z2196,Z2196⟩,⟨(R (R u124 (R (R Z3120 u122 122) u123 123) 124) u128 128),(R Z7401 u28 28),(R (R u124 (R (R Z3120 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3120 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨Z693,Z4432,Z693,Z693⟩,⟨Z1640,Z5285,Z1640,Z1640⟩,⟨(R u126 Z2388 126),Z6901,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3519,Z7584,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z35,Z3762,Z35,Z35⟩,⟨Z919,Z4934,Z919,Z919⟩,⟨(R Z1920 u117 117),(R Z5423 u91 91),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2602,Z7105,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z322 71),(R Z4122 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1126 u94 94),(R (R Z5081 u84 84) u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u100 Z2062 100),(R Z5562 u117 117),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2848,Z7233,Z2848,Z2848⟩⟩,⟨⟨(R Z519 u3 3),(R Z4284 u90 90),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R Z1363 u28 28),(R (R Z5187 u84 84) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2233,Z5771,Z2233,Z2233⟩,⟨Z3328,(R Z7447 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z723 7),Z4531,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),(R (R Z5320 u90 90) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2428,Z6932,Z2428,Z2428⟩,⟨Z3572,Z7619,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3805,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z969 u91 91),(R Z4957 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1955,(R Z5458 u91 91),Z1955,Z1955⟩,⟨Z2640,(R Z7134 u28 28),Z2640,Z2640⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4158 u84 84),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u71 Z1163 71),(R Z5104 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),Z5612,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7267,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z603,(R Z4316 u91 91),Z603,Z603⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5212 u91 91),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u124 (R u100 Z2276 100) 124),Z5804,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨Z3382,Z7499,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z777 12),Z4591,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u100 Z1749 100),(R Z5342 u90 90),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2459,Z6969,Z2459,Z2459⟩,⟨Z3635,(R Z7695 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3835,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1049,Z5007,Z1049,Z1049⟩,⟨(R u7 Z1981 7),(R Z5481 u91 91),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2667,Z7172,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z415 65),(R Z4191 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1198,(R Z5139 u84 84),Z1198,Z1198⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5639 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z2930 u128 128),Z7303,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z649,Z4386,Z649,Z649⟩,⟨(R Z1578 u63 63),Z5239,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2326,Z6885,Z2326,Z2326⟩,⟨Z3445,Z7541,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z814 1),Z4655,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1792 100),(R Z5373 u90 90),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2495,Z7040,Z2495,Z2495⟩,⟨Z3689,Z7808,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,(R (R Z4917 u84 84) u117 117),Z884,Z884⟩,⟨Z1871,(R (R Z5399 u90 90) u117 117),Z1871,Z1871⟩,⟨(R Z2556 u117 117),Z7083,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 Z304 7),Z4068,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1103,(R Z5064 u84 84),Z1103,Z1103⟩,⟨Z2024,Z5543,Z2024,Z2024⟩,⟨(R u126 Z2809 126),Z7209,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4262 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1235,(R Z5165 u84 84),Z1235,Z1235⟩,⟨Z2207,Z5755,Z2207,Z2207⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z7406,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z702 u94 94),Z4440,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5293,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u126 Z2394 126),Z6906,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3525,(R Z7590 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3778,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z926,(R Z4941 u90 90),Z926,Z926⟩,⟨Z1924,(R Z5432 u91 91),Z1924,Z1924⟩,⟨(R Z2610 u122 122),Z7116,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4128 u84 84) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R (R Z5085 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2069 100),(R Z5568 u117 117),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u127 Z2856 127),Z7244,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4290 u90 90),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5197 u90 90),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R Z2240 u123 123),(R Z5779 u117 117),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3351,Z7464,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z739 71),Z4554,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1704 65),(R (R Z5324 u90 90) u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2434,Z6940,Z2434,Z2434⟩,⟨Z3578,Z7630,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3818,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z976 4),(R Z4961 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1960,(R Z5465 u91 91),Z1960,Z1960⟩,⟨Z2646,Z7143,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z343 7),(R Z4164 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),(R Z5108 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z5618,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2907,Z7278,Z2907,Z2907⟩⟩,⟨⟨Z624,(R Z4332 u91 91),Z624,Z624⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5219 u91 91),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u124 (R u100 Z2285 100) 124),Z5817,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨Z3388,Z7508,Z3388,Z3388⟩⟩,⟨⟨Z794,Z4602,Z794,Z794⟩,⟨(R u100 Z1754 100),(R Z5346 u90 90),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6982 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3645,Z7725,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z269,Z3854,Z269,Z269⟩,⟨Z1070,Z5014,Z1070,Z1070⟩,⟨(R u7 Z1990 7),(R Z5489 u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2689 u36 36),Z7190,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u65 Z424 65),Z4203,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1205,(R Z5143 u84 84),Z1205,Z1205⟩,⟨Z2171,Z5710,Z2171,Z2171⟩,⟨(R u57 Z2947 57),Z7316,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z653,Z4394,Z653,Z653⟩,⟨(R u127 Z1583 127),Z5260,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2336,Z6889,Z2336,Z2336⟩,⟨Z3472,Z7559,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z840 65),Z4683,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1817,(R Z5377 u90 90),Z1817,Z1817⟩,⟨(R Z2504 u128 128),Z7048,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3713,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R Z4904 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1850 100),(R Z5384 u90 90),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u57 Z2516 57),Z7061,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z289,Z3881,Z289,Z289⟩,⟨Z1076,Z5021,Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R Z5496 u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u100 Z2698 100),Z7195,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z436,Z4230,Z436,Z436⟩,⟨Z1212,(R Z5150 u84 84),Z1212,Z1212⟩,⟨(R Z2185 u122 122),Z5720,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7337,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z680,Z4404,Z680,Z680⟩,⟨(R Z1600 u91 91),Z5271,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2346 u125 125),Z6894,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3501,Z7567,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3754,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4924,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1885,(R (R Z5408 u90 90) u117 117),Z1885,Z1885⟩,⟨(R (R Z2581 u54 54) u58 58),Z7092,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z315 7),Z4084,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1112,(R (R (R Z5073 u84 84) u90 90) u91 91),Z1112,Z1112⟩,⟨Z2045,Z5548,Z2045,Z2045⟩,⟨(R u126 Z2818 126),Z7216,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4275 u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u121 Z1280 121),(R Z5173 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2219,Z5762,Z2219,Z2219⟩,⟨Z3317,Z7415,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z710 7),Z4450,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R Z5307 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2406,Z6918,Z2406,Z2406⟩,⟨Z3548,(R Z7595 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3786,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z942 u3 3),(R Z4946 u90 90),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5437 u91 91),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2620,Z7123,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z332 71),(R Z4138 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),(R (R Z5093 u84 84) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2074 100),Z5598,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R Z2874 u117 117),(R Z7252 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u12 (R u4 Z555 4) 12),(R Z4296 u90 90),(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,⟨(R Z1473 u61 61),(R Z5202 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u12 Z2249 12),Z5791,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3359,Z7490,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z748 71),Z4564,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1734 u36 36),(R Z5332 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2440,(R Z6949 u28 28),Z2440,Z2440⟩,⟨Z3610,(R Z7647 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3826,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u4 Z986 4),(R Z4975 u117 117),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1969,(R Z5470 u91 91),Z1969,Z1969⟩,⟨Z2658,Z7158,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z368 71),(R Z4172 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1183,(R Z5116 u84 84),Z1183,Z1183⟩,⟨(R u121 Z2128 121),Z5625,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2916,Z7287,Z2916,Z2916⟩⟩,⟨⟨Z632,(R Z4346 u91 91),Z632,Z632⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5228,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5839 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3428,Z7518,Z3428,Z3428⟩⟩,⟨⟨(R Z805 u76 76),Z4627,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1765,(R Z5364 u90 90),Z1765,Z1765⟩,⟨Z2481,(R Z6995 u28 28),Z2481,Z2481⟩,⟨Z3663,(R Z7743 u28 28),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3719,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,(R Z4910 u84 84),Z859,Z859⟩,⟨(R u100 Z1858 100),(R Z5390 u90 90),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u57 Z2524 57),Z7071,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z293,(R Z4051 u84 84),Z293,Z293⟩,⟨(R u30 Z1081 30),Z5039,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u71 Z2013 71),Z5511,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u124 (R u100 Z2706 100) 124),Z7200,(R u124 (R u100 Z2706 100) 124),(R u124 (R u100 Z2706 100) 124)⟩⟩,⟨⟨(R u12 Z452 12),Z4243,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1224,(R Z5154 u84 84),Z1224,Z1224⟩,⟨Z2189,Z5738,Z2189,Z2189⟩,⟨(R u124 Z3117 124),(R Z7357 u28 28),(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩,⟨⟨Z687,Z4427,Z687,Z687⟩,⟨(R (R Z1631 u28 28) u64 64),Z5279,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2382 126),Z6898,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3509,Z7579,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z915 u90 90),Z4930,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1899,(R Z5420 u91 91),Z1899,Z1899⟩,⟨Z2590,Z7098,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z319 71),Z4103,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1121,(R (R Z5078 u84 84) u90 90),Z1121,Z1121⟩,⟨(R u100 Z2057 100),Z5554,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2832,Z7224,Z2832,Z2832⟩⟩,⟨⟨(R u12 Z499 12),(R Z4280 u90 90),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1352,(R Z5180 u84 84),Z1352,Z1352⟩,⟨Z2226,Z5768,Z2226,Z2226⟩,⟨Z3322,Z7421,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z719 7),Z4459,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),(R (R Z5317 u90 90) u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2425 u63 63),Z6928,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3568,Z7608,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z966 u84 84),(R Z4952 u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1951,(R Z5455 u91 91),Z1951,Z1951⟩,⟨Z2634,(R Z7130 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z336 7),(R Z4150 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),(R (R Z5097 u84 84) u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,Z5609,Z2083,Z2083⟩,⟨Z2888,Z7261,Z2888,Z2888⟩⟩,⟨⟨(R u12 (R u4 Z564 4) 12),(R Z4303 u90 90),(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,⟨Z1490,(R Z5208 u91 91),Z1490,Z1490⟩,⟨(R u124 Z2271 124),Z5799,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3376,Z7496,Z3376,Z3376⟩⟩,⟨⟨(R u12 Z771 12),(R Z4576 u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u100 Z1741 100),(R (R Z5336 u90 90) u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u127 Z2446 127),Z6960,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3620,Z7675,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3830,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1032,(R Z4987 u117 117),Z1032,Z1032⟩,⟨Z1975,(R Z5476 u91 91),Z1975,Z1975⟩,⟨(R Z2664 u123 123),Z7165,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨Z387,(R Z4179 u84 84),Z387,Z387⟩,⟨Z1194,(R Z5120 u84 84),Z1194,Z1194⟩,⟨(R (R Z2157 u46 46) u58 58),Z5629,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z2926 u128 128),(R Z7297 u28 28),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z644,Z4380,Z644,Z644⟩,⟨Z1553,Z5236,Z1553,Z1553⟩,⟨Z2322,Z5854,Z2322,Z2322⟩,⟨Z3439,(R Z7525 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R Z809 u76 76),Z4650,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R Z1789 u3 3) u36 36),(R Z5368 u90 90),(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨Z2487,Z7027,Z2487,Z2487⟩,⟨Z3671,(R Z7754 u28 28),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z877,(R Z4914 u84 84),Z877,Z877⟩,⟨(R u100 (R Z1868 u68 68) 100),(R Z5394 u90 90),(R u100 (R Z1868 u68 68) 100),(R u100 (R Z1868 u68 68) 100)⟩,⟨(R u121 Z2542 121),Z7078,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z297,(R Z4060 u90 90),Z297,Z297⟩,⟨Z1088,(R Z5060 u84 84),Z1088,Z1088⟩,⟨(R u71 Z2021 71),Z5533,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7204,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4258 u90 90),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1231 u84 84),(R Z5160 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2198,Z5744,Z2198,Z2198⟩,⟨(R u126 Z3207 126),Z7402,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z696,Z4434,Z696,Z696⟩,⟨Z1649,Z5286,Z1649,Z1649⟩,⟨(R u126 Z2390 126),Z6903,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3521,Z7586,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3763,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z921,(R (R Z4937 u90 90) u91 91),Z921,Z921⟩,⟨(R Z1921 u117 117),(R Z5424 u91 91),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2605,Z7106,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z324 71),(R Z4123 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1127 u94 94),(R (R Z5082 u84 84) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2064,Z5563,Z2064,Z2064⟩,⟨(R Z2849 u63 63),Z7234,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4286 u90 90),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1364 u28 28),(R (R Z5193 u90 90) u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2236 u123 123),Z5774,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3335,(R Z7448 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z725 7),Z4535,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),(R (R Z5321 u90 90) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2429,Z6933,Z2429,Z2429⟩,⟨Z3574,Z7623,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3806,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z971,(R Z4958 u91 91),Z971,Z971⟩,⟨Z1956,(R Z5459 u91 91),Z1956,Z1956⟩,⟨Z2642,(R Z7135 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4159 u84 84),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u71 Z1165 71),(R Z5105 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),(R Z5613 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7268,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z609,(R Z4318 u91 91),Z609,Z609⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5213 u91 91),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u100 Z2279 100),(R Z5807 u117 117),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3384,(R Z7502 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z782,Z4594,Z782,Z782⟩,⟨(R u100 Z1750 100),(R Z5343 u90 90),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2461,(R Z6972 u28 28),Z2461,Z2461⟩,⟨Z3641,Z7701,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z247,Z3837,Z247,Z247⟩,⟨Z1050,Z5009,Z1050,Z1050⟩,⟨(R u7 Z1984 7),(R Z5482 u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2670,Z7184,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z418 65),(R Z4192 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1200,(R Z5140 u84 84),Z1200,Z1200⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5647 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z2941 57),Z7308,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z650,Z4388,Z650,Z650⟩,⟨(R Z1579 u63 63),Z5240,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2330,Z6886,Z2330,Z2330⟩,⟨Z3446,Z7542,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z817 1),(R Z4659 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1796 100),(R Z5374 u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2498,Z7042,Z2498,Z2498⟩,⟨Z3690,Z7810,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z885,(R Z4918 u84 84),Z885,Z885⟩,⟨Z1874,(R Z5400 u90 90),Z1874,Z1874⟩,⟨Z2560,Z7084,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z305 7),Z4070,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1105,(R Z5065 u84 84),Z1105,Z1105⟩,⟨Z2030,Z5544,Z2030,Z2030⟩,⟨(R u126 Z2812 126),Z7210,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4263 u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u57 Z1239 57),(R Z5166 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2210,Z5756,Z2210,Z2210⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z7407,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z703 u94 94),Z4442,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5294 u117 117),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2396,Z6909,Z2396,Z2396⟩,⟨Z3534,(R Z7591 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3780,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z932,(R Z4942 u90 90),Z932,Z932⟩,⟨Z1925,(R Z5433 u91 91),Z1925,Z1925⟩,⟨(R Z2611 u122 122),(R Z7118 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4130 u84 84) u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),(R (R Z5088 u84 84) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2070,Z5569,Z2070,Z2070⟩,⟨(R u127 Z2859 127),Z7245,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4291 u90 90),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1447,(R Z5198 u90 90),Z1447,Z1447⟩,⟨(R Z2241 u123 123),Z5780,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3352,Z7470,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z740 71),Z4555,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1706,(R Z5327 u90 90),Z1706,Z1706⟩,⟨(R u127 Z2435 127),Z6941,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3579,(R Z7633 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z155 4) 12),Z3821,(R u12 (R u4 Z155 4) 12),(R u12 (R u4 Z155 4) 12)⟩,⟨Z977,(R Z4963 u91 91),Z977,Z977⟩,⟨Z1963,(R Z5466 u91 91),Z1963,Z1963⟩,⟨Z2649,Z7146,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z344 7),(R Z4166 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),(R Z5109 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2121 121),Z5619,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2908,Z7279,Z2908,Z2908⟩⟩,⟨⟨Z625,(R Z4334 u91 91),Z625,Z625⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5222,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2295,Z5823,Z2295,Z2295⟩,⟨Z3390,(R Z7512 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z798,Z4603,Z798,Z798⟩,⟨Z1755,(R Z5347 u90 90),Z1755,Z1755⟩,⟨(R Z2476 u46 46),Z6986,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3647,Z7727,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z270,Z3861,Z270,Z270⟩,⟨(R Z1072 u117 117),Z5015,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1992 7),(R (R Z5490 u91 91) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2693,Z7191,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z427 65),Z4211,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1206,(R (R Z5144 u84 84) u117 117),Z1206,Z1206⟩,⟨Z2175,Z5711,Z2175,Z2175⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7322 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z654,Z4395,Z654,Z654⟩,⟨(R u127 Z1588 127),Z5261,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2339,Z6890,Z2339,Z2339⟩,⟨Z3489,Z7561,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z843 65),(R Z4695 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1845 100),(R (R Z5378 u90 90) u117 117),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2506 u128 128),Z7049,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34889 ok34889)
