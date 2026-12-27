import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s30656 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9060220980) (lf 57349) (lf 57349)) (node (lf 2885984291) (lf 125351037075508) (lf 2885984291) (lf 2885984291)) (node (lf 62127843418185) (lf 9150666050922397696102) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856716849) (lf 108861583835156) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9731907717) (lf 1117002667811340360) (lf 9731907717) (lf 9731907717)) (node (lf 4228243495) (lf 119852807848000) (lf 4228243495) (lf 4228243495)) (node (lf 118211661586583) (lf 1103472078994309146) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884026638398) (lf 12349390886) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14027071633) (lf 981870486713958428) (lf 14027071633) (lf 14027071633)) (node (lf 4362477601) (lf 9150548940839411433544) (lf 4362477601) (lf 4362477601)) (node (lf 140202833862815) (lf 1103492972534120516) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309867) (lf 114362765934666) (lf 3309867) (lf 3309867))) (node (node (lf 120407060603027) (lf 109956263641128) (lf 120407060603027) (lf 120407060603027)) (node (lf 48933166964745) (lf 9371954912317672259668) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805726941351) (lf 8191291192222633558024) (lf 135805726941351) (lf 135805726941351)) (lf 3457383))) (node (node (node (lf 1335431) (lf 123154631229492) (lf 1335431) (lf 1335431)) (node (lf 125355399856260) (lf 1008923970718318644) (lf 125355399856260) (lf 125355399856260)) (node (lf 132506252353681) (lf 134699301928968) (lf 132506252353681) (lf 132506252353681)) (node (lf 811059) (lf 12349259798) (lf 811059) (lf 811059))) (node (node (lf 9887797105876965343236) (lf 1053958870366240852) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 62126769446959) (lf 981902372551442496) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526426865737) (lf 1103496268653133856) (lf 66526426865737) (lf 66526426865737)) (node (lf 3383707) (lf 101166881636400) (lf 3383707) (lf 3383707))) (node (node (lf 10182836931262867980292) (lf 1053928081825726492) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1613893) (lf 9150639012831959007304) (lf 1613893) (lf 1613893)) (node (lf 53332690018337) (lf 16443375696) (lf 53332690018337) (lf 53332690018337)) (lf 3162439)) (node (node (lf 86322065875085) (lf 1117009263874179112) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663051) (lf 8486484176279750525014) (lf 1663051) (lf 1663051)) (node (lf 131407546245347) (lf 6272586616372495335436) (lf 131407546245347) (lf 131407546245347)) (lf 3391859))) (node (node (node (lf 4630618117) (lf 136348770959412) (lf 4630618117) (lf 4630618117)) (node (lf 1333091880732491784) (lf 1053965465221333044) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14295916691) (lf 1103496267310956556) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 93468823470106) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302673) (lf 1026940568519524363) (lf 1302673) (lf 1302673)) (node (lf 16577405079) (lf 1053965465221333056) (lf 16577405079) (lf 16577405079)) (node (lf 122610245066955) (lf 1103478676869480486) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 936857586492899398) (lf 3260687) (lf 3260687))) (node (node (lf 10256777031044682629126) (lf 8265105201110486532124) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 125908377182341) (lf 1080981565829988428) (lf 125908377182341) (lf 125908377182341)) (node (lf 6913040483) (lf 7674512142180183867400) (lf 6913040483) (lf 6913040483)) (lf 3244369)) (node (node (lf 6375596059) (lf 1117021358502264872) (lf 6375596059) (lf 6375596059)) (node (lf 42336231399437) (lf 8855491115348650704982) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 999900281742016524) (lf 1957999) (lf 1957999)) (lf 3473791))) (node (node (node (lf 73735) (lf 123154362794048) (lf 73735) (lf 73735)) (node (lf 11879620749) (lf 1117024657037197364) (lf 11879620749) (lf 11879620749)) (node (lf 121510330671253) (lf 1103496267847827476) (lf 121510330671253) (lf 121510330671253)) (node (lf 25233924214) (lf 111061412429856) (lf 25233924214) (lf 25233924214))) (node (node (lf 3288473613) (lf 1144039658134208523) (lf 3288473613) (lf 3288473613)) (node (lf 532509) (lf 963880277192048712) (lf 532509) (lf 532509)) (node (lf 1826911) (lf 1103496269726875696) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 7453376426261984362564) (lf 3211553) (lf 3211553))) (node (node (lf 12416458901) (lf 125351036878888) (lf 12416458901) (lf 12416458901)) (node (lf 118211393167559) (lf 1117024657037197388) (lf 118211393167559) (lf 118211393167559)) (node (lf 195719848542244) (lf 882806691161735176) (lf 195719848542244) (lf 195719848542244)) (lf 3277151)) (node (node (lf 53330676293661) (lf 139646432968756) (lf 53330676293661) (lf 53330676293661)) (node (lf 7449862223) (lf 9371972933313251541088) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735759) (lf 84672327663636) (lf 140203907735759) (lf 140203907735759)) (lf 1116978478555529244)))) (node (node (node (node (lf 155659) (lf 109960491499572) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 136347495530548) (lf 11208532131) (lf 11208532131)) (node (lf 62128917192777) (lf 9372063014101892137072) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107185) (lf 114359142055956) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1138699) (lf 119852807847947) (lf 1138699) (lf 1138699)) (node (lf 11879702695) (lf 131948912148544) (lf 11879702695) (lf 11879702695)) (node (lf 1108007568553951382) (lf 1103496268250480666) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204243271870) (lf 114360350015526) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1543675923) (lf 1053928081825628188) (lf 1543675923) (lf 1543675923)) (node (lf 5033730115) (lf 9150566955237920948296) (lf 5033730115) (lf 5033730115)) (node (lf 140202699612367) (lf 16443277380) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309873) (lf 130855440597066) (lf 3309873) (lf 3309873))) (node (node (lf 14698111123) (lf 116553870311464) (lf 14698111123) (lf 14698111123)) (node (lf 48933703852041) (lf 9371972926716181774420) (lf 48933703852041) (lf 48933703852041)) (node (lf 1108016365720846502) (lf 122054918258696) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3457387))) (node (node (node (lf 1597579) (lf 126452897726516) (lf 1597579) (lf 1597579)) (node (lf 10847144907794660253702) (lf 1080981565829988404) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1080987069898670224) (lf 1103463281961631756) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007267) (lf 111060741341206) (lf 2007267) (lf 2007267))) (node (node (lf 10537246853) (lf 1144030862645379156) (lf 10537246853) (lf 10537246853)) (node (lf 16174686383) (lf 1053959967663112256) (lf 16174686383) (lf 16174686383)) (node (lf 12691900407449987481672) (lf 1103512761327796256) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3260681) (lf 882802289893998640) (lf 3260681) (lf 3260681))) (node (node (lf 14295408787) (lf 7822320292945868685340) (lf 14295408787) (lf 14295408787)) (node (lf 55530505183301) (lf 9372062992111659581512) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457315872) (lf 16443490398) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3293511)) (node (node (lf 720662262378037388) (lf 1053959967663112232) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 99740291179273090748661770) (lf 8412724221582542372950) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129207851638955) (lf 6051252709085342334988) (lf 129207851638955) (lf 129207851638955)) (lf 3424633))) (node (node (node (lf 9463472261) (lf 109960491499584) (lf 9463472261) (lf 9463472261)) (node (lf 1433771) (lf 1035953265466703924) (lf 1433771) (lf 1433771)) (node (lf 14698569923) (lf 1103512759985618956) (lf 14698569923) (lf 14698569923)) (node (lf 17114800375) (lf 108861986488346) (lf 17114800375) (lf 17114800375))) (node (node (lf 1433739) (lf 1144034161180262490) (lf 1433739) (lf 1433739)) (node (lf 135252682408102) (lf 1080989262411497536) (lf 135252682408102) (lf 135252682408102)) (node (lf 999920078253867210) (lf 1103490771497566246) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195157) (lf 13557497930) (lf 3195157) (lf 3195157))) (node (node (lf 1302679) (lf 9150593952646429409308) (lf 1302679) (lf 1302679)) (node (lf 8412670170696942895236) (lf 1080983764853276748) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772459235) (lf 675614716802023432) (lf 15772459235) (lf 15772459235)) (lf 3424597)) (node (node (lf 10805829787) (lf 1144050653250650152) (lf 10805829787) (lf 10805829787)) (node (lf 1495237412451287052) (lf 8412724223781565628506) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826572574799) (lf 108861046964236) (lf 69826572574799) (lf 69826572574799)) (lf 85770966990876))) (node (node (node (lf 1122439) (lf 126452897726528) (lf 1122439) (lf 1122439)) (node (lf 129754184630436) (lf 954873077803057216) (lf 129754184630436) (lf 129754184630436)) (node (lf 9003002017000365523092) (lf 1103512760522489876) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905708437688) (lf 122056528871456) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5435957257) (lf 1144046255204073483) (lf 5435957257) (lf 5435957257)) (node (lf 1432179870104141854) (lf 1117002666804346952) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 69825498701903) (lf 134703463465030) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195173) (lf 936856480538820676) (lf 3195173) (lf 3195173))) (node (node (lf 87970997764232) (lf 136347495333928) (lf 87970997764232) (lf 87970997764232)) (node (lf 127008023109831) (lf 8265105231896812109908) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307497435301) (lf 12349145096) (lf 130307497435301) (lf 130307497435301)) (lf 3408225)) (node (node (lf 10625756967207516225552) (lf 981894675969933364) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 16040730831) (lf 9371999954911015813216) (lf 16040730831) (lf 16040730831)) (node (lf 131407411994799) (lf 87970862596116) (lf 131407411994799) (lf 131407411994799)) (lf 9328558120)))) (node (node (node (node (lf 548899) (lf 116557561364532) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 1008922871206674484) (lf 15235080355) (lf 15235080355)) (node (lf 101553901350691461298487312) (lf 1103469878763061256) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507124990128) (lf 130851816718356) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 614411) (lf 136348502523980) (lf 614411) (lf 614411)) (node (lf 12819226795) (lf 981901273039798336) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348821) (lf 1103473178908606496) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162371) (lf 130853024677926) (lf 3162371) (lf 3162371))) (node (node (lf 10403094675) (lf 900805692213428252) (lf 10403094675) (lf 10403094675)) (node (lf 14161584323) (lf 9150593976835685220424) (lf 14161584323) (lf 14161584323)) (node (lf 9371954918371161194702) (lf 1103503967784779846) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3162431) (lf 14898937944) (lf 3162431) (lf 3162431))) (node (node (lf 18143888236557) (lf 128649974612008) (lf 18143888236557) (lf 18143888236557)) (node (lf 114912455614601) (lf 9371981933915436531796) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870067985174806694) (lf 7231790286609372577804) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342703))) (node (node (node (lf 7158066364012550996100) (lf 128651921014836) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 1026940568519524404) (lf 15503581351) (lf 15503581351)) (node (lf 5839167571) (lf 1103472078054785036) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 10067050518) (lf 1859795) (lf 1859795))) (node (node (lf 385041) (lf 1008923973335646294) (lf 385041) (lf 385041)) (node (lf 29140480991253) (lf 1008926169741606976) (lf 29140480991253) (lf 29140480991253)) (node (lf 1558297154224275482) (lf 1103489671851704356) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195149) (lf 936845485422542896) (lf 3195149) (lf 3195149))) (node (node (lf 14295408773) (lf 1116978477548535836) (lf 14295408773) (lf 14295408773)) (node (lf 97926090784102505085681668) (lf 1035944469373550668) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025212065) (lf 5903588682303826657288) (lf 123710025212065) (lf 123710025212065)) (lf 3195211)) (node (node (lf 990879889489035404) (lf 1117012562409111592) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 129207314768067) (lf 9371954913417183887446) (lf 129207314768067) (lf 129207314768067)) (node (lf 1062978719843958954) (lf 91268860657676) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3539321))) (node (node (node (lf 10000375941) (lf 116553870213131) (lf 10000375941) (lf 10000375941)) (node (lf 11745452195) (lf 1144039658134208564) (lf 11745452195) (lf 11745452195)) (node (lf 48933972369477) (lf 1103472078591655956) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114783975) (lf 90170691190816) (lf 17114783975) (lf 17114783975))) (node (node (lf 1695879) (lf 1053965465221333003) (lf 1695879) (lf 1695879)) (node (lf 2039993) (lf 1117019159478976576) (lf 2039993) (lf 2039993)) (node (lf 999919527894007962) (lf 16443031590) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227927) (lf 1507416) (lf 3227927) (lf 3227927))) (node (node (lf 14429708439) (lf 9372062967922403770396) (lf 14429708439) (lf 14429708439)) (node (lf 56630687899719) (lf 1080989262411497548) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007363) (lf 693629115311538184) (lf 15504007363) (lf 15504007363)) (lf 3178841)) (node (node (lf 10671579287) (lf 117653516058676) (lf 10671579287) (lf 10671579287)) (node (lf 5436465223) (lf 9150593986731289870426) (lf 5436465223) (lf 5436465223)) (node (lf 110621361578709332567638062) (lf 999876089399148556) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 85770967187484))) (node (node (node (lf 1122313) (lf 131948912050187) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 1026930672914726976) (lf 1433647) (lf 1433647)) (node (lf 52232775720983) (lf 134702523662358) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007261) (lf 8191246171619522560036) (lf 2007261) (lf 2007261))) (node (node (lf 9731940489) (lf 85766202261532) (lf 9731940489) (lf 9731940489)) (node (lf 2089151) (lf 8265096218100487585864) (lf 2089151) (lf 2089151)) (node (lf 105784551419033653416149022) (lf 134705074077790) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260711) (lf 122058944790596) (lf 3260711) (lf 3260711))) (node (node (lf 101165808386184) (lf 116553870213160) (lf 101165808386184) (lf 101165808386184)) (node (lf 8486466157489772093574) (lf 9150548947436481200212) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9003074083391570215076) (lf 882780299661443080) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375461)) (node (node (lf 15100813471) (lf 1053952271081603124) (lf 15100813471) (lf 15100813471)) (node (lf 14966972615) (lf 8634112179761805312100) (lf 14966972615) (lf 14966972615)) (node (lf 140203773452463) (lf 104463537258516) (lf 140203773452463) (lf 140203773452463)) (lf 5100601355)))) (node (node (node (node (lf 1204357) (lf 119855827861556) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 1080980466318344244) (lf 55528894308389) (lf 55528894308389)) (node (lf 132506252353743) (lf 134702523547656) (lf 132506252353743) (lf 132506252353743)) (node (lf 974947) (lf 96767089967126) (lf 974947) (lf 974947))) (node (node (lf 1663115) (lf 1008922873824018516) (lf 1663115) (lf 1663115)) (node (lf 16040583343) (lf 1053958868151468096) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769431) (lf 1103486373048336416) (lf 66526963769431) (lf 66526963769431)) (node (lf 3318163) (lf 11409227818) (lf 3318163) (lf 3318163))) (node (node (lf 14161240211) (lf 981870486714056732) (lf 14161240211) (lf 14161240211)) (node (lf 15235342531) (lf 8634112164368642523208) (lf 15235342531) (lf 15235342531)) (node (lf 9371954918370892693662) (lf 16443326538) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3547567)) (node (node (lf 2214830101) (lf 981901273039798312) (lf 2214830101) (lf 2214830101)) (node (lf 936859236700815496) (lf 9150666041026793046100) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1630363545429098538) (lf 81373255860236) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3457393))) (node (node (node (lf 2483101701) (lf 131950724382772) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663433) (lf 1117012562409111604) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107586579) (lf 1103486371706159116) (lf 6107586579) (lf 6107586579)) (node (lf 2007253) (lf 6125039693076896153626) (lf 2007253) (lf 2007253))) (node (node (lf 647215) (lf 1117010364392734806) (lf 647215) (lf 647215)) (node (lf 12819308695) (lf 1117012562409111616) (lf 12819308695) (lf 12819308695)) (node (lf 122610379350219) (lf 134701180977188) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326221) (lf 122057602613296) (lf 3326221) (lf 3326221))) (node (node (lf 1252017190627065862) (lf 8265096193911231774748) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 125908377182403) (lf 1144030862041055308) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709958095008) (lf 5682263782215928414216) (lf 123709958095008) (lf 123709958095008)) (lf 3457357)) (node (node (lf 4228128799) (lf 1080990361923141672) (lf 4228128799) (lf 4228128799)) (node (lf 1053962173196812426) (lf 9150611998930776129622) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1941739) (lf 96766418878476) (lf 1941739) (lf 1941739)) (lf 3359103))) (node (node (node (lf 13221666949) (lf 117657073008704) (lf 13221666949) (lf 13221666949)) (node (lf 11879669901) (lf 1144040757645852724) (lf 11879669901) (lf 11879669901)) (node (lf 1531272257522515988) (lf 1103486372243030036) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023655) (lf 999900283084193824) (lf 2023655) (lf 2023655))) (node (node (lf 7600842271574581133446) (lf 1144037459110920203) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12752076954) (lf 1144042956669141056) (lf 12752076954) (lf 12752076954)) (node (lf 15101305045) (lf 134701583630378) (lf 15101305045) (lf 15101305045)) (node (lf 3162395) (lf 111063425695806) (lf 3162395) (lf 3162395))) (node (node (lf 10805764233) (lf 116553870114856) (lf 10805764233) (lf 10805764233)) (node (lf 98531217821735768226848774) (lf 1117019159478976588) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8634112179769926238370) (lf 87970057289736) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391835)) (node (node (lf 14966579351) (lf 126450682822708) (lf 14966579351) (lf 14966579351)) (node (lf 6375989323) (lf 9371981937213971415130) (lf 6375989323) (lf 6375989323)) (node (lf 132507192090799) (lf 82473304375316) (lf 132507192090799) (lf 132507192090799)) (lf 963856091224653852))) (node (node (node (lf 9740205138888510980100) (lf 139646432968711) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 1117002666804314176) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151174) (lf 134700241453078) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826438225983) (lf 130852890460196) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805715081) (lf 900805692213329948) (lf 10805715081) (lf 10805715081)) (node (lf 17114325151) (lf 9371900862525073948744) (lf 17114325151) (lf 17114325151)) (node (lf 123710025162959) (lf 1103496270666399806) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522857) (lf 999907975236354118) (lf 3522857) (lf 3522857))) (node (node (lf 87421711769747) (lf 126450682822696) (lf 87421711769747) (lf 87421711769747)) (node (lf 48933166964805) (lf 9150566961834990714964) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400242012121219142) (lf 8191246156226359771144) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3506533)) (node (node (lf 15100813457) (lf 116553870311476) (lf 15100813457) (lf 15100813457)) (node (lf 1712209) (lf 9371999957110039068772) (lf 1712209) (lf 1712209)) (node (lf 9372026984762365821102) (lf 882786896731209748) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 123151745089547))))) (node (node (node (node (node (lf 155653) (lf 4295393291) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 126450682921012) (lf 2886000675) (lf 2886000675)) (node (lf 62128917192781) (lf 9372063008604333998182) (lf 62128917192781) (lf 62128917192781)) (node (lf 202317723713616) (lf 7674755343157132083220) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 13490004101) (lf 1144024264971190279) (lf 13490004101) (lf 13490004101)) (node (lf 7449468967) (lf 123151745384512) (lf 7449468967) (lf 7449468967)) (node (lf 122609976533143) (lf 1103473178505953306) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310257855) (lf 108862791794726) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14027202705) (lf 1008892084880834588) (lf 14027202705) (lf 14027202705)) (node (lf 1441187619047604256) (lf 9371909869724328706120) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 122610245099727) (lf 1103496271069052996) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178801) (lf 999910174259609674) (lf 3178801) (lf 3178801))) (node (node (lf 14698127515) (lf 954873077803057192) (lf 14698127515) (lf 14698127515)) (node (lf 48933703852101) (lf 8634103163766457532500) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407143297191) (lf 114358336749576) (lf 131407143297191) (lf 131407143297191)) (lf 3359083))) (node (node (node (lf 1597575) (lf 125353386082356) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 1026938369496236084) (lf 1368103) (lf 1368103)) (node (lf 1080987069898670280) (lf 1103503963624030216) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 679987) (lf 104463671476246) (lf 679987) (lf 679987))) (node (node (lf 9887797112474236461066) (lf 1117009264881107028) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 62126769446953) (lf 1008923970718318656) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526963769417) (lf 134700912541728) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178761) (lf 12349472816) (lf 3178761) (lf 3178761))) (node (node (lf 10182981046450943836164) (lf 1080949679992602652) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 55530236715075) (lf 9371999941716876279880) (lf 55530236715075) (lf 55530236715075)) (node (lf 53332689952801) (lf 1103512764549021776) (lf 53332689952801) (lf 53332689952801)) (lf 3211591)) (node (node (lf 121506572230805) (lf 1144030862041055272) (lf 121506572230805) (lf 121506572230805)) (node (lf 58829174317131) (lf 8634058128869695373398) (lf 58829174317131) (lf 58829174317131)) (node (lf 131407411962059) (lf 7305604284502109274124) (lf 131407411962059) (lf 131407411962059)) (lf 3252619))) (node (node (node (lf 2483200005) (lf 139647037456436) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 1080987063388209204) (lf 1400875) (lf 1400875)) (node (lf 14698602707) (lf 134699570364428) (lf 14698602707) (lf 14698602707)) (node (lf 8523800679) (lf 101165405241370) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433745) (lf 1053962166686400523) (lf 1433745) (lf 1433745)) (node (lf 12819161239) (lf 1117015860944044096) (lf 12819161239) (lf 12819161239)) (node (lf 122610245066907) (lf 134702523793446) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 108863999901766) (lf 3293455) (lf 3293455))) (node (node (lf 10671546515) (lf 9150548916650155622428) (lf 10671546515) (lf 10671546515)) (node (lf 1026937276696404162) (lf 1117010363385823308) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7181475939) (lf 666607517547266056) (lf 7181475939) (lf 7181475939)) (lf 3342673)) (node (node (lf 4228112407) (lf 1144042956669141032) (lf 4228112407) (lf 4228112407)) (node (lf 44535388872717) (lf 9150666042126304673878) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856929895) (lf 12349177868) (lf 62129856929895) (lf 62129856929895)) (lf 3506559))) (node (node (node (lf 188423) (lf 123151745286155) (lf 188423) (lf 188423)) (node (lf 15906250917) (lf 1144046255204073524) (lf 15906250917) (lf 15906250917)) (node (lf 1098999269653364932) (lf 134700107235348) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 206716307161176) (lf 114359947362336) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5435957261) (lf 1080992560946429963) (lf 5435957261) (lf 5435957261)) (node (lf 434205) (lf 981894675969966152) (lf 434205) (lf 434205)) (node (lf 53332690034775) (lf 134701986283568) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244321) (lf 7674737355146901635140) (lf 3244321) (lf 3244321))) (node (node (lf 12416360585) (lf 126450682724392) (lf 12416360585) (lf 12416360585)) (node (lf 127007486189767) (lf 1144046255204073548) (lf 127007486189767) (lf 127007486189767)) (node (lf 1603336999258325028) (lf 891813890416492552) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3318163)) (node (node (lf 10625612834976808796176) (lf 109956263641140) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14027448523) (lf 8855473106447699329120) (lf 14027448523) (lf 14027448523)) (node (lf 140203907735727) (lf 6051252713483388846100) (lf 140203907735727) (lf 140203907735727)) (lf 1116978478823964700)))) (node (node (node (node (lf 548875) (lf 5100699659) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 139646433067060) (lf 11476967587) (lf 11476967587)) (node (lf 62128917192721) (lf 1103458883646619656) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507191877809) (lf 999880487445659668) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 106507) (lf 123151745384459) (lf 106507) (lf 106507)) (node (lf 12819243183) (lf 136347495530560) (lf 12819243183) (lf 12819243183)) (node (lf 1108003719927611542) (lf 134700509888538) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204243140798) (lf 999890383050309670) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1812111379) (lf 1080949679992504348) (lf 1812111379) (lf 1812111379)) (node (lf 5033746499) (lf 9371927884122838220872) (lf 5033746499) (lf 5033746499)) (node (lf 140202699612319) (lf 1103512763743715396) (lf 140202699612319) (lf 140202699612319)) (node (lf 3391797) (lf 13959364688) (lf 3391797) (lf 3391797))) (node (node (lf 8043492070650799079562) (lf 119852807847976) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12101460473106039095364) (lf 8634112170965712289876) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1071983720075411622) (lf 130851011411976) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3506539))) (node (node (node (lf 1335443) (lf 126450682724363) (lf 1335443) (lf 1335443)) (node (lf 10847144907794593103878) (lf 1117010363385823284) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8855446076609906933904) (lf 1103464381473275916) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2007251) (lf 936831191771381782) (lf 2007251) (lf 2007251))) (node (node (lf 702640716170477700) (lf 1144030862041055243) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16174686353) (lf 1080981565829988416) (lf 16174686353) (lf 16174686353)) (node (lf 1794139) (lf 1103473179177041956) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 891809489148756016) (lf 3293449) (lf 3293449))) (node (node (lf 117108525670547) (lf 8265042150715703230492) (lf 117108525670547) (lf 117108525670547)) (node (lf 55531042054213) (lf 963886874261880908) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457250336) (lf 16443621486) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3342663)) (node (node (lf 990879889489084564) (lf 1117010363385823272) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 99740291233317385788735498) (lf 8486511197877514797142) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071986469458690250) (lf 6125039685380314759180) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3449251))) (node (node (node (lf 10000343173) (lf 9060319296) (lf 10000343173) (lf 10000343173)) (node (lf 1400995) (lf 1053967664244621364) (lf 1400995) (lf 1400995)) (node (lf 14698569875) (lf 1103464382010146836) (lf 14698569875) (lf 14698569875)) (node (lf 16712130791) (lf 114359544709146) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695883) (lf 1144034160575987723) (lf 1695883) (lf 1695883)) (node (lf 135252682408086) (lf 1117018059967332416) (lf 135252682408086) (lf 135252682408086)) (node (lf 999920078253867162) (lf 1103496269055787046) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227925) (lf 114361558040656) (lf 3227925) (lf 3227925))) (node (node (lf 14429708439) (lf 9371954881531346681884) (lf 14429708439) (lf 14429708439)) (node (lf 1026937276495052932) (lf 1080987063388209228) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369789635) (lf 8191029983444245594120) (lf 15369789635) (lf 15369789635)) (lf 3473749)) (node (node (lf 10805829783) (lf 109955995140148) (lf 10805829783) (lf 10805829783)) (node (lf 1495239061920055308) (lf 8486511200076538052698) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826438324327) (lf 909804096448970764) (lf 69826438324327) (lf 69826438324327)) (lf 85770967089180))) (node (node (node (lf 1237127) (lf 126450682822667) (lf 1237127) (lf 1237127)) (node (lf 129754184630412) (lf 963880277192015936) (lf 129754184630412) (lf 129754184630412)) (node (lf 1098999269653250196) (lf 1103469879702585366) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905708437688) (lf 91270471270436) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3288604689) (lf 1144050653854679160) (lf 3288604689) (lf 3288604689)) (node (lf 1432213954964602910) (lf 1144024264971223112) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 69825498701855) (lf 134703731900490) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162407) (lf 114362363281476) (lf 3162407) (lf 3162407))) (node (node (lf 101165808402580) (lf 139646432870440) (lf 101165808402580) (lf 101165808402580)) (node (lf 7896134315035445444742) (lf 8412679184486756958292) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1099008066820260036) (lf 104462731952136) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3440993)) (node (node (lf 10625756967207516209168) (lf 1008916274136809524) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 13893198023) (lf 9150666047623862812768) (lf 13893198023) (lf 13893198023)) (node (lf 140203773485263) (lf 91269397528596) (lf 140203773485263) (lf 140203773485263)) (lf 9060220968)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117656804573236) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 1026937269984591924) (lf 15235113123) (lf 15235113123)) (node (lf 101553901350691461298454544) (lf 1103472077786349576) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1085498367919390896) (lf 84672461881366) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1155211) (lf 136348770959436) (lf 1155211) (lf 1155211)) (node (lf 16040452267) (lf 1008922871206674496) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603593) (lf 1103475377931894816) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227907) (lf 12349423658) (lf 3227907) (lf 3227907))) (node (node (lf 14161191059) (lf 85767007764508) (lf 14161191059) (lf 14161191059)) (node (lf 15235326147) (lf 9371954905720602493000) (lf 15235326147) (lf 15235326147)) (node (lf 8265145767599913156766) (lf 16443293766) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3309887) (lf 1071978764487606360) (lf 3309887) (lf 3309887))) (node (node (lf 15944730714125) (lf 136347495530536) (lf 15944730714125) (lf 15944730714125)) (node (lf 114912455598217) (lf 8855491114249139077204) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 7305577262904345001996) (lf 1925227) (lf 1925227)) (lf 3375473))) (node (node (node (lf 1089541) (lf 128649974415371) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 1035947767908483124) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107603027) (lf 1103473177566429196) (lf 6107603027) (lf 6107603027)) (node (lf 135256306630866) (lf 122055857782806) (lf 135256306630866) (lf 135256306630866))) (node (node (lf 647185) (lf 1026938369496236043) (lf 647185) (lf 647185)) (node (lf 3557072917) (lf 1026940568519524416) (lf 3557072917) (lf 3557072917)) (node (lf 1558297154224209946) (lf 1103490771363348516) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244301) (lf 114361021104176) (lf 3244301) (lf 3244301))) (node (node (lf 117108525670533) (lf 1144000075715411996) (lf 117108525670533) (lf 117108525670533)) (node (lf 97926681115941660810297348) (lf 1053958868151468108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025113761) (lf 7674476113383164837896) (lf 123710025113761) (lf 123710025113761)) (lf 3244363)) (node (node (lf 1302559) (lf 1053965465221333032) (lf 1302559) (lf 1302559)) (node (lf 981897982089117834) (lf 8486529212276024311894) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1071985919098699946) (lf 828755799320117260) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 116557561364544) (lf 11074117765) (lf 11074117765)) (node (lf 15772016811) (lf 1053968763756265524) (lf 15772016811) (lf 15772016811)) (node (lf 48933972369429) (lf 1103473178103300116) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114783959) (lf 91270202834976) (lf 17114783959) (lf 17114783959))) (node (node (lf 1433759) (lf 1080987063388209163) (lf 1433759) (lf 1433759)) (node (lf 12819194011) (lf 1144040757645852736) (lf 12819194011) (lf 12819194011)) (node (lf 15101305051) (lf 1103478677137915946) (lf 15101305051) (lf 15101305051)) (node (lf 3277079) (lf 14899675230) (lf 3277079) (lf 3277079))) (node (node (lf 10805764245) (lf 4295393320) (lf 10805764245) (lf 10805764245)) (node (lf 98530627489893313900199942) (lf 1117018059967332428) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007331) (lf 7305631303900850290696) (lf 15504007331) (lf 15504007331)) (lf 3277145)) (node (node (lf 12819095707) (lf 119852807749684) (lf 12819095707) (lf 12819095707)) (node (lf 6376005711) (lf 8634103167064992415834) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090855) (lf 9395961868) (lf 132507192090855) (lf 132507192090855)) (lf 85766202163211))) (node (node (node (lf 40134925950981) (lf 136348502523968) (lf 40134925950981) (lf 40134925950981)) (node (lf 3288719403) (lf 1035937872303685696) (lf 3288719403) (lf 3288719403)) (node (lf 48934106488855) (lf 1103489670912180246) (lf 48934106488855) (lf 48934106488855)) (node (lf 1941725) (lf 114360215797796) (lf 1941725) (lf 1941725))) (node (node (lf 10805715085) (lf 1035913683047612444) (lf 10805715085) (lf 10805715085)) (node (lf 17114325167) (lf 8412670170690432434248) (lf 17114325167) (lf 17114325167)) (node (lf 123710025195735) (lf 2007224) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309863) (lf 111063962566726) (lf 3309863) (lf 3309863))) (node (node (lf 1269787) (lf 117653516058664) (lf 1269787) (lf 1269787)) (node (lf 8486466157489704943750) (lf 9371909876321398472788) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1099008066820014244) (lf 107761266884616) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3391845)) (node (node (lf 10805813393) (lf 1080973869248479284) (lf 10805813393) (lf 10805813393)) (node (lf 16040714439) (lf 8855473108646722584676) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762366017742) (lf 7305793440084505690132) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 116557292929064)))) (node (node (node (node (lf 1335429) (lf 119852807651339) (lf 1335429) (lf 1335429)) (node (lf 10773132748219717271556) (lf 1117009263874179124) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 132506252353737) (lf 1103489669972656136) (lf 132506252353737) (lf 132506252353737)) (node (lf 974931) (lf 891813891356016662) (lf 974931) (lf 974931))) (node (node (lf 1155085) (lf 1026937269984591883) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1080980466318344256) (lf 1450033) (lf 1450033)) (node (lf 66526426882121) (lf 1103489671583268896) (lf 66526426882121) (lf 66526426882121)) (node (lf 3350935) (lf 122057199960106) (lf 3350935) (lf 3350935))) (node (node (lf 945840594210685075) (lf 1008892084880932892) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 14161633475) (lf 8855473093253559795784) (lf 14161633475) (lf 14161633475)) (node (lf 9371950412022486253726) (lf 1103512764146368586) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3195205)) (node (node (lf 1946329101) (lf 1008922871206674472) (lf 1946329101) (lf 1946329101)) (node (lf 110514207752328) (lf 9372026969911710318676) (lf 110514207752328) (lf 110514207752328)) (node (lf 1630363545428901930) (lf 82472767504396) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3482023))) (node (node (node (lf 4630585349) (lf 136347495333895) (lf 4630585349) (lf 4630585349)) (node (lf 26940786647049) (lf 1144034160575987764) (lf 26940786647049) (lf 26940786647049)) (node (lf 14430150867) (lf 1103489670241091596) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 7305631313796454940698) (lf 2023543) (lf 2023543))) (node (node (lf 81605370723245044590002182) (lf 1144031962157006934) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16577454265) (lf 1144034160575987776) (lf 16577454265) (lf 16577454265)) (node (lf 122610379350171) (lf 1103503965503078436) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162383) (lf 12752191550) (lf 3162383) (lf 3162383))) (node (node (lf 10256777031044682629126) (lf 8412670146501176623132) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 125908377215173) (lf 981902372551442508) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709957996704) (lf 5903624711100845686792) (lf 123709957996704) (lf 123709957996704)) (lf 3490125)) (node (node (lf 6375612447) (lf 1117019159478976552) (lf 6375612447) (lf 6375612447)) (node (lf 8634058124478159274122) (lf 9371972927815693402198) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177957) (lf 909828289194442764) (lf 16175177957) (lf 16175177957)) (lf 3383707))) (node (node (node (lf 13221798021) (lf 119852807749639) (lf 13221798021) (lf 13221798021)) (node (lf 15906250923) (lf 1080992560946430004) (lf 15906250923) (lf 15906250923)) (node (lf 1531270608053633044) (lf 1103489670777962516) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023639) (lf 12349341728) (lf 2023639) (lf 2023639))) (node (node (lf 1187857) (lf 1053967664244621323) (lf 1187857) (lf 1187857)) (node (lf 1392794) (lf 1117024657037197376) (lf 1392794) (lf 1392794)) (node (lf 15101304989) (lf 16443064362) (lf 15101304989) (lf 15101304989)) (node (lf 3195163) (lf 114361960628286) (lf 3195163) (lf 3195163))) (node (node (lf 12416458903) (lf 117653515960360) (lf 12416458903) (lf 12416458903)) (node (lf 98531217821735768159698950) (lf 1144040757645852748) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876069) (lf 90169080578056) (lf 1876069) (lf 1876069)) (lf 3440987)) (node (node (lf 14966841503) (lf 128649974513716) (lf 14966841503) (lf 14966841503)) (node (lf 7449731147) (lf 8855491117547673960538) (lf 7449731147) (lf 7449731147)) (node (lf 140203907735783) (lf 6051225691885624573972) (lf 140203907735783) (lf 140203907735783)) (lf 1008892084880637959))) (node (node (node (lf 79791760605864921497911300) (lf 139647037456448) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154468903) (lf 1144024264971190336) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151126) (lf 1103503964563554326) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1720444884563640414) (lf 96768163708966) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 11879456905) (lf 85767007666204) (lf 11879456905) (lf 11879456905)) (node (lf 4362592305) (lf 8043744296414825070664) (lf 4362592305) (lf 4362592305)) (node (lf 140202833862871) (lf 134702925807678) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162411) (lf 13288276038) (lf 3162411) (lf 3162411))) (node (node (lf 10671595675) (lf 128649974513704) (lf 10671595675) (lf 10671595675)) (node (lf 40136939708425) (lf 8412724220483030745172) (lf 40136939708425) (lf 40136939708425)) (node (lf 13208400242012121219110) (lf 108860778528776) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359079)) (node (node (lf 1008894837821505680) (lf 117653516156980) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 62127843434573) (lf 9372026978707803340900) (lf 62127843434573) (lf 62127843434573)) (node (lf 9372026984762097385646) (lf 7674737328758622568468) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 128649974317063))))) (node (node (node (node (node (lf 286725) (lf 109960223064116) (lf 286725) (lf 286725)) (node (lf 3422871587) (lf 128649974612020) (lf 3422871587) (lf 3422871587)) (node (lf 53331750395921) (lf 9150666053121420951658) (lf 53331750395921) (lf 53331750395921)) (node (lf 202317723713584) (lf 111060607123476) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 13490069641) (lf 1144024265575612488) (lf 13490069641) (lf 13490069641)) (node (lf 7449600047) (lf 125351037075520) (lf 7449600047) (lf 7449600047)) (node (lf 1108007568553951430) (lf 134702523695130) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140203773386943) (lf 111061815083046) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 7674638256168252833928) (lf 1026906483658752028) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1597507) (lf 8265123239698251857992) (lf 1597507) (lf 1597507)) (node (lf 140202699612375) (lf 134703328460868) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211569) (lf 13556711498) (lf 3211569) (lf 3211569))) (node (node (lf 10671579283) (lf 1026930672914726952) (lf 10671579283) (lf 10671579283)) (node (lf 44535120437257) (lf 8855464092651374805076) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805189808295) (lf 999873890375893000) (lf 135805189808295) (lf 135805189808295)) (lf 3391851))) (node (node (node (lf 1204363) (lf 125351036878859) (lf 1204363) (lf 1204363)) (node (lf 10846892702916925472774) (lf 1035945568885194804) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1008921229322158224) (lf 16442785800) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1666396739890462770) (lf 107762206408726) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 9887797112474035109892) (lf 1117009265149542484) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11215908654132681310224) (lf 1026938369496236096) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12691792317210438565960) (lf 1103503965234642976) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3211529) (lf 104465416306736) (lf 3211529) (lf 3211529))) (node (node (lf 10182981059645083369476) (lf 1116978477548437532) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 55530505150531) (lf 9150666034429723279432) (lf 55530505150531) (lf 55530505150531)) (node (lf 53332287299617) (lf 134705073340504) (lf 53332287299617) (lf 53332287299617)) (lf 3227975)) (node (node (lf 121506572230797) (lf 1008923970718318632) (lf 121506572230797) (lf 121506572230797)) (node (lf 58829979623499) (lf 8855419057754612645974) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962027) (lf 7453178237092054122508) (lf 131407411962027) (lf 131407411962027)) (lf 3375481))) (node (node (node (lf 4630683653) (lf 139646432870411) (lf 4630683653) (lf 4630683653)) (node (lf 1342097980609806346) (lf 1117015860944044084) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14430134467) (lf 1103503963892465676) (lf 14430134467) (lf 14430134467)) (node (lf 8523800663) (lf 999900282681540634) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695889) (lf 1080983764853276683) (lf 1695889) (lf 1695889)) (node (lf 16577454231) (lf 1144037459110920256) (lf 16577454231) (lf 16577454231)) (node (lf 122610245001371) (lf 1103486373450989606) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 13289062470) (lf 3326223) (lf 3326223))) (node (node (lf 1237139) (lf 9150566931048665137180) (lf 1237139) (lf 1237139)) (node (lf 954873085387358340) (lf 1144031961552699468) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7181492323) (lf 81372987424776) (lf 7181492323) (lf 7181492323)) (lf 3375445)) (node (node (lf 6375596055) (lf 1117024657037197352) (lf 6375596055) (lf 6375596055)) (node (lf 1495239061920104516) (lf 9372026971011221946454) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 69826572574827) (lf 104463000387596) (lf 69826572574827) (lf 69826572574827)) (lf 9060220939))) (node (node (node (lf 319495) (lf 125351036977159) (lf 319495) (lf 319495)) (node (lf 15906152589) (lf 1144050653250650164) (lf 15906152589) (lf 15906152589)) (node (lf 1098999269653364884) (lf 1103503964429336596) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 25233924184) (lf 999887084515426336) (lf 25233924184) (lf 25233924184))) (node (node (lf 2214731785) (lf 1117021359777448042) (lf 2214731785) (lf 2214731785)) (node (lf 1564735) (lf 1026930672914759752) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 16443113520) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277089) (lf 891820484265033796) (lf 3277089) (lf 3277089))) (node (node (lf 12416458889) (lf 128649974415400) (lf 12416458889) (lf 12416458889)) (node (lf 127008023060679) (lf 1144050653250650188) (lf 127008023060679) (lf 127008023060679)) (node (lf 195719848296484) (lf 936849886690279432) (lf 195719848296484) (lf 195719848296484)) (lf 3342687)) (node (node (lf 10625756950164884652048) (lf 954873077803057204) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14027448519) (lf 9371981940512506298464) (lf 14027448519) (lf 14027448519)) (node (lf 140203773485287) (lf 6125039689778361270292) (lf 140203773485287) (lf 140203773485287)) (lf 1144000076319801372)))) (node (node (node (node (lf 286739) (lf 116557292929076) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 963886874261880884) (lf 15235063971) (lf 15235063971)) (node (lf 101553310987325458780586000) (lf 1103463281693196296) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507057660081) (lf 9932832788) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 221195) (lf 125351037075467) (lf 221195) (lf 221195)) (node (lf 16040468655) (lf 139646433067072) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568553853078) (lf 16442933274) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140203706269886) (lf 11140792358) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1812127763) (lf 1116978477548339228) (lf 1812127763) (lf 1812127763)) (node (lf 13356277955) (lf 8412724213885960978504) (lf 13356277955) (lf 13356277955)) (node (lf 140202699579599) (lf 1103496271203270726) (lf 140202699579599) (lf 140202699579599)) (node (lf 3473717) (lf 122059750096976) (lf 3473717) (lf 3473717))) (node (node (lf 1286173) (lf 125351037075496) (lf 1286173) (lf 1286173)) (node (lf 114912455614661) (lf 8855473099850629562452) (lf 114912455614661) (lf 114912455614661)) (node (lf 1108012517094375590) (lf 6051198665889813790732) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3162479))) (node (node (node (lf 1597587) (lf 126453166161972) (lf 1597587) (lf 1597587)) (node (lf 11745419427) (lf 1144031961552699444) (lf 11745419427) (lf 11745419427)) (node (lf 1080987069898621072) (lf 1103466580496564236) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2023651) (lf 114359276273686) (lf 2023651) (lf 2023651))) (node (node (lf 139275) (lf 981902375571374166) (lf 139275) (lf 139275)) (node (lf 131953275027600) (lf 1117010363385823296) (lf 131953275027600) (lf 131953275027600)) (node (lf 52232909840411) (lf 134702523777060) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 108863462883376) (lf 3326217) (lf 3326217))) (node (node (lf 10537312389) (lf 8486403079600620503068) (lf 10537312389) (lf 10537312389)) (node (lf 55531042086981) (lf 1008922871206674508) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401054597152) (lf 5460866824533992112136) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3457353)) (node (node (lf 990879889489084556) (lf 1026940568519524392) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 120410416439491) (lf 8855446079352376918102) (lf 120410416439491) (lf 120410416439491)) (node (lf 1071986469458690218) (lf 7305631306099873546252) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3473785))) (node (node (node (lf 11074084997) (lf 116553870213127) (lf 11074084997) (lf 11074084997)) (node (lf 15771984035) (lf 1080989262411497524) (lf 15771984035) (lf 15771984035)) (node (lf 8043744303020015894674) (lf 1103466581033435156) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130775) (lf 999883785980543002) (lf 16712130775) (lf 16712130775))) (node (node (lf 1302663) (lf 1026943867054456839) (lf 1302663) (lf 1302663)) (node (lf 135252279607446) (lf 1144039658134208576) (lf 135252279607446) (lf 135252279607446)) (node (lf 999920078253801626) (lf 134701315194918) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162391) (lf 13960151120) (lf 3162391) (lf 3162391))) (node (node (lf 1761431) (lf 9150611967044938924060) (lf 1761431) (lf 1761431)) (node (lf 1026937276696404100) (lf 1117015860944044108) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15369789603) (lf 82472499068936) (lf 15369789603) (lf 15369789603)) (lf 3490133)) (node (node (lf 12819112095) (lf 5100798004) (lf 12819112095) (lf 12819112095)) (node (lf 1695823) (lf 8634085152666482901082) (lf 1695823) (lf 1695823)) (node (lf 69826438291535) (lf 111060070252556) (lf 69826438291535) (lf 69826438291535)) (lf 85765396856843))) (node (node (node (lf 1368199) (lf 128649974513675) (lf 1368199) (lf 1368199)) (node (lf 129753781928076) (lf 981894675969933376) (lf 129753781928076) (lf 129753781928076)) (node (lf 1761367) (lf 1103472078725873686) (lf 1761367) (lf 1761367)) (node (lf 16712106168) (lf 96768029491236) (lf 16712106168) (lf 16712106168))) (node (node (lf 5436088337) (lf 1144050654123114616) (lf 5436088337) (lf 5436088337)) (node (lf 1564847) (lf 7896161336625625464904) (lf 1564847) (lf 1564847)) (node (lf 69825364451415) (lf 134704134553680) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211559) (lf 999906875724726340) (lf 3211559) (lf 3211559))) (node (node (lf 101165137297544) (lf 109955995140136) (lf 101165137297544) (lf 101165137297544)) (node (lf 8486430125394151096454) (lf 8634040113371674230868) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1099008066820260004) (lf 7305793433487435923464) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3490145)) (node (node (lf 10805829789) (lf 1026930672914726964) (lf 10805829789) (lf 10805829789)) (node (lf 14966972619) (lf 9372026976508780085344) (lf 14966972619) (lf 14966972619)) (node (lf 140203773485231) (lf 96766955749396) (lf 140203773485231) (lf 140203773485231)) (lf 4295294987)))) (node (node (node (node (lf 1106053) (lf 117653515960331) (lf 1106053) (lf 1106053)) (node (lf 1017906985415508131) (lf 1035944469373550644) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 123709085573321) (lf 1103473177297993736) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507124760752) (lf 8191093041535610290198) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1269899) (lf 139646433067019) (lf 1269899) (lf 1269899)) (node (lf 12819226791) (lf 1026937269984591936) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882133) (lf 1103478676466827296) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260675) (lf 108863060230186) (lf 3260675) (lf 3260675))) (node (node (lf 10403111059) (lf 954848888547180572) (lf 10403111059) (lf 10403111059)) (node (lf 13624729795) (lf 8855464086054305038408) (lf 13624729795) (lf 13624729795)) (node (lf 9371954918371161194654) (lf 1103496271471706186) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3350935) (lf 15972810840) (lf 3350935) (lf 3350935))) (node (node (lf 1946378261) (lf 139646433067048) (lf 1946378261) (lf 1946378261)) (node (lf 114362699792580) (lf 9150639019429028773972) (lf 114362699792580) (lf 114362699792580)) (node (lf 61030076604459) (lf 7453151215494289850380) (lf 61030076604459) (lf 61030076604459)) (lf 3408241))) (node (node (node (lf 872488965) (lf 128652189450292) (lf 872488965) (lf 872488965)) (node (lf 26940786663461) (lf 1053962166686400564) (lf 26940786663461) (lf 26940786663461)) (node (lf 6107619411) (lf 1103478675124649996) (lf 6107619411) (lf 6107619411)) (node (lf 2040053) (lf 130851950936086) (lf 2040053) (lf 2040053))) (node (node (lf 385035) (lf 1035945571099918422) (lf 385035) (lf 385035)) (node (lf 1387137825643986964) (lf 1053962166686400576) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558295504352788506) (lf 1103492970386636836) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260685) (lf 999895880608448560) (lf 3260685) (lf 3260685))) (node (node (lf 954848892909928580) (lf 7896161312436369653788) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 117111478853827) (lf 1080980466318344268) (lf 117111478853827) (lf 117111478853827)) (node (lf 123709890896033) (lf 630578720528236552) (lf 123709890896033) (lf 123709890896033)) (lf 3375437)) (node (node (lf 2214846491) (lf 1117015860944044072) (lf 2214846491) (lf 2214846491)) (node (lf 1053955576127045770) (lf 8634103164865969160278) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175177963) (lf 828759097855049740) (lf 16175177963) (lf 16175177963)) (lf 3219847))) (node (node (node (lf 13221601413) (lf 117656804573248) (lf 13221601413) (lf 13221601413)) (node (lf 15771984035) (lf 1080990361923141684) (lf 15771984035) (lf 15771984035)) (node (lf 48933972254741) (lf 1103475377126588436) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089207) (lf 96767761055776) (lf 2089207) (lf 2089207))) (node (node (lf 1695903) (lf 1117015861950873696) (lf 1695903) (lf 1695903)) (node (lf 1556650) (lf 1080992560946430016) (lf 1556650) (lf 1556650)) (node (lf 14832853205) (lf 134702523826218) (lf 14832853205) (lf 14832853205)) (node (lf 3293463) (lf 15973417070) (lf 3293463) (lf 3293463))) (node (node (lf 10134659209) (lf 109955995041832) (lf 10134659209) (lf 10134659209)) (node (lf 98531217785703672605851654) (lf 1053968763756265548) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772442819) (lf 7674566185375712411656) (lf 15772442819) (lf 15772442819)) (lf 3342681)) (node (node (lf 14966579355) (lf 123151745286196) (lf 14966579355) (lf 14966579355)) (node (lf 7449747535) (lf 8855464095949909688410) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735787) (lf 122055186694156) (lf 140203907735787) (lf 140203907735787)) (lf 85767007469579))) (node (node (node (lf 40134926016521) (lf 136347495432203) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719399) (lf 1053952271081603136) (lf 3288719399) (lf 3288719399)) (node (lf 47834326425623) (lf 1103490770423824406) (lf 47834326425623) (lf 47834326425623)) (node (lf 16376496348) (lf 999889283538681892) (lf 16376496348) (lf 16376496348))) (node (node (lf 11879456909) (lf 1053928081825529884) (lf 11879456909) (lf 11879456909)) (node (lf 17114325151) (lf 8486457146985404858440) (lf 17114325151) (lf 17114325151)) (node (lf 123710025195727) (lf 134706147819630) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408169) (lf 936857580050448454) (lf 3408169) (lf 3408169))) (node (node (lf 10404098780955983101962) (lf 123151745286184) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1646665) (lf 8265123246295321624660) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 7674737322161552801800) (lf 1892455) (lf 1892455)) (lf 3424613)) (node (node (lf 15100813469) (lf 1117002666804314164) (lf 15100813469) (lf 15100813469)) (node (lf 16040845519) (lf 9371981942711529554020) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762366017710) (lf 7453367392674450538516) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 117656804573224)))) (node (node (node (node (lf 1597573) (lf 123154362794036) (lf 1597573) (lf 1597573)) (node (lf 15369281699) (lf 1144030862041055284) (lf 15369281699) (lf 15369281699)) (node (lf 123709085524113) (lf 1103490769484300296) (lf 123709085524113) (lf 123709085524113)) (node (lf 974899) (lf 909828289865531414) (lf 974899) (lf 974899))) (node (node (lf 9887580933094851559428) (lf 1035944471856726100) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35737416622121) (lf 1117009263874179136) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332287332425) (lf 1103490771094913056) (lf 53332287332425) (lf 53332287332425)) (node (lf 3482023) (lf 891813893100847152) (lf 3482023) (lf 3482023))) (node (node (lf 1220629) (lf 1026906483658850332) (lf 1220629) (lf 1220629)) (node (lf 15235375299) (lf 9371981927318366765128) (lf 15235375299) (lf 15235375299)) (node (lf 1843297) (lf 134704133767248) (lf 1843297) (lf 1843297)) (lf 3227973)) (node (node (lf 88521223397517) (lf 1026937269984591912) (lf 88521223397517) (lf 88521223397517)) (node (lf 114362699792520) (lf 9372062998708729348180) (lf 114362699792520) (lf 114362699792520)) (node (lf 1630361895557480490) (lf 6051225687487578062860) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3506545))) (node (node (node (lf 1409392645) (lf 136348502523956) (lf 1409392645) (lf 1409392645)) (node (lf 1333091880732508196) (lf 1026943867054456884) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14698586323) (lf 1103490769752735756) (lf 14698586323) (lf 14698586323)) (node (lf 8523817079) (lf 87971265249306) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187979) (lf 1144031961552699403) (lf 1187979) (lf 1187979)) (node (lf 12416508055) (lf 1026943867054456896) (lf 12416508055) (lf 12416508055)) (node (lf 121510733439179) (lf 16443015204) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211535) (lf 107764488273988) (lf 3211535) (lf 3211535))) (node (node (lf 1252047976952643590) (lf 9150539909450900865052) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 117111478853765) (lf 1008923970718318668) (lf 117111478853765) (lf 117111478853765)) (node (lf 123709823778976) (lf 7231790284410349322248) (lf 123709823778976) (lf 123709823778976)) (lf 3178833)) (node (node (lf 2080595991) (lf 1144040757645852712) (lf 2080595991) (lf 2080595991)) (node (lf 44535388921925) (lf 8855473100950141190230) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974509) (lf 936849886958714892) (lf 1974509) (lf 1974509)) (lf 3408255))) (node (node (node (lf 7231862348606289805445) (lf 119855827861568) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11476967565) (lf 1117021358502264884) (lf 11476967565) (lf 11476967565)) (node (lf 1531272257522401300) (lf 1103490770289606676) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2039929) (lf 107762877497376) (lf 2039929) (lf 2039929))) (node (node (lf 1140957193) (lf 1080989262411497483) (lf 1140957193) (lf 1140957193)) (node (lf 12752076954) (lf 1144046255204073536) (lf 12752076954) (lf 12752076954)) (node (lf 14832803997) (lf 1103489672657010736) (lf 14832803997) (lf 14832803997)) (node (lf 3244315) (lf 12751405118) (lf 3244315) (lf 3244315))) (node (node (lf 12416376969) (lf 119852807651368) (lf 12416376969) (lf 12416376969)) (node (lf 118210990497987) (lf 1080992560946430028) (lf 118210990497987) (lf 118210990497987)) (node (lf 55531981545509) (lf 91268592222216) (lf 55531981545509) (lf 55531981545509)) (lf 3473755)) (node (node (lf 8191210140627843104918) (lf 131948912050228) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6375989319) (lf 9372063002007264231514) (lf 6375989319) (lf 6375989319)) (node (lf 132507192058063) (lf 6125012668180596998164) (lf 132507192058063) (lf 132507192058063)) (lf 1008892087498440732))) (node (node (node (lf 9740205152082650513412) (lf 139646432968715) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4228243499) (lf 116553870311488) (lf 4228243499) (lf 4228243499)) (node (lf 103367511405016791359471638) (lf 16442900502) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1720444884563640382) (lf 891813892429758502) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14026940553) (lf 954848888547082268) (lf 14026940553) (lf 14026940553)) (node (lf 4362592289) (lf 8265105225299742343240) (lf 4362592289) (lf 4362592289)) (node (lf 123710025162911) (lf 16443228222) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195179) (lf 122059079008326) (lf 3195179) (lf 3195179))) (node (node (lf 120407194837147) (lf 131948912050216) (lf 120407194837147) (lf 120407194837147)) (node (lf 48933703852103) (lf 8855446078252865290324) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143526567) (lf 111059801817096) (lf 131407143526567) (lf 131407143526567)) (lf 3408231)) (node (node (lf 1335331) (lf 119852807847988) (lf 1335331) (lf 1335331)) (node (lf 62128917192783) (lf 9150639029324633423974) (lf 62128917192783) (lf 62128917192783)) (node (lf 9372022478413690945710) (lf 891794095985967124) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 136348502523944))))) (node (node (node (node (node (lf 548869) (lf 109955995041803) (lf 548869) (lf 548869)) (node (lf 6644097059) (lf 131948912148532) (lf 6644097059) (lf 6644097059)) (node (lf 62127843418129) (lf 9372063010803357253738) (lf 62127843418129) (lf 62127843418129)) (node (lf 202317723467824) (lf 936830092259754004) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 900799099506311300) (lf 1144024265844047944) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702699) (lf 128649974612032) (lf 11879702699) (lf 11879702699)) (node (lf 999917328870719638) (lf 1103489671180615706) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204243271902) (lf 936839987864404006) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1204243) (lf 1035913683047710748) (lf 1204243) (lf 1204243)) (node (lf 4765294659) (lf 8855419050058031251528) (lf 4765294659) (lf 4765294659)) (node (lf 122610245099679) (lf 1103503967650562116) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244337) (lf 122059347443786) (lf 3244337) (lf 3244337))) (node (node (lf 14698143899) (lf 1117002666804314152) (lf 14698143899) (lf 14698143899)) (node (lf 48933166948361) (lf 9150611997831264501844) (lf 48933166948361) (lf 48933166948361)) (node (lf 1108016365720846534) (lf 9127526408) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3441003))) (node (node (node (lf 1335435) (lf 125353654517812) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 1053959967663112244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1080978823360086160) (lf 1103512759717183496) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2023669) (lf 108861718052886) (lf 2023669) (lf 2023669))) (node (node (lf 10537279629) (lf 1144030862041055239) (lf 10537279629) (lf 10537279629)) (node (lf 11216124826914795094032) (lf 1035945568885194816) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12691900407449987498056) (lf 16442982432) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3227913) (lf 7305793455477668479024) (lf 3227913) (lf 3227913))) (node (node (lf 10537312403) (lf 1144000075715313692) (lf 10537312403) (lf 10537312403)) (node (lf 46734412161093) (lf 9372026963314640552008) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457315920) (lf 2007128) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3260743)) (node (node (lf 88521223348365) (lf 1026938369496236072) (lf 88521223348365) (lf 88521223348365)) (node (lf 99739700883462732043010058) (lf 9150566962934502342742) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411765419) (lf 84671790792716) (lf 131407411765419) (lf 131407411765419)) (lf 3408249))) (node (node (node (lf 4630814725) (lf 109960223064128) (lf 4630814725) (lf 4630814725)) (node (lf 10994736874783047434250) (lf 1144037459110920244) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14430134419) (lf 16442818572) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 12349292570) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302667) (lf 1117012563415990362) (lf 1302667) (lf 1302667)) (node (lf 16577257623) (lf 1053967664244621376) (lf 16577257623) (lf 16577257623)) (node (lf 120410684874907) (lf 1103489671985922086) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178773) (lf 111063023157322) (lf 3178773) (lf 3178773))) (node (node (lf 14429642899) (lf 8412724189696705167388) (lf 14429642899) (lf 14429642899)) (node (lf 1026930679425286276) (lf 1053962166686400588) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15504023779) (lf 7305586267904576503816) (lf 15504023779) (lf 15504023779)) (lf 3391829)) (node (node (lf 6375858207) (lf 1144046255204073512) (lf 6375858207) (lf 6375858207)) (node (lf 1495239061920104460) (lf 9372062999808240975958) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826572574823) (lf 107761535320076) (lf 69826572574823) (lf 69826572574823)) (lf 136348502523915))) (node (node (node (lf 581639) (lf 125351036977163) (lf 581639) (lf 581639)) (node (lf 96768433094796) (lf 109956263641152) (lf 96768433094796) (lf 96768433094796)) (node (lf 1098995421161226388) (lf 16442884116) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712122612) (lf 10738139168) (lf 16712122612) (lf 16712122612))) (node (node (lf 3288473609) (lf 1144042956669141003) (lf 3288473609) (lf 3288473609)) (node (lf 69823350956063) (lf 1053952271081635912) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825498701911) (lf 134703329247300) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326241) (lf 108864805060676) (lf 3326241) (lf 3326241))) (node (node (lf 828750302433935496) (lf 131948911951912) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 127008023044291) (lf 8043744303011894837332) (lf 127008023044291) (lf 127008023044291)) (node (lf 125909316706469) (lf 101164197281800) (lf 125909316706469) (lf 125909316706469)) (lf 3375457)) (node (node (lf 10625756967207516225564) (lf 963880277192015924) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 14966989007) (lf 9150639026026098540640) (lf 14966989007) (lf 14966989007)) (node (lf 131407411994831) (lf 7305631310497920057364) (lf 131407411994831) (lf 131407411994831)) (lf 9060122664)))) (node (node (node (node (lf 548883) (lf 116553870114827) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 981901273039798324) (lf 11476983971) (lf 11476983971)) (node (lf 101553901283135817486237712) (lf 1103464381204840456) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507124990160) (lf 122055723565076) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 352267) (lf 128649974611979) (lf 352267) (lf 352267)) (node (lf 11745452199) (lf 963886874261880896) (lf 11745452199) (lf 11745452199)) (node (lf 9076798001593970114710) (lf 1103472079396962336) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1148553160883421374) (lf 122056931524646) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10134659219) (lf 1144000075715215388) (lf 10134659219) (lf 10134659219)) (node (lf 13624713411) (lf 8486511190180933402696) (lf 13624713411) (lf 13624713411)) (node (lf 140202699579551) (lf 134703462678598) (lf 140202699579551) (lf 140202699579551)) (node (lf 3506485) (lf 130855843250256) (lf 3506485) (lf 3506485))) (node (node (lf 18143888236565) (lf 126450682921000) (lf 18143888236565) (lf 18143888236565)) (node (lf 110514274869385) (lf 9150621005030519259220) (lf 110514274869385) (lf 110514274869385)) (node (lf 1108016365720617126) (lf 6124985642184786214924) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3285391))) (node (node (node (lf 1597603) (lf 128649974415367) (lf 1597603) (lf 1597603)) (node (lf 15503515811) (lf 1008926169741606964) (lf 15503515811) (lf 15503515811)) (node (lf 1728595) (lf 1103469879031496716) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 999881586957287446) (lf 2023635) (lf 2023635))) (node (node (lf 253969) (lf 981902375839809622) (lf 253969) (lf 253969)) (node (lf 3557187621) (lf 1144031961552699456) (lf 3557187621) (lf 3557187621)) (node (lf 1558297154224275530) (lf 1103486373316771876) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178765) (lf 111062486171696) (lf 3178765) (lf 3178765))) (node (node (lf 14295474325) (lf 9150485866255372320796) (lf 14295474325) (lf 14295474325)) (node (lf 55530505150469) (lf 1026937269984591948) (lf 55530505150469) (lf 55530505150469)) (node (lf 123710025212113) (lf 5682227753418909384712) (lf 123710025212113) (lf 123710025212113)) (lf 3162443)) (node (node (lf 990878240020267148) (lf 1035947767908483112) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 129207314800843) (lf 9150593984532266614870) (lf 129207314800843) (lf 129207314800843)) (node (lf 1071986469458493610) (lf 87970325725196) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3506553))) (node (node (node (lf 13221568645) (lf 116557292929088) (lf 13221568645) (lf 13221568645)) (node (lf 1925291) (lf 1117018059967332404) (lf 1925291) (lf 1925291)) (node (lf 1744981) (lf 1103469879568367636) (lf 1744981) (lf 1744981)) (node (lf 2040055) (lf 10335485978) (lf 2040055) (lf 2040055))) (node (node (lf 1433735) (lf 1026943867054456843) (lf 1433735) (lf 1433735)) (node (lf 135252682260630) (lf 1080990361923141696) (lf 135252682260630) (lf 135252682260630)) (node (lf 990912328639266970) (lf 1103503965637296166) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211543) (lf 122058139484248) (lf 3211543) (lf 3211543))) (node (node (lf 14429642899) (lf 9150638988642703196188) (lf 14429642899) (lf 14429642899)) (node (lf 1630279) (lf 1144037459110920268) (lf 1630279) (lf 1630279)) (node (lf 15772475619) (lf 5903651732698609958920) (lf 15772475619) (lf 15772475619)) (lf 3359063)) (node (node (lf 14966595743) (lf 116553870213172) (lf 14966595743) (lf 14966595743)) (node (lf 5436465227) (lf 8855446081551400173658) (lf 5436465227) (lf 5436465227)) (node (lf 110620845065368920025317422) (lf 114358605185036) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 85771235524636))) (node (node (node (lf 1630343) (lf 131950455947328) (lf 1630343) (lf 1630343)) (node (lf 129754184581260) (lf 1008916274136809536) (lf 129754184581260) (lf 129754184581260)) (node (lf 52232775721031) (lf 1103473178237517846) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007277) (lf 12349374500) (lf 2007277) (lf 2007277))) (node (node (lf 5436219409) (lf 85765396955164) (lf 5436219409) (lf 5436219409)) (node (lf 1564831) (lf 8043735289215570313288) (lf 1564831) (lf 1564831)) (node (lf 69825364451359) (lf 16443179096) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227943) (lf 13154058308) (lf 3227943) (lf 3227943))) (node (node (lf 101165808402568) (lf 5100797992) (lf 101165808402568) (lf 101165808402568)) (node (lf 8486466154191170060422) (lf 8855401042256591503444) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1099004218327990436) (lf 7674728314962298044424) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3514795)) (node (node (lf 123705863954589) (lf 1035937872303685684) (lf 123705863954589) (lf 123705863954589)) (node (lf 16040714443) (lf 9372063005305799114848) (lf 16040714443) (lf 16040714443)) (node (lf 140203773452495) (lf 12349243412) (lf 140203773452495) (lf 140203773452495)) (lf 5100601351)))) (node (node (node (node (lf 1138821) (lf 117657073008692) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 1053958868151468084) (lf 1351717) (lf 1351717)) (node (lf 132505178595529) (lf 1103478674856214536) (lf 132505178595529) (lf 132505178595529)) (node (lf 132506990543024) (lf 93468555034646) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1400971) (lf 963886877550231636) (lf 1400971) (lf 1400971)) (node (lf 16040452263) (lf 1035944469373550656) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348809) (lf 134702523744288) (lf 53332287348809) (lf 53332287348809)) (node (lf 3285391) (lf 111062083518506) (lf 3285391) (lf 3285391))) (node (node (lf 14161207443) (lf 963856087936139292) (lf 14161207443) (lf 14161207443)) (node (lf 14161600707) (lf 9150611991234194735176) (lf 14161600707) (lf 14161600707)) (node (lf 9371954918371161129118) (lf 1103503968053215306) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3408193)) (node (node (lf 18143888187405) (lf 963886874261880872) (lf 18143888187405) (lf 18143888187405)) (node (lf 936859236700815496) (lf 9371999948313946046548) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1630363545429098570) (lf 7674512144379207122956) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3441009))) (node (node (node (lf 1409359877) (lf 131948911951883) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 1080983764853276724) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839151123) (lf 134702523580428) (lf 5839151123) (lf 5839151123)) (node (lf 2007269) (lf 6051252716781923729434) (lf 2007269) (lf 2007269))) (node (node (lf 385055) (lf 1053959967663112203) (lf 385055) (lf 385055)) (node (lf 12819308711) (lf 1080983764853276736) (lf 12819308711) (lf 12819308711)) (node (lf 12765570287405265141786) (lf 1103496268921569316) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293453) (lf 11811881008) (lf 3293453) (lf 3293453))) (node (node (lf 1237015) (lf 8043735265026314502172) (lf 1237015) (lf 1237015)) (node (lf 125907571876035) (lf 1117009263874179148) (lf 125907571876035) (lf 125907571876035)) (node (lf 123709958095056) (lf 76974940848136) (lf 123709958095056) (lf 123709958095056)) (lf 3391821)) (node (node (lf 2214846487) (lf 1053968763756265512) (lf 2214846487) (lf 2214846487)) (node (lf 1053962173398212746) (lf 8855464093750886432854) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 15906726117) (lf 7674638245168773726220) (lf 15906726117) (lf 15906726117)) (lf 3416479))) (node (node (node (lf 11074183301) (lf 117653516058635) (lf 11074183301) (lf 11074183301)) (node (lf 11879669925) (lf 1117019159478976564) (lf 11879669925) (lf 11879669925)) (node (lf 1531272257522516036) (lf 134702523645972) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16577781975) (lf 101165807894560) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695919) (lf 1144037459715145824) (lf 1695919) (lf 1695919)) (node (lf 1556634) (lf 1117021358502264896) (lf 1556634) (lf 1556634)) (node (lf 14832853149) (lf 1103489672254357546) (lf 14832853149) (lf 14832853149)) (node (lf 3326231) (lf 108864402407486) (lf 3326231) (lf 3326231))) (node (node (lf 12416376981) (lf 5100699688) (lf 12416376981) (lf 12416376981)) (node (lf 98531217821732469624815622) (lf 1080990361923141708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772442787) (lf 720650713075810312) (lf 15772442787) (lf 15772442787)) (lf 3359067)) (node (node (lf 12819095703) (lf 125351036977204) (lf 12819095703) (lf 12819095703)) (node (lf 5302214727) (lf 9371972930014716657754) (lf 5302214727) (lf 5302214727)) (node (lf 132507192090831) (lf 8191029990041315360788) (lf 132507192090831) (lf 132507192090831)) (lf 954848888546885643))) (node (node (node (lf 9740061023700435124228) (lf 136348770959424) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4228259887) (lf 1080973869248479296) (lf 4228259887) (lf 4228259887)) (node (lf 52232641372183) (lf 1103496267982045206) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089087) (lf 122056797306916) (lf 2089087) (lf 2089087))) (node (node (lf 14026940557) (lf 85766202359836) (lf 14026940557) (lf 14026940557)) (node (lf 17114325167) (lf 9150539933640156676168) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862875) (lf 1103489673596534846) (lf 140202833862875) (lf 140202833862875)) (node (lf 3457321) (lf 114362497499206) (lf 3457321) (lf 3457321))) (node (node (lf 85232590831888008332066826) (lf 125351036977192) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 44535120453701) (lf 8634058127770183745620) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808136231) (lf 891787498916200456) (lf 61029808136231) (lf 61029808136231)) (lf 3457381)) (node (node (lf 123705863938193) (lf 1144024264971190324) (lf 123705863938193) (lf 123705863938193)) (node (lf 8781650092566125297862) (lf 8855491123045232099428) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8855513644349823500462) (lf 7674728321559367811092) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 119852807553035)))) (node (node (node (node (lf 1204359) (lf 123151745187851) (lf 1204359) (lf 1204359)) (node (lf 15369281669) (lf 981902372551442484) (lf 15369281669) (lf 15369281669)) (node (lf 132505178546321) (lf 1103496267042521096) (lf 132505178546321) (lf 132505178546321)) (node (lf 811091) (lf 101165136805910) (lf 811091) (lf 811091))) (node (node (lf 81000833945388945089052676) (lf 1053958868151468043) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62125695688745) (lf 1144030862041055296) (lf 62125695688745) (lf 62125695688745)) (node (lf 66526963769429) (lf 1103492970118201376) (lf 66526963769429) (lf 66526963769429)) (node (lf 3514795) (lf 936849889374634032) (lf 3514795) (lf 3514795))) (node (node (lf 46732801187861) (lf 1035913683047809052) (lf 46732801187861) (lf 46732801187861)) (node (lf 8338874188302428700867) (lf 8855491107652069310536) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018385) (lf 1103503968455868496) (lf 53332690018385) (lf 53332690018385)) (lf 3342661)) (node (node (lf 121506840682651) (lf 1053958868151468072) (lf 121506840682651) (lf 121506840682651)) (node (lf 114362699776136) (lf 8412697199984778100822) (lf 114362699776136) (lf 114362699776136)) (node (lf 13355938164155175485482) (lf 6125012663782550487052) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3359091))) (node (node (node (lf 2483134469) (lf 136347495333899) (lf 2483134469) (lf 2483134469)) (node (lf 1333091880732508168) (lf 1035951066443415604) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14295916739) (lf 1103492968776024076) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 7453250302382673575962) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187975) (lf 1008926169741606923) (lf 1187975) (lf 1187975)) (node (lf 16577405095) (lf 1035951066443415616) (lf 16577405095) (lf 16577405095)) (node (lf 121510733373595) (lf 1103512761596231716) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244303) (lf 13154844740) (lf 3244303) (lf 3244303))) (node (node (lf 1252047977422446598) (lf 8043744272225569259548) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 125907571875973) (lf 1026938369496236108) (lf 125907571875973) (lf 125907571875973)) (node (lf 1859683) (lf 7305577260705321746440) (lf 1859683) (lf 1859683)) (lf 3211601)) (node (node (lf 4228112411) (lf 1080992560946429992) (lf 4228112411) (lf 4228112411)) (node (lf 44535388921869) (lf 9371981935014948159574) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941733) (lf 101164465717260) (lf 1941733) (lf 1941733)) (lf 3441023))) (node (node (node (lf 1105927) (lf 119852807749643) (lf 1105927) (lf 1105927)) (node (lf 15906201741) (lf 1144042956669141044) (lf 15906201741) (lf 15906201741)) (node (lf 117112149942421) (lf 1103492969312894996) (lf 117112149942421) (lf 117112149942421)) (node (lf 206716307161176) (lf 108862389141536) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2214731789) (lf 1117018060974129252) (lf 2214731789) (lf 2214731789)) (node (lf 532533) (lf 1144050653250650176) (lf 532533) (lf 532533)) (node (lf 1008927827197329564) (lf 1103490772168654896) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3178785) (lf 122058542137406) (lf 3178785) (lf 3178785))) (node (node (lf 10805747849) (lf 123151745187880) (lf 10805747849) (lf 10805747849)) (node (lf 127007083520195) (lf 1144042956669141068) (lf 127007083520195) (lf 127007083520195)) (node (lf 195719848542276) (lf 96766150443016) (lf 195719848542276) (lf 195719848542276)) (lf 3490139)) (node (node (lf 1318945) (lf 136347495432244) (lf 1318945) (lf 1318945)) (node (lf 7449731143) (lf 9150612004428334268512) (lf 7449731143) (lf 7449731143)) (node (lf 132507192058031) (lf 7305604288900155785236) (lf 132507192058031) (lf 132507192058031)) (lf 1053928081825431563))) (node (node (node (lf 9740205152083120300038) (lf 963880280480464968) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7449468971) (lf 117653516156992) (lf 7449468971) (lf 7449468971)) (node (lf 122609976631495) (lf 1103469879971020826) (lf 122609976631495) (lf 122609976631495)) (node (lf 1720444884563509310) (lf 101166210547750) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 11879587985) (lf 963856087936040988) (lf 11879587985) (lf 11879587985)) (node (lf 35738356162593) (lf 8412679177889687191624) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862863) (lf 1103490773510832196) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244331) (lf 130855172161606) (lf 3244331) (lf 3244331))) (node (node (lf 10537361555) (lf 136347495432232) (lf 10537361555) (lf 10537361555)) (node (lf 44535120453641) (lf 9150593983432754987092) (lf 44535120453641) (lf 44535120453641)) (node (lf 127008828350631) (lf 936823495189987336) (lf 127008828350631) (lf 127008828350631)) (lf 3424615)) (node (node (lf 2617548835) (lf 123151745384500) (lf 2617548835) (lf 2617548835)) (node (lf 53331750395977) (lf 9371999958209550696550) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 8191246162823429537812) (lf 1974385) (lf 1974385)) (lf 139646432772103))))))
set_option maxRecDepth 524288 in
private def p30656 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eec3bd47158e2a1e423b0c7150ec91d5638a87548e871c543a1471f8e2a1c7a3a9c78f0ec11c6e3c787528dcb1e3c37246e98f6a1c6a34ac7b50dd118963cf862480271a5400946938d26004a348c69100253f9e07280611fcd3e860328fa0a06f04347dbc0631f6d19ae31a866a9e6b01bc79a4f3381fa3cca1d9c099076515b631b856c876b02641da43b981320ee2119c06d0465119631c846486db01bc1b640ab812602aa2b5c6370ad515ce31b85728adf18dc2b745718c6e15c2235c63908d5119e31c846688c718e423144698c7211a2043c069010d19a631a866896fb02545be418b812a062a1b7c06f06dd0dc6037837086d701bc1b550358c96199a7a7c3151e9d40ce0268f4283c71b8c0f14fe79fce01da818c55500611c260738708a05f09dc07582ff05493f860df80651fc10dce0378372a05b145c28c902b8886133a3b1c5b904d51c4e3b18712a0531abc36cc7b30db1409e04580e1007e0272812c1090271408e016834aa04302540ea900c872700b400c83930691407e10c8f2ea03b072c06c501b805e0d2a80cc2090441405e0a2811aa02b0d942455013852617f2360c069009a021a05dc6c1017540460ae82cea01f040c1f280d8a01b040c805c3e701b13efe7df80a0a0130bfc0f150078836185a802c0f70361400e39086a2a0030184048869b1fe13e8613d8fa09fff1c8c398c7b50e61271e04b828701b10ede04c83b6937f0aac06c43bb81320eea4dcc9b9137e172c4e34ffd80da0a2406c4ffb84360b7c1524ff987ce146a7fbc0c505593fd601a80a09fe71a9c37f4ff1879e0184185837f06a91afe35f80ba8e7b1cf420746bf8d7e1a9c03d46c58d8a02ea175c67905d53fbe2ca83aa9f771a9c3a046bb8d7602ea3d0c7b70f4218927d7c061046e00e403b46f38d4e1c1a002c0e5047209d4002400d8a46104a002c0611f761d8c3798225001a00147d74fbb80c21aac36a8fba8dbb1b4436e47018ec61c027f6c28d0bf91c763d1871c9fd7082c135472b8e2a1caa7dfcfbf01751af635e80ba9fd30a343074fe79f86078a7f2c06101ba027403c8fe38d4e1aca7f0c10d02713f7e21a84e309613f762718be09fb710cc22b4245811e09127ecc23d0dee1eb27ebc7430e2a1ae235bc7010ec61ada37bc79b0ded1a7e34f874c9fab10b42944fd38c7a19827e8c7bd0eb31edc3ac4fcf8b8216227e6c529085a198a3d4c7ab0f511b0e36180ba8e8f1edc3a34fcb8c8a139c33f47b98f761ee47c646c98d921ed43524fc987d203627e3c3f50a2d1bee3d986fa9f8b080c2bb822a8ddf1e8c3774fc38dc61a9e3d186a68e13019411c8fc28283018c05d870902813f0e01b80768d631ed43584fc1975a1dc237ec7b50df93efe35d87b30d5d1a6e39580bb0d361b127dec6bf01751c963d187248e531bcc3b187289f7701dc00181388e0b027415286b10f6a1c127dcc09907c603627d5c70901751a5e34b80ba8da31e8c36847098da21e8c35f46978d2e1b0234cc6990e111b363d986cc9f3f01dc05d8f9f0d453d7610c8ba88da73d7415246978d2e1b4c09c46eb9f561baa7dbc1bd02713ed614a82cc9f671ecc37546db8f6a1b6a390c7b30e413ec607581e301763e7c36f46f18da61e3c3784faf827201dc7d6c6cd1f571ecc3514fa98dc23e9e3da86c89f4b1a643794fa38f7a1e163db87849f43080c1124703854a02ec3818f9f8f661aea3ccc7c10c0a1a7634e87989f3b18f4350867c9e73013c79c4f9b87e2146a792c63d1e493e662ed86889f2f128c2048f6a9f2b08443194f9388b21d34331869f8d3e1eba350c6a10f713e460a682cc9f1f18fc32f4f8d8c7a19fa7c5c7a70e171edc38546a18d421e9433144798c8e0d4423c4f898c7a198a7c3c2a30c093e167a880309f07149c3a387b70ed13e0609781aa9eff10d42584f7d8c7210ec26e812f08c93dee1fc860e9ef310cc22c4f778c9a199a3a4c7ab0e913dd632486888eaf1eec3ab46678c6a199a7b9c4790e8a1d3e3dd874e9ee318cc7b7c02b005a15627b6c67b0c061ee43dd87929ed7197c7b4c527085b1ea43d5876a8847108c062842c9ecf18dc2b5867308c53d962498f638862115a7b0c019005a0d12246c31509193d7e04c83eb062a0eea7aec6eb0f661c0a388c7b30e213d6e1be8d7a9eb301bc1b6865706d50006003800300020f441be847306a604ec7abc7271eab1e3c3694f53819603440184f51841a18ca7a7c06f07d60daa7a6c60f0c2e0a34705c3f501b137fe31686310911375e7058dd708e637fa335c64b0cd53d2e1e784109e9313942954f47817e03340fd466d8c6a19b27a2c0d303f53d0e03480fb010d3d0614685fa891b02641f583b2890f123431784869e7f14d433a4f3d8a5e19d279dc489090e195c28a4f3781320c3c79b451587ca01bc1c6830d06d9144628a80d50a213cce1f28f329e7301a407e8393010d3cde1f183b29e6b0f941c8836a9e670e442154f31874a166a797c6610ac23cb63d387738f6e1dca795c3a509693ca6089811903553c9e20a841d01b13c96330867d0f4a2eb63dd87b896fb04640c54b6f96de2df424a8bac96df126424f8b6e9e47128c3324f21887e11040184f1f89c63c7621a84ae9e2f125c1ff8f169e373c6c24c849b14dd3c6e53584a315453c665568ac3092e29e278bc3510715) (ReplayFast.packedGroup 6 0x463e0fa81aca31b175430946698c9a19a24cec28f041e08ca4c4c2890755260e4ce89890652260a109c2130c65462e04782730d850eae104823286b70f5c185835b1ffe0eaa8c4c57706b1461e04883d90d75461614081c71f79360629085251b01460e321867ca30303fc8bfc1cd01b145f607f917b839e03628bcc3f306e145de6e1803d1bdd1ee63dc87a4a2eb10cc25851739e5a19828b4c06b22d1436e22190daa2e3150c2b14d91877e0ef46c850c3a18616628b7c60522db1a743d6516b9fa212c28b4c06f090d459e1f98686a2cb0efc04f51639fc602728b0c5330849409602290248ba316542e8515f812e0a4406c4db1847236c2364c38708aa01e436481228dbb06f40ba86dd0275457602d8030a2b715448acc6590c65455e1398201048d455606b80c50466006c043513387d644ca7d5c1b71f5604fa8a9c59922a30b948a7c24305a945363af87c30eba1e0c2e285970c3219ea8a5c5410ac14526218849108b145162189144a28f12442738fcb0a521db43e1514589223f2c22c91438e921efa8a0c4db0a7144fe26c8674a27b1364231513b8b8a19f289cc321079144de21e8462a26b16d433a5133862a0db2898c5bf0ce944be2af912d8ede1e1a895c5bb0c2d43ae2dc8674869b43ac1e44343868600741a65129861e0d12893c6670c5a15b2892c7390791448e2728528a243135421e8464a23f1e9c7c4511d8e8e1dcc2af861f08ad446e19683c8a23310c43a38456a22f10f423451158c6e19d2889c183035d44460a6865b091d443e32d82caa21b43ac879510b8676442621d8466a20f0cec235510581fe14dc0e78f4ca207106c29e510189c219ea87fc74908ad43f6318856d0ad6016c1888344a1f710ec23250f989c23e3287bc65b029a0b2a87ac24f05b543ce2e2859aa1e315242d550ef85ca0b5a876c54b0ad543ae3bd8734a1d31da429350e78cb6053424450e586763d9a871c4e5096543863d78662a1bf1e9c33150dd89ae436e0c184caa1b31da43b587470f52116430d8662a1af0c842af50d58a9a152c01850d3887a1322868c091011e166a4dfc2a9137d07de2f180d883df07dc0f780d8a19f04bc23250cd853217da865c24f0b5921ae12782d4905720ac16f886aa1931ce43ae50c78122022c86050c58122023c85c50c38f521e1a860c403078d1a0e34182d6a17f3f7c85ec75b0f52198a85dc3e70842036285cc5430b3942de21984b4a16b194c34750b3812603cc06c50b180aa02aa857c0570441419e08090669b6f03a406e80e71b6d42b6801807aa157073c080900aa15300f403180df214e1e4436686aea14f065c04e50a58c6e0882851c54f0b55428613b82ff213f1b0c755c71305d13aa626d81b09d4f3aa475583871d4d3aa61bd83811d51427602480aaa1370a3430583e90bed426628184430991130e2618b7ca12f194c3445095813a41540f24fe785fe06e47f35093838604e2848c44309a613cc264508f861a120c82646b784f6080c35b508d81c601041e180a0a0a716dc82950318aae40c2845c5590c65422631c8674a10f024c0d75085846e3e82841c4dd0ce90c6627d8536862f0c6418b8632a1033efc1a2507f87ca0db283ec43b08c538760ac8e1ca0f717843435079886612ba7d7c1ff1f5e1bac112507787a61aea0ebc06b03ae036283ac65309f61a2a839c0791fc6027a838c5490ad541be2da906d8baa16ba835c51d0a254076035901c8c1b183433a506981fe1094213860d1e7d419e29981faa0cb06fc0ba50638b7a09b2830c28b03b6403282fc1db1c1541762fd85f920b7153c2d85059860e0d4a82bc5d701b1415635886e0a0970fd482542c5858a18ca705c2991c15414e2a485b0a0a31b2c359504f8b6a16c2826c3f106d5412e3429038a0930f0c04f504787ca0daa822c52503c91bc6378822aa0873d54009504187ca109281fc30d068940f60178346a07718d433a473d8d761cf281cc2990bf5409622a8122a01f0fcc186836ca0030f941b94ff58ca61a1a7f9c5b904d13fbe3ab84ae8db304340da86af0db205d203bc09d00ee1aca7f2c30d06911ade04e86b7048d0c4e18980309f8b3fcc03d4fbf86260c443194fad9f5a40da7adc65309f61a1a03bc6a700ed3c663b685268e0b038401f87048f7710cc3dbc32708ad1ca639483548e0b022c38247b581163efa3d9c3d7200100361e9800c8f5702447f747a380ce3f123cfc08b1fc91e6e78d8f188f2306dc812478f80de403a002c1b700091e360458ff48f130e247ad407b80c201ea03bc06100ed01f6030807c80f3018403c407f80c201fa0bac08d02e9089603282248143022c05040a5811602920bbc08d02ed0d5e033835686ab019c1aa409d811602721d4c09107510d4e033835286b7019c1ad435980ce0d62115c0650455089e032822684530194114413b80c604ea09ec063027904fe031813e8273018c09c43a781220e9a04fc08b013d028e04580a28eff100c1e24247811e091a1d5c09107551dd63d5877e8edf1eac3ba47378f6e1cda349c7a30d251b2e3d186ca8d771ecc35d46918f661a42397c7b30f191c663d9872e8df31c6437c476d8ede1db23afc76f0ebd1d363b7874c8e771dbc39d47838f361e223c0c79b0f011ce63cd87388e5b1e6c39647778f361dda312c7bb0c491dee3dd87828ecb)) (q (ReplayFast.packedGroup 6 0x350469f4d558a4235526a9cd471aa611c429088b09ac301a423788b10a4235626a7c37501a202fc037806b00d2353c6b28e3b1ac6359c60c83790c1a3584760842a9c7701bc71d4ec1a4c63cfc0b74d6580de3594760838106fe3b2a760cec307123b026a7cd4f040d3bb6034846124820df46c14ee785c61f626c0cee7070e3bea6a7c37500de353c92592571af3355c687838719fd355e1bd83811ddd353e270837500de19d40b08539245a488c6a787dd1aae11861c084609aaf496c6a4c4e122d201ac0348d571afe3524291847711611f7691f84e122d201bc03580691aa635dc6c08d4708e222c2230c37f1e15081e1ba82070fba490c6bc837f06f60e0492e84611dda14bc774525da48635e410387dd06ea0dec1c0926724be4972933d24b1a09497e1c0837b06ea19d49318eeea4bb0e041bf925d1d9535e610387dd24860dd40378d7924ce0e1c1c48ee324be3b02933c06f06ea3b0c77a838524be3b926bcc06f1df6490c1c387dd1af214bc1ba806f1dce344c932c67524c7034405f8d4f084d3ebe11b8faea4871f74103837500de01a49218d6524c635dc6ba838324be35b2931cd6500d20dd49318d7f06ee497c6b852639aca01a41ba837d06f2497c6b752618f723f4a92fc46124bb058429e44618046005423083449acb01bc0348d631ace0df46b252438fba490c920925b06ea492c05f80d1084e353c79e525b80de01a492ad2551af549662de8674a4af01bc0348c21183a0de460d525586f235ca927c1b703d1492e01180150c7218dc1a4524380d23622911c0cf017e0ab2448c18305ad207632a92228fbb1f74448923511aa01a444c84a11b0e224491a88d51132128440e8375004600541a2837b1ddd2076448923511aa1f7444c84a124851f764488207025e1f74171881ca47f3bdc1c48efa840f163c91f83811c19081610382050c4935066a1837d1a81224628e8891249648fa004c7270e4a3d547de80090275492e28e9235249e492a929c5470ad948a6318862d091535769148d5ca4a33ecc113524f89461274451812f107a493617187e091232244926837500de48b477b524d8702492e1ba80d1017e22442128f0a8b1f01bc700458b8b1e18b42c552498046005431c86370692316a71dced107023b126d6c3752459368e6d18e3b032636b26d1c197031e368a923c6650d3e3d92913c63d0cf522464488389244e490a922c2811f55490e0378efa91230ffc91a924309462242921d22700d201bc6bb524180d2361a913c06906fa0dfc6c34d4f804600542dd83469a7719449134d399faa1992698c30b074d34be26a86749a5b34bc69d8d2d032234e2697cd2f1a62064c6a74d2f832e063c6975051a0a2048a91fc0691a89353603580691a9948f62dd856aa47715042af523986fe362291ad235245e199a379c2df10190a9e37982a6a4630344066806f00d614649188516a45f0344066864d245d48d6788923500d638ca91ad23508e635e291bc6490ccd35e60378efc9a9701bc03580691b0a352c2398d78a46b01ac03784872467215416f8812a463110c245522f8c921462916c0d1017e1092915c87b05be210a430c86105be207278cc67f1e321f0a914c2351abd489e037806d0bb6163a3f5c7eb05be1f9a907d20f1ab1489626b8674a44701b403582f1059d48862df8572a43f08dc6c1521d80de01b490dc5470b193a7603780691ac608e474e45a98b4e16a42c352098cb60c5a814c0e30382064c25690492052482290cc30706f20d4a90bc283044d485626e84628e6700740118029005e3c84233471d879e0ef41d383310e3a1cca909cf5306d948461f9836ca41f395411c8e52a41b031406186850bf9482e18783b2a413042c0c98176a40f195434442eb838e0a141755205837a043409d5203863a18ca900c4c5091908ae13d822aa3ff03c404351fd977a18ca5d2cba523f70bc483a4bbd87de168c18e83b4974b190431d8bbd174a13dc178868a977b0bc4320861b0c7618fc5de86890b8217945e082d505ae090c0b98b411e563cc48fcc7830eb947de0368233004e03628fac7a70ee6157a8f9c5db23e3194434351ef887647b632d8632a0030e6c800839ea3d710fc1a351e98c420ad28f3c32b23cb150c2af4f8b8652157a30ec61d0eee158430c86210cc23e2c15a461d8e1a1eb415a861d0cc1478e27291e30c3e186c2cb8fa30cf5478e272914d23ad478624e91df865644728eec5470ad5476e39d8778a25315b42b5805b225147662e2912f8a8644bc2cb51d789ca12ba8eac5430ee21dec2cb51d38b8615142cb51d1866e0cfc01850238032408a82dc099012e416a8e7c29b0c09473610b8560a3971dbc3cb4f998ca23e628e4c841023e1f8a8e3c4d7035947162008602a387026404a84d709994706318856ca37f2eb433e506d8b6a41b28dec74d08ad46ee2e0867ca1b3436429451b98126005c04b8027044209b28dbc093012e09ac13385bf233946d6339826aa02b195c80a51b389b243ea6c6cde3032236328d8c5430ac146be1d28596a35b0e9425751ab8132025426a91a6a3530e942ce51a7887a133a8d2c6730359468e852826ca34316f4135519f84da467600b8027044141b604c809720d9466e27d8538a33313942585197813202548155195806a01e47f1878ca327024c04a919189b6) (ReplayFast.packedGroup 6 0x24404790c521e623823fbc5bf0fed3cc63c3881f8f5219823fbc2df0fe20244045808f1e6216743c3878b0ede1cec3af90c7078e0fe43fb87f990c619cc29b47f7811a024427084b3103e201c3fc84f70fed3cc62a18866903f207c46747f18b7e1fc4446481f89ee23023f8c5b9111e43142a187870ede1fc4403c2190ac112de25b88070122022c2df85b9104a20cc4058329069a431225bc80b096e16fc412809101160f1c39a877b1f3512de2df88251e62427441b80910116202c201881f096e1ce41e48321065a40a440744b78f8212dc84e88370c020fe479886730a6e138427b84f3108a2054322867a9e63427441b84b70122022c047881b10163cec3ae8739078e180483487831e6141a6834878b1f3743147cd4f3b9036461c40f918b101e19cc0468091096a12cc217843509c244f473f88150a6e14e40a98f3aa0d3202c339809101161cec3af90690791462e405808d012242dc3ae87830e72427441b84b70116023c1e483c7065a1804798c8251e6216dc41951879036023404891870eba462c85b880ea317206c0468091230e1d7487188451e3e205432984b309c212d4217909d106e19cc231880b090a100c1b2848d0a2a3c028c3d09d106e1ce4863880aa17b42f478f509d8ce60234048808b0b6a16ec419880b104a43143c5873b0ebe0f24190832d101e427440d84b522c310bc231509d8ce616d441985bb104a43143c5873b0122022c40583c9065a203c1909136896f12dc2de88368f3b1cec3ce5069811a0244190832d101e41a423144b7896e3e6e2dc8832896f3e6c25b882a9f373e6c3c287950b861812834c42f087a12d440d44b7896e40d441f5029887a44f225bc08d012216e44198f9b0f0e1e2c3c287a90ebe1e543308fd30c0a186c31d8641108a170440a86870a0a138425b881a9f3743142df88249e6f1e143ca86048deb1dcc37a412588aa0492776c02b00320882765c5490b6e15b2760c60722da1992758c3ef0526169c2fb4ea787ea076c34285168457080c1154ea18ca6110c28284849d3b015c09a4e879d923b542ca8e929d070cb48b84e7f89b21192323c6470c8219146014e7d820603fc29d4e3b96322c742e18b229633171c2e28b189c5719642a385869c3703ec156478984ae0b6a230c4611b061e246c3446188c248fa4c0c32d0656260203bc03500ed382e23f8f9a9c0f15946fed1cb0c0937ee03480f11c1537ce078909c9b5b10f42654d5f8aa600c2350c63d0d4135462d383b480ef037403b4d4f87da131428b4d4d8b7a0ab22fac4db24b10b1e2c582c70b0d17ce2f980d70be934d6127826891630a24119469b811a019c23781c10d36486244cc63f0a8247d433047f38fe6226424c88968fe7127c24a88b08e1315dc90b420780d61c241038d4d070238c2350c6a10cf51f9e25585128f9313140c5476181d6357a380c2450e02462a34fc4330d3d14d63f987c9023e1f9a103c7091dda081c08e806b00d205a429a87611aae1c2229acd350a6a0dd4384876107020dec93392649a6b1c246d68eec8ec31c2477682070ec21c242398d4f1b5a14cc0fa916910aa0b843ec4761840e0474035806902d21c247768709017e081c3b0837501a210923b0c109019a02fc034801f002a147429991691b0a07141ee84771a921b5c0fa87610fb213c4255818b1aa2064c0558d349acf01ac0b64d49838a11dc09d47099ace35240378dfb1d5a37f46b382071a9237cc073811d06ea034405f806f00da017c91f8e1b1d063bcc13a87090d4645847038efc9c37008c00a8f3722420d12703c1c5230d37f66a4806f1b0137ee6fd806f06ea0344834923e9bf701bc68942a585c20a926fcc6b1013937ce035806f1c4d35ee0378015004242946594d67840e353e08e8d4e9acb065c06f809e9ac3196c1674d55807a064c0914d53808a40a26a7c06900d605a26a4c06900de35ea6a1c06f00da195c2c64d418f5a199269fc4f10ec21b5a66fc1ff04491f762e385788b1f01bc03586310c5a123a103c58f06ea008c00f8015040e136c26c834519be04d43ee4d3d8c82198a34fc69f08ad337e00f8015026a01bc0348cdf1a7e0e1c6f94cdf87020de469e42079b5a081a3eec06f00d2350c6fe837b1bf1081e10384e100de35946a08cdf02c23bb43ee4cdf82c214ea2c7c20709c2163c66f8d651a82353c6a98d550a6e05846a44d559aa613848b4806906fa11bc29b88b102c235526a9c06f00d213848b4806b1aea35dc6a3851f08e214dc4584d4f9a9e01bc91f4d4f89c245a4036806b07020dfc7438e2b1bf63ac266fc06b1a9e337c1c08e31040e163c6a78cdf0702354c27091691bf63ada6a9c06d1d19337e037806d1d0601bc0358e270b1e353c1ba806f1aa63a9c66f92649aa7353c11c82071ac236b427091691aa601bc6b38dfc9ac3353c037858f040e13848b4806d00d635847618e1f1cfe3a846fdc47704721fd26b0c06f040e13848b4806d00d60e0470d8e7d1d3a354e23887f49a9f01a46b48d4f040e13848b48dfb248205846b0806f00d601a46a94dfb840e353c2708d6782c214e26a7c37500de01a46b3458f86ea01bc0348d4f1a82163c6b3cd3f181a350c1bc92651a79163e6a78d4106ea163c1bd8381249249946fc4d4180de35046b38dfd071237ea6b3c38106fe381a6a0c06f00d2))) (q (q (ReplayFast.packedGroup 6 0x276699092830c4e18dc16f890d262e125424288fe921f066c964930705c2243c941863705c6277c98d849522222742487c2e1263e19f693c8921033649e428e930713b2243c49389250c7a127c33187a5175a19f2964c4c705b519f6492863d05b60b5426382e51f9619f448b85cb25b2247a487c90f05be2432487c49f05be243c31e86630f4a2eb416d82d5098e0b947e5867d11fe172c96c890693b3066c983927905c24c7417189e1093e276488fd2c90f7d276631e82db05aa131c172911f0cfa172c4ec53219236240e16f8902a63f0b8c4ea531d85c6277a98bc905121e4c5c47d531b93c2275c98b89cca63317047bd53178a860cb4988c55f1e5a3e22938c641155d447e16a82e525b249c222ed11d223d066e985819b04964c4422e82570ada0c745de83b5262b0f8c3075311a622494c016825723fa0ed2989c2df123d4c462a3856d0ad6087c1878f5307694c3e47d82e113994a0e2698674a3fb0f8c94144bd87c60ed222ec6170c220f8c809419b848649e41d0819b23e612f422e924b05be0b8c48e8913123e47f4492530d8432267a22ed24b1242495c85c878708ba1dbc17091e5065a27328fec32d113112f631a864920761a1c25e91fca6170bc493fc6550d15066e93c924b0336090c93c83a112420b7c171891d122642e43c3876f1d060864478525b97be12445dc419b848649e41d0819b207612fc490926f24ae42e43c187c1206a4b442e5864321de19f287fc32d1ec5066e1d092790486492c98392bd0336134c33a862b0c4e1214490925b05c227344eb90ff13a1496e47d890511fe43fe19690b90862125487f445d91f62414196927e83370e8493c8243257a492c92d89cd13ae275447b89db065a42e424f87870f161d2439d845d03360f2292dd2bd124249bc170863d11f62414481832d093e496a984c6570b0d4c1e18a83eb076949e626b818324f14c160c582daa60712544a0530185de0b5297fc2d503a6062a97ec1e11cc94bee04c8f2108c61194187812b00614be627684aea5ef4afc95e4b9f89ce2e7a97ac30f08c54bce3c3876f23c922061038880908f081c42350e98eb243a2978c2df15654bbe16f8ab6a5db0b7c56552db80464b6a975c2df15290b1e24284870c620b1a974c14d090d4b9e16f8abaa5cb0b7c55c52e385be2ad2970c1ed01b14b7e0e682d6a5bb186432f52db81a20eea96bc2f125ad4b6632b8484a5af195434752d588b64b4e3a68778a553283c9548a16a5a3241c17089d8a59f4aac935d26b0f7d4b362238030a59718c43168484a5931ea47c452c7859607460e8811503154b1619091dca5873e5c4f852c1861e15aa95fc2e305be249295ec90d05c2277a491c92324e54aa69548a1ca57743cc31e8f30a5731e9c33252b787f2180a94cd29924dd4ad60b982d6a5670b7c54c52b182e643ba957c785255b1e5430152ab8c86171c33d52a99432478c50852a78432452a952d14b0c0a08d42bd52a38106017294ed29d17254a8608182aca53f0b844e9524985de0b2a490c92124914a6e171929a92470b8c16f8922a53b171c5c5529b85be246294cc2e305be249a58dc5c50b962c6a5f1c5c50b962f8a5c6c5c50b962e3294bc4e509ce2d9a94ac5c50b962952576c49909462bb2949c43323ad4a462238632a4ff150c93f855e975713b45d5528fa23a1e9a946c05b04414a2e171891c8e7b03bc39e528989ca4982943c01d04414a163ab90b6a5070fbc309528184321872216c52d085a199293fd12d0b3949f62e18b908f731ee43314b1f89ce14a258ccb19163d49ee5d69268a1c31d3432090e0a4f3132c93bc62b0ce949d62e28f9ca4e7242c17089dca4e3275447b89d1228a06648a3526f921e0b844f0526d843e15c2935c7a91fa549a62e39182a4cf072406c526585c60b7c48d4fab80c63eaa402c2071009498e24e849f125d497e24e849f162d497631e8f2ea4b7437c3a3878508ae187c2ce525793ae0b84482524ba4960b8c16f8914a49723f417089cea49324248ffc2e113b51f463e891fea487127424f8491160143fe87f8786a447488c28f852519491f4617182df0fa1248616f82e31241490614985f8a47f127c2488a2aa45b07240fd52239946148c6925217893a127c4fa51ff8f960b84400509581be4252092c045024935461f78d508d370f7434d51a38cde468a3eec6430fb91c76184871ca30b01948c251f581ca07923d9c0e90f6537ee07f81fa9b03024c6fd4d358b7234d26aac10b1aa9355e6ab8d80a3c717148f151ef8c7247ba8a0c1f5228146261ef9188a093038c82451818516460236ec10d0db9429e01e90a6a31709f4122400d81da00323d5c3db0f551e8e13f87a28f3f00d43cf44b789ae12da6a7c1d51a9d1f260ea87c89acb00f46b250db89ae436a833c1cf20cd1e4603187908f1b03743c650f18b6e43c28c3c04923fd130e0ea84c2a13b0edc1da843d061e11a2834c0d7076940a62a2859c9e77187c25a44b7830613321e3c4b7078e3cea7cdc18305b53cee2de82df10e11fe61fa829301b11fde2018526878f12dc2dc83c705be21b23f8c091116e3c7c46143c78fe2024404582df0fee16fc79d878b0e76431c1e383f90ff21fc43fb82df0b7e3cec3c5873b218e1e0c3e0875f011a0244270887d0966171433d886310be191427988569e77) (ReplayFast.packedGroup 6 0x46fc3c944f181761d4c278543386ca162a6fec2a31bfa46c29f0c645086a13b48b5867e97db13b459e4be397c64f845f6543185be2a4aa17c49121fd3e8ea138fa30d0150b67e582fd0a5150ae26e907ca8531e543de860505f61a02566cacd05be29429c9c4e52725509e2a18598a52b4a54a12c5c314b1508e16f8ac8a8430cac7ed541f8dea0902a0ec50d28370d84243541987da144aa0bd0b7282b47e42cb541388b64b4c8f2541193e228d45028f83142d503e4f682df14e1469e26e8183234d50361d283c4a8171d5c3b854098912122c1f88516a80f0c8491e540588020f12892d1250eb9500e0628518a17f190485f540185463b029ffc6510d114c663b487bd26314ff630293fb8f2a4fbc3c953f987da0eda9fbc4450c654fd62e2938ca7e70e8485b53f182e64f229f7c785175a454a954c9f9141e285c1d292a89f070c9c1ff849d1f063f6a98cc64509ce4c629f6c4e725554fae20183ff14ed4fa602a81aea7cf47442b54b459fbe2d149e48b72a7cb0adc16a53e3874a474a9f0c5c317c9207e31e939b103e1efa9efc4d727094f761f683b49ecb0c9c7b253db89c2149a9ecc54726114dee0b9937a8d270d941ce424584021a4c37f8244a7af151c2b7530986ca4c229eac5bb24a54f4e2dd8572a7a310cc1d2849d064e0ffc22b83c5279f1ce43a553cda1920f12949c3a525254f2e0a68d60a79310cc79553c788064f162e28602a78718dc2a39158a33310cc8cc53c18a0a436a861d0c30cc12be65c084a315f14efe2e28f24a7734ee454953bb8c7e296290bd21713ea291424e8a1aa42f4eec90b84a313c94eee4f584a114214ee62518a68a4870fb428c4aeda7762012249c49324862bb49dc53bd9e16399c2918f1089274efc9de8492a77f2da45bf849b15e14ef624a84a115f94eee16f884689272c442498baea7732dc424b8af6a76f0fb49ce53b5880610244f153b38932279a874cfdf09c643a29d8c3ed07de4c6a9d7c5450b8616629d6d3ad1476138c51653ad89ce139450f458f819a145c2c753ab93fa138c4fd5381874a4e029d4c1cd03554e9e26e846aa74b025404b82d8a74703142895087812a421a9d0c54d04294e5e1d293969f530a4c344412382463ea40f2539f8c5e0bc4165539d861e0ed29cdc5c5244d4e661d291e2a72f138c8748f1e960f100c1ff8b06a2a715142e5915323054e5626e92c8a727139c550539182e63caa9c7c4ed244d4e368b78fd2a717171c30153898b1a16241f9836aa70f13749c2c5bb22294e0e27384990d414e0621a84ed229a12ba9bfc4ed0cf54be621a92f8a6f7077c0d5537782e64dc617882d6a6cb090c97dc2f105a94bd618783b8923f4d941dc830f0636247c0cd921512414b6e16f8a74a59304bc23552bd843e0874018491f923e0edc95e867325914af648f819b07720c6c97a4b9f89ca2e7a48fc19b087a135448f930725ea0ed41f183ef26b64dc4890866d02c60e72937c2890c21247e48f936525b6066c1dc802f003a49bc97d92bca4df4d941dc830f0636066c90a926ea6cf19642a98632a4df247c95f4f3189da13945d7491fa6ca066c48f8f3123e60ee400e802d005e0edc96d926f25f603541d0818b05b6090c85c92d10f0e1ea498b526f861e0c6c90a830f063a00b406a818b0b7a0b6c8fe82570ae2495a798c91f26ca0ee4187831b033618e490a83b906360e849378f3122b64b4285ec6310c5e4dea48fd36525b6066c17183b7077200bc00e891f26ee41ec329863b25f60e8416f891b123242f448b491fa6ca0edc0cd937726ca0ee400e802f05c64b6c0cd891f26ce4bee26e92fa923f4d94171819b0c72247c26e9258a6fb0ffc293491f876e0fbc7af83a105be246c48e8927123238ac2729353123d4d9e2a182df26ce249a9bdc22f0b214de617282d8a6ef13644874ba989da2ea29baceed26094dce796865ea6e3135421e846322420c3c02c8346a6df16ec8ee536d8c7a18fc5ad532f8a8a4cba9b5c6570c654d9e31e9366a6d30bb416a5367a03e23c29b2c19b26c718e42de8d2ea6c3135421e805b00ae11a29afc4e50eb61efc871935da5623e32959d2b3142d49e62e592791f46460a9adc5bb0c1d4d6631a864f0c653cc631e8f3124f13da67b48f88a6af0c848b9d17323c942f624c90bca6ab136c29b5353a4f23e8c9a151bda37a47929a8c32b23ce46f68de8778a69f0694136419b8b7a066a9a6c32d14094b8e9718a34a63319ec98c8526a6970b7c533534987c60eda1a4c05b06914d1e12182daa68b0b9416a53438b96190c33d534185be2a3299fc32d22394cf616f8ac2a6770b7c558533985be2b1299bc6270c52161a0cdc19b25920eda0cdc5bd03354cd612190b8a667106c29d533189ce19ea997c35109364cbc33147658eca1e92997c7ad0f0215e2996c541265718fc7975329893e28fa7f4cfe90c2d3fb67f68616a64f110c8885325898e18ca991c2df12094c8622190e6a63b195c1b28484a637192434353178c7e1982901c31b24054c5624a849f17514b261f79314a4f315142e5859693b3106c30749258ede157a33ec0530155066e0cd867d207612fc16d467d8cfa49e4925467da61619f493c8920921f0f8c29b467d8cfa49e40cd92c9260e243c4ec8927124a244c48d92830c4e18dc48e8543065a4c4424a8485122d)) (q (ReplayFast.packedGroup 6 0x53142dd94cf068a087c136899d009e01740c68e811cde35a46e1823700ed017626d84d70c6e017457c869f05ce152c9c994a485cf136c02e8af909ae1a7c78194a480bb0b9c2dd90ed00b92cee5ba84e509ce2bec1938b3a80bb405ca4682e709b6533c2dd805d043e0874a8495130f1240cc0d1819f29e53c0e2dd8f0280bb539402e5017a91a0b9c26d84d7299e16ec9dc8847202e43b495e53938cb64fda95ed513257a017280bcf890f5e1db40bf8127028a0b5c0d4811b05ca077c2238f9d2726530a02ed51304da15c4125899d0c6218b402e80311f1b05fc3d9c127202d0176096805d02ca0574a1e81a885cf546426d84d70b7618dca4687b305ce3c0ca5246478c8e526a781d0fd29ad1ece00e8fbf05760b5c0d1819f29c63ce404382ab29b10b9ea4695190642136c26b85bb068a0ee402790fd29ae0dbc24985111f121e9c3a382e705be28447ed8a2e85cf3e243d7876d0f4a2eb416f93ad0d423e34a0885271df236147819343050a0b9c3d9551989b6135c9dc869f2a323e229c9d3930a5154663d28bad09b64ee426b869f064218dca4695192a3a3efc32d9471152e2dd49a18a98aa3b10bc26d93b909ae1a7ca6b851128e22dd478854d789b6135ca6b551b85a606a2a8cc7a70e8e115c5498a9109ca4d72a3fd47f092a12845355517825e4482a51c5bb294554562e985aca523195c9485513812a025c16d5511825a0172a87d4d30c2953f604c94fcaa1b145c6a794a183b60b5a306c6370c1906060c094a0a3db110c8f6550ba05a1332143c287051a16b2a84d4c929a61842a83c2e51e4954167ed8ab0aa0716ec2b6504980824122a80c75721c553fe02d856aa9fb0c3c01854fb861e47f41d94b29973a2ca45f754f9821204ea594cc0716522d949e88bdca9c30c6c1d954cfa9c2533aa7bca7929eb0b7c4fa5341a682282aa67d48d0152029c2dd8637290e4dbc049856b0ae6152c2a6825d04c20b6c0bf94cea9e753540b4806b006151960609464a9e348c48b454ef829a3e4488794ed852a08caa75c2990bf952e61f8836c8d3f52e434f54cf9ea600c421280cf299d163e7a9858f006153a60a3811aa957135c22581812956539e9ee84cea9cb0b7c40254ab89ae52ac26583b503023d4a0bec17d09953e0e16f8f82a9c316ec31b908329c1538e7df82c102d1538602a83450b7618dca4380a70a9615b413094c9a992185a4b6cfbf05760b520eec17b05de07b40ee495592da0b7c4aa54df93ee537616f8a7aa9b70b3408b8632a9b3534c30952399dfa48e478654d78cb60534a04848b01aa0db2a6ac14502d1534e06180c50bf919e678a8edd0cf23c42a68c3e70849533e2fe8614a99b0b7c51654cb852e08caa64c42507d2184294bc2df13ed2e9e2738ba696eb4a5c5ba54c7868a53162a5856ca9872b042e58abea94b0b7ca5248d782fa07b40d548c991ae232427188baa98322a424888baa96b05e409381ed03513b7e32d92909d733ae476f82ff1cd152ce26e8f21006204ac2324f839412291450d8a3913ea52cc7c14abb95762b0aa54c96905be25fa57cd4b529522be26b0cea70a2e14440ec8d60a97f4ee4a5ec2df242d52ee0a48168a97329ec5468327153d3e4632d8f90a96f0b7c50553b9a77229e454e849d15854ee69dc84a1093e29baa5acb29173a12745f754a98942127c5894abb957252a234fcadf15a62a7c55d869f1f1d52ce51c84ed14552dd65b484ed16e92ae655c84e5158507760a481dca963136c81d54af822618ca970c1f325c15296a528a3aa95b361c3cf8dd2a957135c26454a995162ae454e8f8314f1529e2728f82a94b291c4fb8a0b143a4eb47c154a38c6e521aa50c44b0995527e2508a1ca93b274c27689d0a93718fc5df53bb8cc23f4c9dd52b783ea4adc29d497d85be25f2a4cc2df1511525e50383ff13e52b8e2048b0715c5525616f8a6ca4d749ac913549385be2a3aa48ca8105be27f2a47cabb05be28eaa46c5b92582522e31b9224a583093c2a485b90b6216b41f792c1076552262dc948789b619d2011c015004601a4037834b072d521600a802300d201bc1a5839aa90728a424d89f2a8e751cc89d54819efa28b2a3fca6909362a3a577caef0942125457d4aef96ce126c57742b18562116aa3ec6570b1151ee2a18f8a978b18f43208bc4a8f3060c26751bfa37e3caaa3bc5370a7a13fc0f754758a86165aa20c41b288151ce8a89426a8e310cc2188aa0a2df17148b78f88a8c30cb4a30546f89ee4372a36ca9f28d70b7c50e546984864bca956c7732559519e3278666a2d71914276843522d619eaa32c0c50a35518e17a817b05ad51861958ae8a8bf0bcc2f18688a8bb07d429e4fa985e63ea416a545ba3f23caaa2cc49916d5515e2cb91f90965515632b86331abf15446af5453892a2ec2a28c4ed26b945861909160a89f289c7be8a16a89b10cc9aec7a70f4a1d645d6935d09611ee631e87b8a89705cc85f544984ee03bc381511fa23e3f2a972d2e5147142fe24c90bea88f0c849ca5445874a4d7aa21c09b079151061b28394a87f11148ad543d85a60b3aa1dc5c109c242d2a1cc5db23e61844830860ea86f1ddc6a052f3a5e6509a796cf2d0cc91a3e27085c10d1d1c061398700a86b090c2e08598a81717842894f2d9e5a46c28dfd40b22e13fbe7f787708ea7) (q (ReplayFast.packedGroup 6 0x1b2601b86c88ecf15242d646f18baa1842326c5d50b5914ae26a8dac88eb039c03d4281867608162df91dc82eb153c865405f82ea0344066851910c201bc036806b0c9a017c31e852b1f121e945d6923309ce3f2c77c8e8b1c5e375c14084752a4604240e18139040a1bc2295c05f10c21264919405f90c219340ba80d1019a1464035806900be1d9c2738491246a228c44081692242077c46387c505ca1f1c29587690eb24ad47ef47c7907a1244451806f00d601a400a802107f20e5c19d88df0ffa088410c8e7108e638523e2c06f00d23f2c3e1876d1e920fe41ce4767880a1d9a02fc64d02ea03440668519080a017c3b3c6671171017e430806f00da01ac034805f09ce191491a8d4b1df23a2c7178dd70f8e00dc23a810902d2077c3e288a32242231c29487690ece1d645d682051e3e3f7c7e5830b20863f823e2c4750c8a139c29487690ece1d1c5d682051ec63f2c1839043212519360ba840500d601a40b481df0c9a199c475464d840e221445d886100de01a424c8d3d0f4e1ebc3a3876d0a5223248908819115105d60ba88430fca05d445d811d10c201ac03494c1115245243a687470f5e1da4326816f03be1f14294464d917634f416888ea82eb047406880cd0a322184036806b003e00540ba8135031a48cc2738d4b246a23547458e2f1d9e05841038e6501ca193414080051f5e3ad473a82610f3e3742326c4e70f724514451417582ea549440941758c9a232406880cd0a321f2c0ba9235249905d63e582e310c212640358e2f019a007c097818b1c9a06f408690370d9e1b6c0ba47cba46a218441e84990fc204bc3e547e190c20634400464d90c203440668519087a201491a864d0fc220f424c90cf0f9620067a392fd10011f8691a843d080a218441182e3219e1f82411c49900da01aca9382ce8c9b10f43264805887a0344066851910c2139c326cee710251016202864d0c9248d4464862f245e437403580691e8e05a443084050c92193491a88c90c4e007c00a813509aa081c43f92592a3d10163e88861080a208c24f862f101a20147be884e901b433c3f9480590c21014411849f0cae0b7c414880d100a4e52411c5cd10460b843f04823880a18bc411865b1171208e86788d4880b10142e68823246a212e16f883c8d0718bc0c1868321b9208e20284e11046193c8b488b89047193c202886108da195441147c580de01ac76184771c3d17364308873246a1924326887b09ce2152202c5cd080a138431787c509c22184037806b10ba138c24388548b9b0b7c2e648199ec6548429645cd880a1384430862f0b9a210c329881309c620643e2d0dd0fa11736270886100de01ac273848710251016430863b01a2033402f86630f5e1db445a846d0cb2195428c93f70f8a21a443d87b90d420a142e6884b0a4e14a420281b9213d4fde32a82df0c76198c3d7876d27ee18bc42187cb0f720b9486e82d72896206221bc109086e11ea45ac0d1019a196c32a952d0a3222d2a96c65b0caa22ea384c3df03fe1c22a95c3a10b5522d6037806d1d163be4a91865911691f9609787e4aa5317042c5552785ca1ee23f2c2e30fc93b9e86e8ee6aa4b04bc77355238aee1a82a90c32107f20e5a464c8611192139c27288ac90ff21fc2738884a49b04bc926551f81a202fc037806908520e72a8ec33b2479208e47584e711712016190880506762264411551985ca2242a8ac49f1f995426272944ca9e7085c8a554e98886141424754e58c0a45b68b68660a9c718b416651199f1244643d352a58a821ef43df87c10ee61dd434e92a48e03171c31f91d30a8a16649c5938d07b215ec1018700a19716e4865470181de1c02a6cc6a700f1535e19d91dc91ab11b43f988a309222352a67c583299551e62da9514a48b135ca3c50cf89ba433a6c0c1db1b01429e06f90a68303135c0c04b3b8b7e2cea89bc4d5226d019603292448d2f018c34b50a183724282004c06300111c262bb87290e11531e0db94f8a98b1dcc2b254c38ca217c434454a58b7650e47cc549b80b20d12a1ec1011f9107de2f081f6a8230a348be53f783c214a27f6cfed0c1d4db612b82d8a57b355c6c35197829e122ca5c8488a1db053c1665017857618ca7c8c0311f07049c0bf8ec7888e53a275ec54b067215aa72bd4c70ae5390e53985cb14e936fe36d86a485cf135c1734bd18b0218ca5d3c43308b52dd632c858c968b196479086329677153410e856c80bb4e1c02e85bb26de494c10f834521fa18dc8ad405d8b7618dc33a84db0b760174a46950892db3cc45d38bd085cf465ca55803080bb16ec4b6821d043e0b9c02e88810ad6152ca8990ec92db4f4c173c5bb0c6e2cec4c4821f290e0d1412b863712da3e441734b3b8b7618dc33a84db09ae16ec02e948d16522aec87e856d0a96535c7c1469f85be286a02ec05d2709163e2a6950280ef169c307405d80ba136c26b94cf031a523403b90170b1e14442498dbf1d8e3af476780410782029418483d926da1abc33187190f4e0ea41d38759095a390c0cf8e570376425459d8b448b1f01dc5ba821f043a48f426d84d70a961a7ca89858ea1db00c40bf8788a02f4fe40cd4f03806205fc16b4b7580ee4f4a34fc63102fe049ca74407780ba136c03b82e789263b4203bd48d00ba136c2dd80772a1226247c840778b76) (ReplayFast.packedGroup 6 0x4bdc313862b0912138424583f10c72498c22a8a1d24c20b94167828f05a9498e313862b0912138424583f10c6e18e493188111426287406c863d24c245cc1728a1704a60b52931c6270c561224270848b0c6e114c250926306ca0b8496888991209498e4fb89e923b74d747e94f5d808607d45dbc9d105c223fa409c04306af056c6794043823a010c0b8816906ae11544098bb70ce214f431b86290c6a053415e8a23145612844f3954511322dd45124bb790260d5c08e804302d218d40a68b6ba47e2882409c11d008605a40a6881315ff0b7ca914813823a010c0b4814d06ae18d440989a7893e0b7c5564813823a010c0b4814d06ae1154159881292573d744d248138ce206c404d95410ce214f41fc86370c6a204c4d38bb9167e2a942508aff22062edc15186070f3a0f2a409c6710a7a0fe440982df14fd204e1e591db0ac90d5e08e804302d20d5c31c814d29250d5e31c814d141904960728078808719c4313862b008611546538cf31a12057479c8c7d0a7a3484a6381b70a4a1b443718ec3031a0494409838f0915049631a8639242e047c9318949094224aa021cca7008604941ab875582ba33ca1abd54b0a4a0d5c313862b091612243aa8d2101fa53423aac3911a410d5e31b8639132e2dac10c8a0c824b329c65e86270c5655341ba8cf302ba31f408494c70d9e1b5c3748fa70e561d5425285251a423ce41c88d091a26122c183812506ad553631b804d0442082c3379187206609aa091c7210ea1010e338851d0a7a010c65380fd2a9a1b048c38087195a30c4019815d01be065c0918c6c808714740218ca72a9a461c6798c4702ba037c0cb812318f955361ba84a519e61d440ae86cd298e31f2aa5c6370c722dec4cd821914215526684805b2a6d2bc60ff822784ea089a495caf1023e24aaaa3d223194214842928d1eaa8b0e3468449478c6e18d44a3894caa872884aa0c2df154554fea9787d8aa4b143483d4d01874a3402400c1cb2a5e189c315880101b11fce31a863901b254943f988b8aa7b108444b553b970e497c5ef5539894254e2579cb0d24be2bca212c0bd01961092a9cc4a316f554de31b86391fc954d606a866f07ce3d320e5c6270c56073c0e58488aa4b54bca9280d8aa670e4430755318c4e18ac0a58489039e05a24a3c6370c7224ec24f8946a393047433886350c72421c8e488a4aa5f189c315806b00de122aa96c3f307394416338866f0836401c8829102aa4f0e448c355258c4e19bc31580c506c2105c7a68484a87b107c30b45df85160b52199c5df2879049631a863908aa01141838333024a2dc44cb8b698a8218fc80f49418ce2107444bc1f90a79204e31c89411442047c5b447d98c72225c3ec811f1025548e31c8a8f13a2047c48b4d1188e611c4688552186d2121aa8fc659059d515e1d29456a98316e4a50c54f0b59430e2a285c3218551e62a785e50b59512e053826ea10718e484143bb863613041dd5449a95e00c288ed11d21bd504612582daa07b006c81e4fcf84463f3a9fbc5bf04dd4f3e2df856ca64b3b7c01852fd87ea5042735c6530a1e1a2a22ec32708b935760ea94a09ab739ac6ae8d5a9cd739ac11c82371cd939ae735823b1cf507060de81c11c65351e030806300ce351a382c2ff04ee1c1295ac209215d4abe21d924d8cb648d60a6848a9a5f18e46975233a63641847ba522f89ca489a7b5c64109c63daa091c109036e048a90cc4d309b6062a45dc4dd117547f621d90e69fdf10cc2a1832d0abe0e947f751e7a3ce12849b951cba36613648d6c05908c53dce7b184311ee545b621a91aca28b4c9416d4ffb87ea4222383c54f28f11bb637686ef0d2a1c1c7fd511f89ba11a288cc5c70c863db2851c5d32145427e33881aa9b3f065c0c78d9e9c83023c0468e409e1311cca634e8581ba01ea362c1b901da1b126f3c5f30bee0fd4345437187ca0dc26f2c537020214e26efce851de615dc7844ddd9bba31fc0cb8c2c9bbb064c0c78c2e9b27377c6c94d8f9bba363a6efcde70322377a6eecddd0322379271ec197032638f282ad16d0c0d359606f81971aca41540f55093807201e2844c2990bf141ce11982bf1f2941167a890aea0871364844500b86160f5c1aa4fe1806a01e27a4c0c101aa109a7a3c3e327391c7e38f86b89df301341108ee78b7e15aa767c5b929613b0e07690449d6b03ec14482ac9ce30fac18a83729ccb040c1c880869c9b171c93482a30f3138be1468ff71e81387e1f083d50a4d1d9e2db87668b931724274867a921f13d448784c89c2b05340b742a781ce0a9c03d4dd789c614a26e8c3cf081d36fe24c911e9b5b18fc2e5867a9a9718c426584cf063a4f72475c4d72075237e1f683b291ab100419488c98c06472c2af48c78b8a45cca3a83bd0c0522ee7908462916b47f42eb85aa91530f4c0e3944891471e043e0488587621322440c58307351c062e2863d0a8a3f4c792926b0f4e1eb40e387850f021a742bc80670e0121fe957859690bb016ca7e484389221dfc9e78f629047125488c481980d60b5c08a8030900b1dcc3a385650566116a400d0ab07ca121235fc0610d7d05de01b810b031e03940bb8dbf00f11ff60e2847129f11f961ee92188fc303f403481db20150a3e04b828f01b11f2e1eb830b06a51f1e1c383c120e51f1629081bb23e9))))) (q (q (q (ReplayFast.packedGroup 6 0x16f43058c850e52323c64d826104ae00ec8d18c930b5a182c654827f185e326caba87b5097a327c1e0859515cd1ed63058ca90c6e18e420b84bd290a050c64f81b307b60f043da4729aaea182c31486270e52162465e826104124294019805700f21a943588c47214e319a3d1cc4b214e30aa394c729131232f2394cc852aea182c65e826104ae468c3948d0d004200548524729a0fe34246958cd119b6344c18383df0f4615dc3944d0d997a095c20b93010285321631b842b251a32f2215c6370c72006c80d41438c6e0aac2de89bf138e024c8cf410fa9b21aca009c6371dda32f431b86392046004c215814302c2343468481430222043c0098c85028604440878013191655d463c8fad212532161c390930d461b3463e9037191910ae0a1810f00260aac31b8eed195a00e4215801f004a26fc642807102dd32161e685ff024e07ec677851d08323eec676442b81aa050c0878c710222321431b8eed195a004c00f80252a62460464b80e51f5a10aaaa5c639204554c631382caa2fb55d403c4d0d81ca329a215d5752125050e0a18d26816f02dc05781c31f5e33ec15b8ccc8287004c038801f004a189c31581432a62051c21589be8287004c038801f004a0aac15485ff1a1a344406c862b0286046c0e481689a2318d431c84170832124a686c6371dda007c01286711a22147429e853722fa0fc41e6954b02b634346288c6100723eea686c03700863eec686847318ed3eee074838908263eec03c554b80e205140b64d1180e218d431c849306ea535431b8eed0c56344408d815b195a33d462b4d11a45a06340ce879f185230c467acb6b008524ae4958b6b176731b42398cb296d718d431c8b6b1766124424c8a1a97672dac31a95832a952dae31b863516d6552c24a8bdf043226d25b5c6370c6a18e4248849908a524ae31b804316d631446308c4f0a4a24aa384c6270c56122c31b8cad19ce33d46778c7119d2330c18384730aee1c2451282191765004e1558019184a021c00f8025055216f4009860f1a22177406c81432b0d31ee239846f18f5561e0d9857506ea041c6908c7d02721b5c39595870b06344c1e8835908e6349aac3c6270c56547c16681d302c6046a688c5bd05520aac61280130c1e007c012802b0c4e08cc0a282cf059a31f482f81631a52319c6938d0f88e2010a1c9cc751a1e31746888042802700640438637003e009401586290c4e18e430583910726105c2c380d9046606cc0a18d090c6e3bb40838cbd0c52189c2c380471a5631f46898cd100c604e418381ff0aee3d544158012ab0b0b7c4f65583892a2912ac0cfd7081d55fe1df8197193d55f631b8639068555e64ce898904d955d6aba9579070e349aabccc252af255ee68983791a4d468e017801d234555e6abc83750556021c025801d1a42319c823846d0086349aabcd5750706349aabbcd0900aa54daabac3750c6e18e4ab9c3431a11174613f85d0aae30504004956f801e0d4a57ace6f1d0208dc6b4492d95ea24b408f89eeaadb07c429d4db983e214e26d8cdb91b6234daa85c2171a6937b628b950b01b137ae6f68d45047237aaab5cd5d0a3155a622b874b8e961ddc2af556794e60b7c4f7556581f6558e0278086aaaf44a41a1505baaae16ec2a385db0ca2416c2c355578a8e176c32895570b0d558621d936aaabf136c0fa9102a37316f48dc555d819202f40498097055a09aaaadc099012e413a450c4030a59227604b88a10e0e227222cc431092a1162aacc33b20f9418e049809720c550561d29415095d555e05e936f0b76183c1c69040aa17032c0638099012a542a82ec27d0d2d416e06580290bb63d6c307841b06d538de2dc905a9bc7024c04b91a09bb7106c1ce4daba0ba16ba6c6cd8d1bb536a66d48e370326378a6d1c1931b5521de42082df10ed364e6d18d929a9b353430742dd812e025417882dcaaab038c1df840eaaa706440f255518d0a4e92aa7c5bd207555263209373a6e64792aa0c25905160b6c0e980d8aa47524ca63c24b05a9524e018818905ad49b62a4802d049e432c82982db07de06241d95263812e026482951318b7e0d049364ff5849e34d47aec26d134f03d405548b98c6e44c2409c5051fe92036338853c8fb30cb48f24207984a081c69041cb8396286a147c37f070a0a3a215c48907e2122a147d5491a25081e1bf8d1283970cb450440438396010c67941cb851e18d4315952f0fb2203445c40439eba204c1478043023a189c3158207134e072c24583610855269e147863916d6524c1478b6b0c6a269c147954296d718d431c8b6b1419476e1b0848a884b03a40738ce0840f010c0b282071026309463e8ce5006e042407384249ebb0a3c31c8635297d10ae3388dfb01fe421c199442580f21a8c366813c8667189c8c08ffd059d081e409828f008618a431386350c7219bc3158375040e124c0e5848b09120fc46798165184a0e241c38d211a120404212842b0a2a0ccc3088aff9ffa16221abc10902790a3e0218357008607d414786392495114e5c3821913410a3e57f86270c56122427984e109f60a3c02181f508a6047c31a82df25ee4a648ed891895ff0a3c02181f515fd0a3e409804303ea54fc0fc81f10c4e18ac7ae848909f613cc313862b0912138431a8639051e273c4ef89e113a6114c8ed428f8c6a) (ReplayFast.packedGroup 6 0x58c79c8031082e0c7c0a180ab11ae0eda011c1090d2d004603b80e519e6043c15c82b70046096400880132aea424c35186cd1f6602dc11b8fa119b502de31c8c6f0f2240dc6298c830342323a03bccf3021e0adc05b802304b2004401c8c93192208dc7d08fb30d4601da087c02304b2336c011807119e602dc008825902ee066c0b486390026323c0d08201021e0394277410f993231ac0878c7e89df13bc67e410f821e40da277c011040200e48c586ff0d4e45f20cdc157057a313c62a8c5918a6039413e8fae82ef02dc679802304b200440388671023a05a4a5d806b057a05340a1817719ea344429e41779946336466680e504f63eba05bccf300460964049801100260aac0b0815b016e07c40fa817703360b6a1efc08f20b90cce27f907a833719c431c862b03160b5448782b7066601bc29a953f046e31bc6648473199905de338862b18c631546258177189a062c16a890f056e0ccc629806f2a5e08dc62e84730fe905de10090370d9e1b5437e8fa52316066a05bccf302b605840118259002202dc6318c5518962dac1008177031a067436e8c4c8337316415b908518a505de6fd81b3039a04fc62c810f8d9e1bf48c540b799e6056c0118259002233d466c8c790402042405b81390d9e1bf461d8dfb039a462c67d407d834e323a03bd57500f9008e0088039042e004c15585bd04da55d40bb83f901d201e435186cd004630dc03b8c290ce2310c0218b6b0a7a07d40ad810f185640dc61640778ce2055c0b08c43185614f40cd8c2e804705dc0749575002200e403c86a50d620fe42de821704da465484683bf07be0aacaba879f031a05dc0748011007201e435286b1211a465435186cd07f216f410b826d00c2004c3388639004601dc09a815702c2016429e8c9b1a0a31cc0cdcb6b036e04fa03bd57502ee03a48ca83bf002200e403c86a50d6242341fc85bd042e09b431c8c5b00ee317a011c18d01160fe431c81970326008cabf8ddd19361f24169830f194a32640cd83d3038e169c35d82851951008e04b86370c72043c6438c8b0686010c5b580232209043e04b82d3039248b4087818a87bf18e42de8ce719d601de1878077033505deaba85bd0022085c13680130c720aac154817707be1bec09a8015003a016462380dd232a1e7c7f086a309de0b4c6468191194d13be06e808b00c218e43978cf9194213bc0dc8191033632242d387c91a46347c14283e10d751cbe06e808b00c2182c39783c11a32329c6958cfd07c6064414281b9138e323435d81d507c234a23d5c97705be2582397c08b19ee342c64d81b9050a064435d8c8707c2408468346fb807219c40c681ad0f3e30bc07280790d461aa436686e505a630e40dc81e5186e14740ab8c4318562dac09f43df812e18d431c816102a654c40e683df031a07d43cf8c41188620042498b6b1a221fca1efc639026a005402c8671039a457c0fd8419188214dc06e919507da13ba0bbcc672aea16f4008821704da004c33882ab02ee33cc1ef81b10df605246538c47215231f237dc60b2aea16f4008821704da025c31486270c720aac154878f0b0e55e437d8417138e14d411b8cd08df718a431385870c7224b42bbcd2b1a2615dc66843df812e0aa40ad83df0f1e31f46938d130ba311cc02143df83924b7a0bbc09718821e7c0c681970326328464482d30392062c9168ced021f19c4313862b02b60b3c4878ffc802355d40088177188d004600881771902095c8d18c3f021e0f0c684410f81d24652008c1771902095c8d186370c721ed400840b381ba4652008c637190246740bb810f055255d400880b31882182c62483e107be31146bd90aa816755d400880b3021e32040bb8257234632148ca879f031a327c277860b20ce174468d83e11a2d17461ed83c11a1513be68183c11a2900460bb8c4701ba46540bb8c4702ee320412b91a3021e17fc6428c9f1a320f046818cd70c16342c2ca827f006a022c03080790f3e1a8c0c686fb0e321cbc35d9067048e1744683801109de1eaa64fc6390335321612b86290b7a16b43058d2083374f740cd4c8182ee043c03082ab055216f41368c31012e022c06e80352aea01e48ca879f0d4606346408cb70c1632148338cbf196232ec1e083e1196a0f8c80e8c6d038a1aec1428283195e32ac0e6806d22bd32060bb8c31006a55d406e80790d5a1d0c3cf818d232a043c31b8639055617fc1df83c3196a32c41878c9f069632cc02c83d118a2104c0c9851d245a320264fc06f07f205dc61880350b7a09b404b810f0bfe183c65c92fd19760f4c28f8fba991f014409a4c3b84b2067416d472980aa103e31b8639081d043e08780e501ba323c1308c2e821f55d408780130c7205dc3948c9f193630ec3cf818d032e3a7462d4c9f84ae468c61fc6370c721ed602d834a8e5318e46478cb118621e7c0c6819718a212f602c8134881f0c3c1a5410f821e05de1308cbc821f12f4394803b002619c431c85bd0bfe043c6208c31070a095c8d180790d5a1d0c0068c45081e0fd43da8c3f076612ac2628c2d035a06d40bb8e9d18511ed61de8dd0881f18a462485ad07aa4f7420783bd187d043e009957500761ed40878cb68f6b00ec31c80790f3e1a940c681970d623a748468c608e5300ec6478ca104c20e14617810f821e423225ec0610c52)) (q (ReplayFast.packedGroup 6 0x1b2263bc1ad00a206aa63ad0ad0f9531ce196941298e313e429d83e5090d31be80994eb05a931b6088818a98d703cc5a4c05101552c1e2ea909695c72b8c5838b4898d30fbc9054c6592da2fba630c5b9049e09b262fc4030c050c7618e83b88e171dcc38591e90ac131767488e79046e362a291cc5d1ca239dc2918e7298bb317462f82371ca6148c7474c5f9ab2148c6c44c5da43e3a225e7c5d50d112f2e2da90a30e0e12342d44ba18cc20a8c7ec4b67829249222e9c5d302e917662ec9056915f0cb42af47b7915e1edc31d8aa185e21a2237ac6f5236128ee222836709151ede3db88af8c7a28ec31e92e6915b0d9490d47b797422f2c2ed8bcf0f6e4cec51747b7a3f617c42f787b71542190457d82f10c761a2c2808641115a136c62f48ad8c8222b44578f270a7a07bc62f4aa18c8247ec5504aef83f214ea3dbc5c118ba13646308a810802180c3ca874723f60dd4320861b16ce2bbc3db4c6198ba136c320930b09f6317e170893e98bb190462e91fb174531762f785f10b82190431d861905e21a2c83a8501115a22bc06c81f90a7a0fe430187950f0a453c2cc4ba18c8218fc5d04bcb8c8218fc2f28ba1979647ec5d04bcf974a2f3a62cc09907da45ea62bcba109ce2f2a62ac1d52831314e31782ca98a308041c28d76989f16f42134c4d874a453425948c98a822322625c3a5279a45b2624c3332a7a036260fc06d183d31169e0805c9887170c3014c3f8676119c318923c987b18b431790e4987710d4a284c39a862284261bc49521fd30c62dc94c104d217048e74c2fa1ba49146ae9242985b16e412785b0985725b433d4c29880a53c2613c29922fd1c160cb8704984703b483b4c218be617ec1f785b0983f082434d4c198932127c5474c15861a0daa074c03b070a03a2608c4bb031505de7ca82328017021c8aa817680130f440db837d08e60024005957080130df40db84730011303e2a4857091af040c46b4c0d8232302e2bf85850c652f4609d8f570f952ece08a82c305ad25862be8bd0928f1a1c31685aa925b19641178588925742f49b3490f847211d246bc28d1f91002600483528feb0ddc82c47f38dae1cac1ac47a388ee0d6239ec57513391cbe1f983728e13070c35346ff80da18cc7df81171e4211321aac29707e617da185c30b06a91bee300873c8dd701a407d80d88dab06e413b86ba8d4f023c13e8fbc84531bac1144225844a1bac03f469b9f7e4572074c0e900f50eee1f683ba89df13147af4393814e06c21bdc0d903ee41ec1f38612840308046b8837f1dd108061bb837b1afd076654f8ac5093e2b7a0a8c15102fb196c244414389ae05f205bc435282902766c88df68093012470183c11b2d01261e183bd1b29004607183bf079e560404e4001802200040248c11028605840ad8c0d1842303c021847308e23074611806f016d050e0088049183102de0e78142809302dc03480010c4e07640b2815d189e328c6358049008611cc23882cf193a32940ed814283b333bc05b8c570002325c034804302b2000464b862718e20b2c2398471039a33a4678814387e2050a0cdccb918da32cc2e88c50816f00040b1815f192d0006679800100223092000c16318ce058c00082b7057a077c0248c79016e33ec3c8825904c21b3c66c8cb90dfa08048c5404982c60af433886290c4e16f4021846d0092182c03b8587131255e48c3910319ea2eca03bcf35003a3992024c6710c6a18e429e84930106008c495860f00270fcc00940238c6e4062009d4cf0b0600bc1b940018022189c2de8001182a3334661816302ba0b3c6298c6f008642a423984711866332466791871b0254ca000c001002601ac008814902860f340a681df0c6a18e42ff8c210046124c6888375183e03b4292841318321cfc0ab86b1181a429c67a8c0b04c2304a009c00102aa057462b81df00020554011815d0022004c677402380d619c429e8539083207640a1401383be19c414d8cf5195a098412b81b1186e335406f8197214e00f435b89470d661bbc7d0941f236100060cd80770046004c2ff84ef07260004024869b187a31d48548c5c8d3703b408787410e7e1b4435887a30a6b06dc239813e800318e40b1804b026a063461b8c7119d233b40db852500024252277c62709de02da1c9c19b1e72182c31380770c56122c0348023055234440a180c70a6a0b3c3f081d3072631ec34d804301be30a234dcc7b008631a462d8c65189a0a0c34d45358c4e13be0b182cc833701dc01180110bfe303c60e8c0b036e037c6108473027e1b5c3958743021e307c30595752312309a087c3d10a4a0df4209407780223094313802300ee0b3c31482ab02c6043c30583e5072216240438177803a0db2087c0b703be19c40d886350c7214f40248525021e30ac6258197008624e424a8948821f077c338853d18ce01bc31b82ab0b7a33d48548043186211c48ce8c4503b63d3205bcc4318f242a46314049988231848548c768047077c3138023059a004431385bd059e0124307952718490126008806f07e6050c0e98c2502c6427c6f9402384b20044024860b00ee309466d8c7d1a42344c0b1808f04f606dc07683d10046319a03bc6270599012631386290b1a55d41308259042a00442de85ad0c1e309479c87090126004c33886290c560aac0348049230e) (ReplayFast.packedGroup 6 0x281223cc195148210bc21e847909c628d2022c459144e1a5452d89db032a29040f0890904362974227804509c64f7c51a445988b21d1c34a8a5b12ca276c0ca8a4103c2242410d8f7d142e11ec4f88c45146a20cc7ed447b8d2a296c65286532a4a25946018a530e7a1ebc3b681951482276c0f089091efa285c22c87470b7620c441a8c0908f6138428785050a4e28d41fc8fdb22563fa419086eb073d11ee32995250d161a1c24485e30296075c4df847a994b25940ca8a4113b607844848f7d142e11643a3869514b6086c52e86a121ce30262178631280e115a601c1951482276c0f089091efa285c22c874712ca1a5452d821b14ba20c441a94a526de195c350805d06420d9422b842f090911664b2869514b6086c52e8831106a11624b2c9db032a29040f089090436297424c849f289d1cf610d8f8f14b910b6180842c8d2b086c52e819514821cf450b849f13b61a544b248a3a51e1992419c32714091cf639e88a3144d1d2e28284d51d424c1c869473d843629740ca8a4113b61264320865f0f5a1ebc34e876d140a100c29683010c0d086e91b874b206a294c52f86430e7a065452084e7043620cc52d85f30b8e3c4a419c1951482139c81a8a530c86248439e85bd11d64c645029083146a1d1c3ac8a171ec63c7c7ef83bd02e643bc78c482f89ae49623dcc5bd21051cf639e874b9eee289a39ec1951482124450b89db0cce18bc8678c028e2b13747c0447b8b7650f222cc7a71f1e294ca528ca4886f28d486d892082431d2c7b14045942e289c2188641032a290424f89db0cc654543d387a503c21d1c3a784591ec611ec21b804502421b1c366879083c710c4320849f0cc654543d387a50f5e1d1c3a7876d08b23d8c23d84370a4e01140db812101da1b2c0f146c5810a029c08246a189c2297c31e821b84361a8452d86c514ba065452084991a7a1ebc3b685270d2b065434a8a408d8b1a8452d81950436290438a87c30eda1a54362471594be065452093ed206a294a362c19508da144452086c5142e124429346c5aa2e2482350c1950436290452f86c50cce297424c86a08d8b065410d846d0a2218bc236819523fe30bc48446a1832a290469e86a10f5e17043b685bd1ef6149a10dc1951482289c7bb8a5d0436173e24f8c088437086c2ff8a27032a290452f882f10663e2435087b90f5e0a14172876d0a52149c70f86c527961c5416a873d0b9d32be16a83fd933a4f2a10dca270436292c7bb8a5d14b6297c0ca8a41106220d41fe8a530b8e1a84251849f13e2285c885843b067604a409890d51ecd0ff67bb8a5d0cae32bc2a3921b07fa161a657ca5b032a29041b292c287fb0a5c657421b944e296c10d8a5307fa302650b88a39efa24823fac22f04290ff652d81951482297c1fe8695880628121fec19514820ff424f903514b90ff60ca8a411ed23ddc52e421b832a290452f92ab0b8e31442a0911911461ef43df83fd0ee61dd48a5855f0af6011c3fa81ff0e461a5410d41959242065452e863509b619d40fa8c08995707d426d853c98a3171c95292aa986f0cd423142d983a20b5a109c65526e20bc4963419592423144270821314be13dc51a84fb144e10d432086610f4e1d642588173032a285c31c84d90cea13fc2808831106a463c053825f01b20bcc16c4195940a31441098a5f09ee28d427d8a27086a190427084950cc61e9c3a387591ef230dc2588a4b032a18dc48484db195619d2657c3f50bf1084e62884e124c20b947e989db180631442708831106a136c16b82d5030605fc51a8c3b26ba289c2198212858f195c1b282c6995716fc502933f14952596a00896498a3314465589da995b12843dd4cab89b6300a654c3e9184d31466288538994b3e2452f4ca1865a1d2c87f4c098b7a296c33990350a7a294c29c83f909c244646044c5385ee481a628c1f51241302691b8a5e98070b84484445d89421172109c213142d30066288ef497fb379421385368ddb1bb460085cb18091bb62e285c717f901de6018c090b86301a01fc23503fe038401f86ec80170e441f280fd00d20a2473280770016005c32b91812156314c24441438a0e050a64fc5012175228e2a092ab11461f7264ec5c5255a479264dc2930bf51d4e3a986028627171c46442138c72196c21d91ef2396118c10983129933151c9b54c97a4f61dc2649c3a528b6165a647c541115d303e10b932c8f431414990471f8b6e303a158c74705621e8204fc04106621c7c04f4c8b8a7e18648dd85ac991308842de8fea990b40c4827498d8c823e4a4c1c9830d0a076c0d6818307ea146c4c6952f190a01ac03792291a85321634283f5209644d4a75498d8532076c3428983035a060c75383f5012a263482594eb2176203489a498d8d0a260c0ed81ad012a060c0bf81b107ea146c4c6866f287e19bc09680311abe4564117847f16e926360ed8685130606b40c183f50a360b4c4c6854f190a16c2643c1b703c9321632d94e1240248d24c6c29903b61a144c181ad03063a9c1fa80952112521c85d880c9307135c26d8ea68c13182433a45ef8ca213fc2f78686930326044c1898c99070c5c1b54c8193da31fe4f1832d13c9260e4c18981064e26124c0c981130512962e2942682470f74290846f06a6048c2524c7b87c60eca3e2c3870f8a3f0c0924c798216))) (q (q (ReplayFast.packedGroup 6 0x82442e8d971b2a0e3c79c8375009a364404a80c9075615d40518ef71e020f5c36c40a38146022404a81631b2e36541c780ed0d2e3b12051c0c9075615d404980951b2e36541c78f3906ea02e436c80a31ded1b6605887271eaa14d481b8e4e81630d6418584731e09028e0588dc91de639241df81910db2028a34bc1b707a2002434b810d1c9d044e08993c30441365e0aa81631c4136560af81631cb536468e882209b1336246c84bd188e62f426c8c04d20313626715838f23b924163458539160a14da3e7c2f125f650d434445a38c7e430a25cc7cf0fa2093c2d18d890c5a15242a790f5260212e4939906f0baa241434393b10f9226fc7768d349b13168c12790cb0c9a179425c92728b47093c2dc87cf0fa24c0416a82ed0b4634d463080f501b2362c2aa854f097249cc2ec8d890b5d362e61683ef2195168e12782d505ca4a642d190cb1b1617046ca45a3849e4c042dc87cf0fa2155c2a4854f097249cc2d185af0bae26fc3b1890780a608822d1c54f0a92093c87a93010b72168c482903b097e4dd2482c90725ee12e4939824f0b721f3c3e885af0ece432c48285552602303c6c4c24f0b7234d44df83af1fea00646c444b9920e093c2dc87cf0fa217fc6c8854921ea0b54980890509724bdc6cb85c10b8e16bc94c82f3265a085c69a8c6101ea03641d78ff50032062a6cbd2f70c7e539499688f78536542a25cc8f7049e17fc4838d9105aa0b942aa862911de0a8c25c86050f262eb48c192fb253112e612785b90b82171c2d7929927624c6c33a84b90765364661690cb07de1704483824f0b7249cc3e787d11b2224146cb86050f2a1dcc8a582171a6a318414380f5260203626cbc29b1a6a085c9968d8b25ed365679292f69b23093c31b85491b224c0432c90f5278645145be4d9191ee49cc47782a31a1a17042a489071b164bdc31f94e48e3f34d4630871f01ea42c26c5c635185a093c9ac864f260245145be90f492274c3c16f89129b134c1406a83b29aff0ca4a02410583f204125e1c4210c252dbe5b78beb178612445cc4247840609ec1234d7b8b72155c12685ac9aef01ec52080371b311d8e12787629aeb01b4018823308964f0a5d9c3ef2996482c22589608b53267432c85a907722ecc0c4844b023535c66ff947c8ff3025c3fc4d6f88e248126b6ca4709da28825d4cba917c1359627284e316050ef61de85969ac3247c51a4cd799ae37fa69fcd3f1cc6147c9de4d5f80d2012ca244d3f8a424ef2698ce0f1e223bc47348dd51e1a14941e18d649a47013c1a54d1f8886122268dca2d092a287237dc3d50df5345e26984f50999345634492fd0d151bb6339945c80ef1bb403b4d1194ba3ffc3e54cd58b7e335459d91d09a1b093c3b34d0b8a823e2a683c65509ee1a2a67dc2f7298533e632184e50cfd33d6201860699b3053466c802b088e4054a774cf1887643ec9578b0b061a118a677c49f1ef133b607c86c099d7481ca6593ca99d3246c24f891499cf0fbc1d9415189fa054266accd50ad5330e016801d0269007e00a801f00d2330a66cc14d02d63854025813499af52e49144cd5a1aa087c2b94ccf96764f9a664c06f073a211a661c13502d912f67b084bc997f196c7da910e87b70f6c0a04cb9887644f265bc0df014132d6156826699672eb48c14ca9952e172c54c491385c6244a283c443245a07ec28384ca994b051c9144bbd977a1322635c5152451204e2ea881298ab14348b34c45877e02ca608c2df0089302653582df13cd300e2718403189530064b68bdc961704a409880308b9f06d42e74b05820232a23e2c03b0f891e8e1ee87a2801303b4004410f81da043a57dc6452661297e31c9560916b16d445a48a38056228a41ac8351f3129761eb8d3094b714743db43558b060d52529c6851ff5292e06e8fe0948300d474247e588de1f92326c5b50c99191e32e8646946b135486941a7834e31aa513c5b720e1285e3299524940b10ec8e549f181ee42c24edc3ed2a1925961fa8d60921303ac85048a3803252aa41acd3b2871191e31e864690672bec58584e7160920c669f94f88ed7088410591b48e7b03cc85846a1898a315234ac0571f09173e06f95528a5b08cc138869688f7074c8af447983aa04440d18c1088b317741b18e2a84031164100838106fa0de46b7445988b211e41c383831ae911e677183891ad911666008ee4886f136429b41218a821254090421b865a127c88e419589464df43b4876b0ee61ea496e8f8a808b0654520821b14ba10dc5138499008a190432f87af0eda375c51a869514b624847e684e1123e12da21bc4790d2a296c21b8a5f0ca65494022821b14ba06545208831106a116450b849f0cca1ebc2de876d05ea14b44df83f90c2d116622c892088f31a5452d843714be194c022821b14ba06545208f990d16294c270863f0b9e3f3221bc21b14ba065452086770d4211ec21b847888f7086c52e81950b9e290223cc21b14ba01140ca8a411faa3e2221bc4e5086d011623c8a17008a292c4b2821b14ba4d34451447993b6065452081e11212116634a87b914b501164ed819514820784484869514b6086c0228a1709ba04bc883805d032a29044ed8045142e078448484dd025e441c4f88459144e1a5452d8965106220d4a528a530e7a1eb43d2872d0e9e11e488f83211e2e) (ReplayFast.packedGroup 6 0x370c76680ef0c02028212dc08121ed08fe6e181971cb5083e0258d5f017a021a0e0c08102b216141654081856e0b54168820f03820adc040918702ba05940b185850b06003405193d7044601c412d86730d1209bc14d8eb50c1e411c236910908fe08fc14289810b9d0a166cc808b0b5237c47088dd91bd20f8414280df1f5508fe339860f2082136c11f86f90f624a647e992f684b70b4415b918702ca058c051825a81430f0c05045cf9b8e39748548e248b5338cc7348dd52152383a235ce690a4a3c3212dc62b0cea160c2c28689036211ac16b84c304b614e494c90410cf234fc932921684b714e412d90410afb3ae4698420f9816461c337800d04de000475a41c182ba05940b185850b06021c06080c501fa0dac0e08447056e122408d8c0b101a481c0c485168383021c07d80bd230e00340348031041e099a051c04f071e021c186838f009e54dc03480bd018a0db41b5822f0afe0fba006c069009a0824011800d010e02f406180c50756028c2bf81c1061a0fbc1b540a380d201341048023001a021c05e80c30756028c2be81c1168a196484044119c62399c6e990a91c19028605084108147013400680870186028c1d545a794ee0b7c4f94581811602446d244c189820fb4a7045519cb237040c88e448a6b25444a284ed128514b691483ee801b003409e44ad97ee2f545c293c916a111361e783bf081a02867eb80a08827136423543efa7264c921efd2291df10eee585846686b310d454843578c6609ce22582728617405422292cc857f07d426d81aa84e71124018400d801a08240e0c04d0442151c77c41b386be30340184149890e110c28b413d8412044ea76899d05a903b654d82df143102c624a849f1349028e1048e2b044100460de8bd0801b3ce4058800d1c5a3ce40ae8ecc801b0134104822102260a5c10494cb0afa15d42c0800d00220dd41c780a3016204f41e8804d004601a419b80ed012e474476f8d750a5a1bfc6ec8e291c32384c18580ef0e461ac40a4825d1b35052601e819322c903b619d83370412044ca658575001a00441ba838f014602c409e83d10292025404980ed1bb238a470c8e131b360c2c077803d032637e439140ed809a009410494cb0aea008c0ac82c302ba05344b0844d09563a4c0e08e551d5e3a94076827d0365070607782731d9206ce0498089012a0f44033830b0e461c943988fbd14ba0efc6e281bf1b4d05260898209299615f40068011071e02c409e804d004601a48e88149022e45620a4d1d1066e532c2be8575052e0f4403383751c52386470b8edf1aea14b4048830b01de09cc70987251f7a06cc0e081bf07ea146c3428e228227003400880b11e720134011820900d21854089899d0466032411094670ace0cec3b391d11dbe05147188e291c3238d470b85950c0230145e0849517250046008830f04120134089899d0466035c1108767076900460268069041253f40118bb2801b0824026898905120884089833707de0134058800d014608241108989022615f41308289004600442ff8e1a80230dd4034814902b237646cd8e290a5a00f47098193002105261ba8de91b5e3984296803d1c7a0042006c0a3009a082411083371312044c2ba826104ae0dd41c780b1027a0f440768eb50bfe177438385db076a0afc0878413001a38c4788851d029a052428c42bf86ea1d0439f87250d620c2c70290a71b9904f6713815d1d8904e60b28ec48173059476840b181460e3c79c8375009a008c1048069016238247858ef708e60d5c11086d7066e1cac3e58f0129fa16a45d98e2b0ece41a411940b1871e0dd4104804d00d202c4458899d046653b4a6580c901ae088419b876723a20ed408380b91dfe3ab474a8ed707aa03bc0e183de817302e409e813908e6070c76e40b987a2018c36b86d10e560afc23987cb1d2e3abc05c8ed8857f018c75b8e991dba02e60778708816302e41ba80690aea08c415f83d107761b5c39580b10f460d642398e671e2203e462c43bb822615f4051804d00460824034903704420eec1ab84730a5a393a1ddc52d1bc10afe089857d046215d405c80a3071e0dd40268023041201a472f8efb1c0203e40b28221066e15a4256852d1c920fbc0de90370dae1d0c3958ef3079e16c40848efb00d20eec23882be87df02641f78d7507650eee0848efb00d216c477983bb057f3bf41fa8535039e42cc15f80e31b9114d66c08a531b9217fcaaa452d812a474408c9158895b0cdc32c8137012e35448e891591de60b2c08c83cf20be39240e08efd08e20eee256851f106102e6051838f06ea013401181b7017214b44ce8575022615f429a87910dae1b4439586e307763bec761819704ba37221ddc57507a202c43d183590b4e11cc8ac83bb1e2114d67068e0107a214d423987f28a5b077c09b80a327ca05aa15fc0b11d2a3b5c77983cf07bd02c61e880b082271964051838f009a38ac6c485870ce618c42a88465069502e679c8375071e3bdc78584730146382478486d70e561f2c78081df026e0134034820929fa0c3c011822102d6159c15f85a9176618cc3b3844b25e9028e79c80a302c63b32051c0a30222041c6ca8d97036e0e3c09c86d10dc602e477d8e490a4a3b0c2e7818d1b9203c45a440b9820e06dc0768111009a08241e88113133a390429640a380d2)) (q (ReplayFast.packedGroup 6 0x547dc469b802a1a6a42ec01510b9235e00a88d691f30054613437b802a0dea46fc0152a8122ee00a952291630054a494885802a435243dc0151bd921ce00a953490df0054a524869802a48ca430c015117507de00a81f685cf00541734855802a3c0a427c0151f21212e00a92e090930054a594847802a474241ec015138d20d600a915e906300548c04829802a26fa0f7c01503dd207600a90ba901b005485547f3802a417a3f5c01520191f4600a8f4c81b3005406c47b1802a3c9a018c01500611d9e00a8f208de353d409095850de20b7c10d89e283d7175412781ea8e831754865824f0c5a41bc16d86a10d0d19e62de883486e31954178930b1122502c3444121a46e0dc433c8a710f22212453c8a67065a1d0453581210bea29cc33788348cf319e43414741802a1d020f5c1eb0d0d19e61b884db232607d48cd801505be19e42de85f5000219442ed91f328be327c309474189f641d47ad82f503ee1084577437186e21b62391c18326e11bc616f89ea86e348dc1b844b789c23fba1b8c3710f221a0c1b8c37109b61d9c1b884db0de21c24a5e837109b61bc425b870886e30dc41a184230de21c2439187408ecf0d0c21187408e4752f425b46f98b0a432a378cb17162a29c43788b0d0f622b921b8c37106333d6c27d831907d22ff225bc2df0e450dc63d1837109b612da1b8c371096f1f4424986f90ece12da37cc42306862c9457485cf0df22c423e8c493162e29c45868ae5162a1ec6201940113090dc61b887a38d061e4648886ed85c6272a341c2df0aff0b8447c44b78d2a2b821dbc01528ed0dc61b884f70d06060ca3784b70afe0b6a1b8cc09281e1e441b886510bde0edc33a8767092a1bb45fe8b0915d2173c59083f909c2312a3b3c7a329ee438487f43b7802a0edc1a1951328c63ea40f780d90ece12545848ae90b9e3404590476788620d0c1c9811d1a0a26342e743718f2210c41a1940f0ece19e468486750f6212543768b0906e22ba23d8d1bd25b51e8e53382df13c51e461a1940f0ece3424875437186e22c823b3c32d269632023a0cae9164a173c58884031dd51c8e34a89e28e13299c53c93b9043629ba37fc61f115d086e196821b0c32186cab446f988063ba2379d33f21bd1bc692f8b0c8db329a416f89e483d741bc0f5864c86e30e941fc934906e2312c2378ee08daf0e948974697802a16d42ea860f03ce41b44a385ab20c218b45e74695a67e4ae233cc9f513ca27bc64089ed0242279a2e7caf728c22c5a2e6c01504e6221401845a98c66161600a90308aff11246a883bc880b17940ba43bd89ee1a1a0f5c55511bd079e2da86f0832f00547cd90dd049609ca068c5e523e1033e24c8f6a819b39d46c282371d1502fe2dc85ac815f07ac05781e680db134c89a406989aa445a02fd20f032e36c2010cfb30d46243a00fc5bf210500563f5805f15da0054aaf87d0802b008400a801f0442033c05f806d00d20ab46ad406f8c7e033200fc06f01a2007c168884a80df01bc2bf8829262e1e9c3d28785175a1f44a46881d008a454c915405f903a017a037c659243a01b403480cf017e2bb403782ad004200541108d5b0fd501be03780691a76376c02f40cd8b865392035c5bf2961017e202806f00d6017c9188486803f161406680d1003e1bca066c0cd017e01ac03483bd02de04bc0fd458580d201ac0b781f50fa1007e336857f107a1614430844f003d16162c2851d0b52207402f45a9893e01bc0358487077a138408e90d88b0b077c035806902dd007e035806902de07d400f457f85be0346068881d10f503462bf80d10cee017c33b806f00d645a491484e1246216a42e640d18afe03442e7885481a31614068806f00d638c423b8efa81a316142bf80d110e618f433187a5175a01bc03692ab0cf654a443440d18bfe19dc06880cf206a21a42fd85c71e2916162bf85cf10aa16143e845cf80de01ac8b4922909c216a47bb88728b53350c96788688b0b4504322846d0cee034406684e10a361614439857f206a21a42e384db03ea14f41fc8f6c8b0b1254a8b884e8aff21bc33b858510aa30a42bf88468b0b21bc33b846d108e017c2bfc41b00d233222bec05927d1142621e8b7c88bf142429543bd80d2359a1b4c3bd0c05096e31c94af08be1a520e0c54d041215b20a5c2f91cd502861788bce81030efc3c6400b810202842be857f01fa002c025808680170204050857d0afe03f41b48585001a052c0ac800b0382009c00b80930192096a0e0c081014215f40a583690afe03f4034823122fe43da0a5c081014215f42bf80fd06d2160c04380170382120c0a58ffd0c2219cc29c90408aff16142c1861500d203ec1b48289010e005c5b380d88afb028479a836b01ae03142c18d4d0c2907160e28d8c850b19bc307425b80d2056412d809704cd096e01880d9088e073c244420f812a499a0e2cda9032e063c6ce40a19d6a0282051d3ad1ada28ba050c231230e02042c1806901420b0c10780f902be0734043801701b20f341f283f11daa3a8c6e18def1da238840518ed304f2022c08481c508e20502107c22f010215fc2c2825b19e6083a12dc0a105860706040816a8147028c6de80ef1b69028e07080e31d3d028612d836b018a021c025803307e20f3479a80a3230e07042c180810afa34fc75f8ed51d46) (q (ReplayFast.packedGroup 6 0x31b2712c1f509b606c405490cf23d64e9a711c637183d14ae21e94e70a55385e6088aa89c270cb436b490385c2240a48dd31f123523be16f88ee94bf151c52f4e11826604ac44242a784720a9a707c2df24ad22a62e2916f24ea4e6c45486029c0b29f41d28a909c0710246214acf89b6194a287d153159d1436287850c93af4a2c4eb4e0193a2366e17189168f8f03743e34ccf804a366a5a8c547199d2c4632b8b508ca7194c5884197a386065a10dc49f043531463218c50851f0dd41474b0da3562c32496c553125937e626b91129bef13f4ab64c558ca631526f8d05b10dd21ce0628872914700b44514581811a160201fc275007d37b60308f9e8df709e437d48df8126237a3e3c0410f8d1b5607586d4984706ec61148b1a74a22c26f4c5b91fe9379e24d9548900304044004819a74a206245dd3a5117521ce0658872927324e424f8499126937968f3861b26a1378661d8ab49bbf3efc6eec0590695376e0f781aa9baf399c17f8edc86b30d645474a2394460b7c5524dd1a5d6284a6e4d3470b392af655e82df1479371e2e28afa91bb238c86288dc842b092c10a4dc5888613cc98e4dc192be127c4ac4dbda7b222b414b8d9e9b73127c24a8a209b6b4b144114da989c218bc3c84da7a0ea43347ad4da39b462aaa6d2ca43093e28625fac5c517e92c0696882e32625247658093231239368e16f8a289b3f0fa42fc4c3786764f4a5d4c2fd1b7d0a9e13a82a688cb1d9c2328c3713dd2e7e5cf8ba897032e0424f9452830f061c5e44d9d9052095c9804d9b85aa0b5c124818501b1365e48f84cc9b1f0e946ef4c579b1e367c6d18e3893374c544cd4bab98ae13945d54d95a60e3d1c1cd4d919722127c5f24d8da6522852163c4e1058d22b632b88ac877b134c1de4cf199e209a21dec62d07793626079826a969313845a44d85874a27a2166c261059936064f790fa977b3f6c51b49858cba52fa27bc2f70caa136417c8984877b18c427b8bbd077935d6602912a9a6326746984c85990a486a029c05300ae06c22eac5d509fe1e42186c54724360c349c44d05806222149c94ceb8a9a33aa2f1c4471a090bde17b85e3240d0b9e31b91ed0a9a0b9a60fc5bf290d225e8489307112d25f69e58edf183d259e4be8966938f16fc4e34d319a6208ca4cbc0c301ae10a2058c0b1132d30362a38341181935b611885f89acf1d9c4f78e7e9abf044416b4d5198d6185259ec49f092a2cf26a6c33b2729350e4ba82df12bd34ee11994cb24dd34c61448268924f18f431f892705be296260cc12729a92e065c0849916e52a4e60c8aa3092a2a4a68ad4af02d924e69818938924f249c17189e09a0b196c8cb4d01a7ba247a678c67d04d50b364f88614838318b40e042cb82da33b40b541c1859a07041654cd58a9a27ba667c54b19ad3326144907283830704a764709818a03540fd42f98caa0be43844c9f89b218e492c4c85801a0e6a641c5c1240d32067b78ede961b4484586913698b30cd44244bc984e613425d4cba91791050e2218142899318c426445178182031428b4c4f8182500a624c055036130a631c843d0c65309e0b482b902e1303631c876722b1301620b841f01b1300e26486710c651b1642580d910521b125bdd0110591266ea2c8b7a932f265c24c899a97a30bdc06c4bc585da2f125e7c2ef05ad2f1617780d8978319bc30b4bb38ce614bc3074b8584d2241c1354b518c6211fc2c34a05940a2d425b3d1ad08c92d461a38cb896930e8451a4b4587ca320a592c1db01b12c862f78cfb0ba92c5e5d28bc483c7139c0f148f983f223e258ac14f0a592c4627d8790912f13cc99345d58baa1ec444b42d985b20b3a586c33513dd2c2e67d8b0884b7136c12d85390a021ec2584c4db04b617543d84b07845e2dd2582c2e51b7d2c0617082e313ad2bf61b292ae931311144c44af785ca322a577c11d223d2bb62e0950695d316e48414ae58242537a570c4f31a3d244641984e509da2bf22f4c5c128f9179e2f385e901b11d062de87b905aa0b5c697899d03a20b3a376cb070e8117562808db88243048437682e1024110b62ea860e8243244409087b908592446341891094e7379c3444a718ee21deca134897912e0362482c67304dd1e464828686885b10b43c8842d0d0529ae0618f448f3f064c3cf47cf8caa1f3a286c50d01b11c26280868a885b48dc216445fa10e03640f7900504b510b62d3812114e23df4097842d14de1e6c53c8a6b14ce117c9f58f6b14d910b60908a7109ba04bc8438f7d0c72117c21690cf274e18bc220843f064240f41a3869b00aa31843848ae916222c245808c0316411c2616f8708885b53d40908a710cca1eb434e842c88bf13740c191a708be43d484e442d85be27ac9da842d0c0d29c609784dd0c7207d433a85390a7a0e4c27f8c4e8e134ecc4f546f184d209b436cc0f505590ede0e993a884b7136c1db41218db248dc12d81210e1229c212dd237024252f43784015802a096a3fcc0150ff1083e00a820e8a5b00542964357802a0d5a0d9c015036509ce00a8272920b005448243ef802a0fba1ddc01507750c2e00a830a94bb005467849f5802a34524f7c015161527b600a8cd4938f005466749bf802a2c1223dc01508f5269600a8c84931b005462c4989802a51524c2c0151891176600a85d8928f) (ReplayFast.packedGroup 6 0x49e74f812682a3196c0a784472811049e0a88127042a08b2287cad50a1e2b72116c56f0c62544c1168f8d110908560a89513024e29dc10a817f0f6618c49e74a7782a2049ca81863120c610267c689ec824f1024093815104fe0bc497d930b28c6481c65787f997be1fe2204c151003e049c4c285bf0ae63b2c75a84088e3f02a4a8844098cba049c33287ad0d3a1e9c3a3815100ba09fc2df863706424204054826f05361c7c5d886051d820b7c5c68b190812541238fcbbd05be29da093c151024e04bc2df8b7e824f05448c98c490e3e049a116c0a9025a4a8a0d5c22d1a61049e26d81f5024e08542b78885025a06aa10ac5bf067e211c442822d0429049e0bf8127028a3ca408d444d81c61132624c5bf0ae6054426d81f50b7e395c3a0c12d189106ae0d581b102fe02a4442471fa9460542296c5c12a55084e1788655042505462968ecb02a2357a109c2d91d12084a0a8c1510a5a195417887408b1f3f4c3d387a512424fbc580452da5321c7c29643bb88760eea0a8c1510e3e163c6afc65518ab0bc497d8647849229ca2c7c63702a2163c17b82330caa0bc49b8930b24b212ec16c415182a2191c38f8ee282a3054462a87a109be22e262acedb02a23b2c72941519b4e3b2c62a81508a5b3b647e94151829a16fc0a885711bfe32bc2708ee882a3544c772814d0b7e18dc19f8e5f0492092c42383ef0a5a111c6ff8361071e054427080d903f205a46af8ee985ca498494c4ee58b7e3ae42b64da79b4e3b949c287a109bd3b966d38ecb1db6394e7298ee39db219826d3d1fb0b7e3b2c76d814d1b4e492c25087a29db71c7c76d8ee185e232ba76dc6651db31e9c3d28785175a248494c91531601369ea81841b13b248a41f98fec98ab369c27d8c5525d13b5e11782ce9c2318c4708911e9763011403793f514b12c0e5d8849909462c0a5d8cbb1162507060e0856c9d7305345a84bb189362ec275bcf7d1d1d3ad631693ce9d5b092c7564eaf8486168a756c33f066e2152752c9b3080626425decbbd14313a861f490128de31eb434e87a70e6e1bc26e4c3a502e6372274fc5bf24a53a5620093b513d53a464fb840114153a3e74784a3276501566f4805518c13a3e510849b13d53a2e0ea80d88de31dfc62f83a11d1508b64ce822d0de13a2e2e090f085cf18dc8f6854b05cd3a264ce93e49d0b12847ed4e798422221406482329cef22141ab4cb5812e024c05e80c9196939d601380290ab12f7e06093a2970f44cc90885ae965b2df40e8848894e339c4596464d94e246c20f5c24f0c9a07aa596c72f0b5d11e616b84790d1517b67a8908a8bd717b42f580d892ef16f459649758b860e9443f496f92ee25bc4ba821b12e124de2da918c926b16f406182a9052233c2218c431126a10d449b4acb8f6214f24a4c949169924fe92d8b86886310cc218893e929b2f7c4a681e1159502c605889b5135612444d0494989222d0a49ec949127a12444a14b7fa38239fa5a9cb7f065a2d322e7cb530b9d39ce19691be8c9b18b43264e6b864244f2734c5ad0b5e15541d94e659b0e02cc6e940519bd201446304e638a7e435a6fac5d90b59269601883b1134935ae5578495153d35968d585851851300619692d5115d2e6e1fa851a8b43155c2c285a1012e3592265d1c304e6132a279c4f309092e3e5ca8b8f0b962e725c6cb9b171a4a7218fc62f0c5a0c7a2d2c0c3018a17ea2d0c5f30b0a16942d080c91be92bce57995392a752e6e5cd927d172d2eae5d58c0097c72f8c5f4437f9ad63b6c1bf8ed69cc32e642e28b9c9cbf3d741344b539cbe2e1c193832b16a5397e194832b166d39767ee8bd68b670fac2d94c73886631ca6fac5551aca3d4c2fd4c6587da16ba5fac5c317e92f661d7909897572eac5ec84e3177d30065d58be492db25b46328c0109c62f1a696c317091511868078460940b32e47df8a04838b07146964d739cc60dfc72f4d5788c240fc1c44b1b9aae4af24c4c54f0139017e02f8dea813b4a444c480308093012404e8df487132c6c1c483870706360a1c4cd7307123baa62bc1cf1f8d2c6e7778f0b070a361a0e2c1c5046e315a58ccb1b163139667668ebf0786370a610cc210b5938ee6b28f41184215547a94d658b5a16bc04c85849223160c8bc4833922220cc6b28b129b3f47548d84b1b9c762c6a6abcd5724a92c9e4c983a513612c6e58d8b269a2f294c6cf853a8bef0a342fb4b1996322c8a570c65b029a2b823b2c7650cc115e62a285cb268611bc2bc4c778306136c9228d1704e607bc63b4d0785e2341a712c12f1c4914ae21e852b061e133a729c63f0c7a3642728c6410c7a5202724c641265d391609089f69c3f13cc84884431c8932b68c3826e900b187c22d46ff89ae060c6a546078dfe201213cc40318be22843fb86071c3e09e40dd8fb08de712543794ab7812e024c136491993a60b8c48c4a77953629dc5448cad156d391698392d89c8317143d6926b0d3a138495b4e3d825227b2362cc050d8938e62df8d2e9b731354aac4b2da0c620a4a2580d884ff16fca454245a18a51d485c827f0489279e4f384a1093628324f3c9e7092a2792595cb2d09322caa508cdb9141a12645084e35825e544c714ce2913dd38ce2df84d922290d66a3883589c5b150c2af91610c49245617189149c53092c713c2db2602)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10dc28e8261051a0dd401a839d02ca057c6fa403586ea17fc1f9838f041e03640128e9d006a36646e68dcf1ba634dc1e78de6806b00d401e8e091c961e7c6c1403d889a3c147838d7d1bd23eea01ac035007a35126facecd22ee3b242268dc29aa737ac73e853704c20a34269853b072a0e7c1f9848d02ca057c1078def1da6391c7668ec91b86354c75f4deb8a6e19cc8034de987a60f647804de7806e3eea592c3e71649376e318811a939310d44e449838fe6024c4c14db18322370a6d3c3bf1b852d665ac8b6125562d926acc65d1ab135ce1d085c121e201126acceb7242d341631b8d048bef21a42fb41d38b96074a67dd3650b45303632c8637181a420266fc62f1dad25262f782f919f6036245dc21f117524f610f821d006124e66b98d5891e324e449e48ef92922cda28bc8ef11e1017e907805f1bd636c401e9051214d08d613a823519bd00fe0ff803f046a089a245c48b090e110c28b4bbb85be08644bd4b9f85be3c6a5a2cbad19f114b65a28b9f1775105e20b852c9ac7484483f860e96572cac95549258a863cac492875a9a930cb464e432f8f4e1e943ac8bad065d11de366872108ee0f74ab78d48968b2e7c72e40d381a603041564ad187122d1458d486981ae3fda305c60b10d129e690183b288cf1d9c233406780c2019c6b145fb87d217ea4ddc0971d0e23924d8c9bb138215144d8449d94f22a745618ad1155a127456f4d898ae2350489e47f584961fd22b8c5bf0a9a08742b84d418c6244c43b34d0b9b1233c2677d2af06ba27ba66bc65b21d92726271941488c713646b387670672118a284c50918da39fa4d8c9ab1392264c4d88a0513812b2e26c8aca99ab16eca8e8c3f1d7a3352667c549184132ce2b5856d00b60fba571c4e515c52fe62e38bf894bb0a1c71d452d8b6a14b21b4c4d703060b6c1b4902a8b6710ec9b38a5c8b23153c2f380d90b66164264bc5cb03a6454432647998f32460a62cd203077116762ce8c5582660cf488f432b865627e2607cc9724752f4621e8bde967b246c62a449d893a190c1a884e71ee52cae7e0923a961b155466b4ac5a67a291252bcad105be295a34fc69f153929ee56d82df14c129ce522923f1435275e5b2832d1739246e178886a92332f1466748fb967a2caa430c63d24e120462da8df48efb098c0284579849a15e23bac4d908c91d2e9ca9517219e0cd43188bbc8e3b3bb474e4683812a025c04991a504d9197e410849f102117363be87bd1a15167662c88608b1f2a4c16f8a108af3135c0c085cc8a5b176430744b9805e4a1a23ec43508f911e63d7876d0f5a1a743d38737218e09e21decc0f16010da61d09334865f48bc29691d6831f33bc8cc818f2245085656282e11295084e1958e8483a7452c6598770832b17040ba405180a2049c707812713ae0146489805105be0b8425c8921032a23fc32082150de61a0c0e9890309324dcc32f8321065e1e9c2bc875925324dc40b98fdf11f5074e379924b0c7212e426c925903a6195417c83bd05e24dc47d4920705b229cc284896083a71bcc925863909b2496449184b91242150c94c85c5140a24041d7858e832b014416f82e10972049c0ca81d312061dd421d91ef04264dc497d84790e9607441258335202a1562109d29905be0b8425c8afd0b1d065602882df05c212e449087a3042651ec481877709463502028c1951c02190410a87a30de6492c02889210a860da448d849926e6197c19787a70f5e1d643c2876d0af24a649b892fb02e6090c7ef859d12320e8438e93db146915e63d28bad0f4e1e1424c84e718763f2c7b4871d05ca453c85c43698de6492c31c951309b249641b492990caa0ef417893710f223ea416c920714e6130c4b043698de6492c31c84d924b2248c49085430c8217141b48a05123244dc19083af23ca4dcc5808771175a15e2502c4ed016d1bce32086f2842b0ca46f38215124201449254213a3f64a6432d81270f4611749258639140906560e9891b0436492c21d8051124229ec94c82f126e24bec12181950f461d2c10981d1202929ee490891b0436492c21d86392a2618f42c79173287e4d9c19083ba832b0ca40ca943b25e5074e0e991fb12424a6431e917306420cb465c924a91bf048453d44f585f219542f58687240e13fc5e844c99972398c8f7445b865a116a1d7c639087a4d9c58641d398c237a487a886b1a6a237c00c81d3031648646c584f5075e1322050c655014111e6178865520fa11e488443bd8c7210f41de863291fb0b9443548fb920244dc47e40d189c203423cbd137145d1dd647e821b11f50da62a1877d0eea1dcc3c2879706d2479269fca47143a086c5054d0ba55611bc3ee4c4989b214e2265c4d7099514ae26a852a8bc700b42f147f58aa61fd261ecc3d0ccd117e26d845e836702540d947b389b6376a0c3c0c7030d17363d985cc9863138469f4bdf8e4630ba46fc0f511bd01568f2923b17fd01461278de900aa014400c806925fe43d25decc2d1b160eca5d8c24f1861181e3b9860696ff0864a6243ff8c720ffa56ac5c506d10ffe2dc913e878b342c1ad438b8b8e47121adc4a326fa0ffc194947b09ca139c1e2835b0715181e196860694ef0cb42b2441d89464df211bccbd19a208dc6124105883a021408247b3812a0264266422da73e4f0a10ac4a1248d) (ReplayFast.packedGroup 6 0x134ca7d8c2c80db15242dd86370ad216cc4ec923d00da31a22d9c5690a9216ec2b590432aad15a676585bb0a92095c2d8425184a24da21a8ca5713560d444c345238c6e3262279c183268e129220ec50321b50d6e2f3817481bf037c0708e54802b10741ad80152582011200ac01509e6369433287a70eb2290c20e8a37143254245318a0727e24dc2279c9dd06b616fc1ad8637290e148a264c4d3117110761ad86370b7e489449143b18a9230b410e821f24da0ec4018435b802a2864526835b1452125469e87a70e8e43fc503435b949a10742d3835b14aa4c5c526841d0b4e0d6c52a8541002a28643d38773115e281a20ec0151432128433287a7267e281a1adc3650cae0d6c521841d146e110c279441d86b6290c1b2801514324ba427084fb14c651347e9435b802a2864526821b140d0cbe219832e81a3170468640159246005400f8a4c802b00547be8a28802b511c00a8a43093234f43d7876d0f5a1cb43d387370ee619045038899067229543a589f306b610740688a62802b13642648015149a15a458b948312464b24190874b067115a62b484d90c7220e42d94339a2e6011200ac5691072049c2a386a7197246cc32b8339002915a626c88390ad2049c3538cb9067208746c046a7899220e4a41833b1b1115a652a84d9149a226419092c91245148e170890a8993132451b8523024e136431c86750ad244da291ca4d099228dc2918d0714c5148e2648a37087a148c29f854114aa198e32c8c288a4739ac98844c98a46298c7198a4d1f121e9c3b984c9187628a22bdc21d08c5148e5d284d90cc61e9c29188b91499148e3c2863921d60114247c5430f9d12064a18351125d11a6318856708d111de31f87650af50f6e073915700723f121e5c98913710b0e054826a8467087c682422d980a06fe414912a827b136c0284067829a019c09e8cd729c6271a09ec0671d020f7c2368095012e022404980991b8635a47498ec91c8e037413d814d027a388476a81bd021a0f6a09ed2630196032403388ad05ba17f2033c3df08da0dd409e857506ca019c1168095012e024c04c8dc31ad23a4c7648ec51c8e037480583d70e4e1c947aa92051c420b0c75d81bf0d4d08b631b813d0a8e070410483df1dbe0d944238a2726de0e64119822d1b7904f609e81c08467196c3198481073507061ef83cb27a6540c9ea85bb067e27041198af50382053c73c423393820f2ca81854d27aa4f4c1ef82331ab6532c15e8d50846708cc4e289c11eee049c1e593d514ae540c3188ecb07be18dc66484770192032c47285fd0b96317223bc3cb27aa540c318863719923ddc0938a5704660f7c76593d30b760cfc4e28477138218b4442814f18d60b3c24794eb106231742e58be71052076c291448f8796540c318862d029e476a119c3cb27a60cfca8181271eee2714476888516ca3b2c60393d514ae15343168631029e1b2c06b83610466123c9db83f50a062292365c3cb27a64f54a81833f024e3ddc4e288ed110a053c6358ecb0d9527164e083cb2a061534316863127a60cfc2dd93d51d960f7c50b8d3b15ea356c4e28fe90c1e052c16e888501b2053c167920d21cd2716635909b0572425a4e0c1271eee52a223bc41b13b254b47f643cb9eee049c76583df167648849e785bf0642151c52b8d3108ee0f2c13480f5055a0a2c9e543cb8136090c12c8d5b138227144c993af0f161cec1e483cb07422c9c2019091136911de2df8b3b279e151c69881270c5a14fc76593f704da0a6c1218477138a270452b85c31e6e166223bc4770b822a8403b43df87be2bfc04b80930b7e09b257fc3df010616fc2b9856d071e3294442414787be4f4ca81838f067e48a457f814711092bfe1ef85bb156d11ae618846b27790f7ea8983de94e70fcc1f4839487bf0f7c0268885138d276e5e293ca87bf18dc1ef804d071e26de012802b16292696223924c9313171c2e289b6914b363c5ee43df804a00341ef83610cb6053c167808517891b2e2dd8fec87bf00ac0a383de89df030c1468afe862b0fd434294ea81c70c541f58f4f1eb2038c3e48d1f0315038e18a83eb1eb244cc7a780990056006408c8489131213ba04fc7fd1eae1f92007d0490d661b2c0718455204a003c04f480589063d3a3f1c0eb2011049601d81248f972844539429d8dbe0a740f443538e421b341a9800f0275027e1e1809e8ea33f8c846473d98ce19d22fbc4e124c115f60c190f48af3087410f8e768adf15f42b745378b1216341f99240894f16e41378ff3015215e223bcc5d0bee356a230c28719e1113675389db0b5d0986124826a82bf06244d241398ac61d3440240498c8a17149bf4035827214ec29b803509b601240288ced086e057c02d8d5682bf14ec29b84db009200d40288ced071104e629b8035026b136c3d140b988c20e22024c53709b6519c97b4035809200d429d8139069e0e740b28ed2809314ec09c834f01720e7201ac53709a60124634853b09b600d40288135027314ec29b84db00921cf4ab680350ce62adc137882907e604e41ce413586ea14741a7846f094e1d4439084770f960e740b28e1c809314ecab6853709b600d4339839503f20fcc55b882901b20a4c685403d802e00943f188931082229409a811f009100d629b84d31aa631a4ab6853b1aa637ac73e853709b6)) (q (ReplayFast.packedGroup 6 0xb5497d82e5277e4a623f1c12f2a2604c431c82430496168c4f7876722b62c023c6d5131c791d963cb87650dfa049c2df833b187e087410f878c8f2f2e7c747478daaba119a3b2c7652a86128c604878d102e274417088ff274e433c190833d0ece0ce412592fb1ca11e3617182df1552245c42c93a7219e0c8419e876722e6092c97d88608ecb1264320803d05be49945609357274d1bf655e849914451b6e32a937105e24bec98581d50ff21a222d2ce411fa511864bd88f503c226ca1d1c2df007902fe2a480bf199e16942304247aa9e247c26b93f8837b19cc9a74141a3620112086d2ed149d03866db80ef01c234ca06ec46d01ba053471840dd8126374c04a8e4f1da2481408686cf0db61d9470680dd056e3b74832819102c2399a06ec0951c9e481436786b10dfa06f408680991e0a024c6e980971d320224746827b02c6361c12380dd0f1a0e8c0a04765812a393c0498dd303261b72379ca1702960bdc06c46cb854633d2353c2a327e9195e27384912859192e17189528c9310f48d390dd03060c3c87a93dc8a03498c28043db84760f6a306c1b90fc517f600c89b68bf3153c58645b5aab62042092c3870249154e2a98b06885b16d421645eb802a29822f3c4451a59173614c8d168b43153c2d045b3990a4f5a2cec5470c6e16fc59d8345013915ae1d892c0804300e401082348a5f095c3088ea10c2d03462a291ae807b034451e856b008a12f4521803d13a903464ea852f0ad612f45218045148e240c0688a3f1042151c4af82a327ea29142d98f77138e228c2ce45b381a228fc25e8a430ad601144ea895f054614bc52393f5148a192c2a385c513fe208474a84231d663c3c069886909de17e22cec56b008a27fc51783a50a5e291c25e8a431442028c8a6916c8a5f14bc0688a3f0b2f1944333452f81a228fc328856b008a12f452189d5148a00f451e8547024e14bc4af82170f5a0a8c37b869d047a3f3c302456b93aa240c4ff8ae91872523451e832d01a228fc2a784bd148627548658c2d0b820e844af82a30c0a381c3ca82170e6e510c6304569978a21aa25ec0d1147e174c0688a3f13aa2084022856b13d6165c52285691872485c6f28903097a28f22cbc0d1206a28fa2b5c0d1147e40d441080d1147e19e452380450ad628f42a18a451fa649743d382170ee627fc45780510f7230e22b5c0d1147e20844f6856b1442053c22390148ad7034451f85bd29ae30e49b78321104219e45238823206a2912068c56b148616f42ba946701a229149dd87a70f0a291c4ea8597008a23f479285c11042093c68690cb21ea28f431886290c5a4cb410b826d120605fc05485a88b2f15142e5859922a23c922b5c57528ce034452293bb0f4a2eb43d38785148e49a447e91530089034691b80d114862754522863f0ad630e433087a70ee627fc6478a3d12064e1426b8597086628ba2cbc8b909ae28bc4ff8597291a01122cbc75926ee3caa2b5c0d1148615a64ea87b91205034691b8a450ad228f431f89d512be0a8c03794e501a201122b4d237148a226498b932d06421e9c10b877313fe01446479395187114d63248b3c8a5f20842a385bf0c6e197433086650c82288476f8127127a12dc1b392af242d12de19b91dc807b27fc25b803d120512de2e085c5148e12dc1788f74896f164c4ff8a45120612dc51086410de60ce4a238c38896f171452385c3147e17042a188210a6a0d942978c390f424ba425b8a2e8a5f0d9431c892b0a5d14d64f58d59286e3e2a297c43b0b3900f601e854312be0a8c30287950ee61e142af859706420e943cb403d98721f6419687710dae1dec517803d09e6291a130c2a904c114061d88eca897b21bc02e43518b8e4e32160d2950c09074606e91631aed00d651c8035145507162f586f8806b00d4504417199163cba036c32d0a8248ec65087730b99013e14386d8807b246c97d9469008900d68b68044805318dc2dd92830b760b041a2862d0cce16ec1608345005200f400e85471ac64b2c01a853909b2136c29d83f9009e01b41a8812727a60c844f8949b02d205c40e882bd0572071493f85350ad10d4610f82c0868b53fc2b642c1807a16ec01480350a72136426d804f0c6e0d442b58345097a05a40b882c11f7d0d4601a803d009e00a429c84db09b216ec72b854b0a8e358c2b38b1b0f45013e01e8029006a16ec31b83510ada4f4c316804f189242021a8c03d0b7640cc02686170842021a0fbce471b62396a01ec029006a4cca014c03d005216ec280835109fe20a43088617084207da280c06d0b7603540ea81db0a0214bc2fe8fed26da4f52297c6370b763cf430b451b97363fe43094351a8ca3fe43e8403d805213e427e85bb105200f42108616807b13e427e8829294616ec31b80d919e219d4149852f0c2500a62f3806d27f213842dd8637004e005c0128029012602f428d8f7709f60d44043805d20863cf41a2936f007a484c9358201110d0d4603685bb13b2106c1ef869306a1146e2d980cb018e554428d45b38b7616ca2fec52f0c19179e31b85bb1e7a17049ad45b38c6e2ecc33a45699262253c4a18c4b128914c628082f7103900d62dd8637006a14cc29886170c12183a01ac5bb006a16ec31b8f3e806b00d430743518192032c2fe41c5838a0d446c9406d80da16ec2a4856b270a) (ReplayFast.packedGroup 6 0x198443e864110ae2b3c0128863093e2142173c2e706361f4c26d8089077243ac3148001116a1d8c43580a717890ee6173802910ce147418d87d3034a0234048886d218a1e1c3c587b90f521d7c4288fd3216e178a173c2e7078e219c1dc8802878f085c09381a485cf218c18d87d3078e21b41e48867097e1e9c3ac81a506361f4c044808d01224e1c4288127216e087410f885f05ce09cc5ef44bf834a199424f81311efa21421e4d1b1225a43121e3c86306361f4c0d280a10afa21ac43e885f05ca4a221dcc2190fd90eb69b884bb26150b4612785b921ea21ac25f82e5237616ba0d2c1a505a20c763e9831b85c6200a168c1a505be0322123c195105506960d2883f034a0b7c43a41a5878e0694048808b048e0b446dd4247848e0eb4127831d07720c6c9ac43ad834a022c04782d11b65091e0d28089011a022c04784d7030637e42be8581035a368412582491146212c09683ad1ea5069691b81a5011a024426085bd0f7223ac347824707922234445888921c61d743c190c521ea223a1e4c3c90d25091e2de808d0122023ca4682471c7e097489343c9811a024404583c9117e30e485b832d22490f261e4885f05be206a1e4c08d0122022c871875d0e721e0c1e490c5065a43d444f469390ce17b616f882489830694260870f0bda023404888d91196225434990c71efa1cd494288aa8bdb0694260870f0bda0e8c43145eda1ea02442f6888923c6223a387c08d0122234c47488c521c61d743af87830f860b5c16d90f505ca097446e8cf91d3e20aa386c1db10f5130626b81a501521c342be81971a9613049ac470d8112133c2258449037d17b60468091011643042f687352a02230a2d0c5a118591bce43882df106d1a4e0468091011623a446588bd218243247ef468f90fa192616f88448bf3029c054857d02f605fc1278d3506b600bc2d08a5c834b06942fc43c7878e52c22fcc3c7207517b6048808b011e443486045e390be21f468388628b9b18c421e843f177916ce2d290be8b530b7c4fd45a582e643d22aac21b007915362be9509150114c64348e688a47204c0f54509887a30ba034c64900d113fe301868f0a4d032617087cc8133025c04c80c9019636aa0f0c931151607845a64367805e088219ecfeb04dd09367828dd3077e3c2a017c02f0b72155c126802a837f504401840e581ca1d82012c33d037e009427f92af06ce196c21d86391ea24674776869b077513fe8fe92af07e218e4904836c804b4abc0a6833d037e009432d843b0c7240541ae85ec867b3ddc7be805125ed06fe8f78eb9037e47bc2a6843b0cb6442c19d913d08ca36e40ab9409018e33ba0dfd1ef0a9a10ec0df402b8b5a339c2d84025805647bc2a485570b72196c21d8639029a44242fc8025067a088455b85a8805747bc2aa85572a2627ba012c02b2a96053c223901500560094763865b0912075464084ff2366448448d815089ff408c015c523038100960168025005627bc7b084ff0a12148e31b85671dbd14260158019044213fe012802b005a27bc0e09022837f148ca77414b85ba13fc2dd86f30296040c07b863727ee08742b38cb282970b740a58a17037d13fe16e814b142e20a4895846505ba1bcc07b810310de4fdc2b8821f0bc63412232c2dd08ca13fc9eb8ee089ff0bc427f854719d513fe27f814d017a1954167801b29961a2227fc4ff06ba111492644ff8c6e3b7c01882092795119632a863705e211942b3897c88cb48dc178812725ee3ab416a445f867e18dc1b285470aa6027205ec65b0c6e0d942d988ad0a8e4f642fe8337067e154c1ef80671ea6211c34982b7057a02f406391ed090e10a47cc8fc6856b0824483413984320cb415a870d0e1e1ddc09c43bd94e6326a1a3c26f009a1daa128c83113e904c6298813104a2341c32a82f926164dc47d484ff0a1204bc22f42518a6204c426c863908ca190433087a70ee61d642d2929903ea464c8678c9f2a2e4e5438a817b085e10fc1de83210e820d1c0b98d670496094416a87b10b9a4d542708e0b096224ac02a8bd68b4b14c409885a50052049c10e821f0b7e557423145a58a6204c43b28c9f2a2e4e5419086410cc2169402282df1bc11696320866122e6169461d8bd48ecb190433087a70ee624742fbc9212362085c02844658a6204c426c858f0c7a3f4c3d387a50ee6385c2328a2322e638b48d88321055e44dc89e93950826205c21f8e2888cb14c470b8fd30f5a1a7409884d90052049c6d185a50b8a244c8e2821d043e544c2328c088b1f533455745318a62125495981310a62125424d85f7249607d42c787650b4a03b4aaf8a6905be279a3b2d46b1ad5163ea8981210caa3ea412d45319c2e04c43b281f509b614e427085310f1a0b7ca3f858f1ad51e364f38a2d0b1f557c40f8da28a6304c43b284db03ea14e4270853d1c2e17dc51191931a0e14c42c78a0d143e3fbc4fd458f82620b7c2c7947e8ecb17dc09889211446150c02882171dda497494c8d0705f2062c9b845f78bee1d943c682e305be245a3c6c5f7176e1d962fb86fd892a492a2fbce230261163e5908d5e826304c42c7444185be2a4a1dec441087e24f409341318c721e5c3b2812f02622484a89878d0dfa1f8c49185f7049627bc3b3805122b60ef22fbc2d525f6389c17292990bee35823f1c12f0fc6))) (q (q (ReplayFast.packedGroup 6 0x12645078025143d001e17089008007461c00780c1018a036c07e80fb01f23b347518009002e05540448e5b1c4206dc0318ed10a4a370c6798003031a07dc63680e309563b241e783bf000e1b8439f86bd249e0a847a540078e621ac41d38007196d000e0db9095190e000c02086e31d7e1b4460a846d0275005e007800901f2396c07e91871bde08fc0b58dc31bde429c35a86e51d9a3b442928ec303763b4c84788051d7e0e0c6fa40099d8a003c07e8ecd07a203e472d80fb1d46036c8c38ed10a4a0df44aa801702aa38842398009036e0d4c14e40179cb614947518dc31bde08fc85386b50d721b943a180af0546043a007c0872ac6012c75f8def001e3b4c00b8ec51da20c1c22a8379013e048c71081591cb5005e0078ed3010e012c01980192ac6461c00d818d002d006e75f8def1da211546e18cf30036056471087fd0d9e1cc47d38d551c8e07240c580e309563b241e0830907b20e9a00dcdef1da2370c72d823f0215005e00780870d8200cc00e8017230e02941b6836b00163b447378dc30aea3a0401f8ea31da6006c72d810b8376148484a401b909605641468d70801f021c0258def2ac63afc3608e6f003a006400b801b230e064c007810b034a3b148268483297219a41dd8e2102d63b442ba93d70016042442581f51d024094138921715e607fc363821924a1069636091872ac6021c00c801d0096064c0858def1d7e39bc768845506f24e9c4aa89e504324884a0741939bde3afc6e1818d047e064c0ac81cf1c8e3b44710818b0f9212ac25d8ec907820694762837908e634420d2d04d2122141a085c089010e012c6f795631d7e1b047378033003a005c00d800f02163b141b5848329720eec7108ed127ae002c031810908aa409449d8e8112521b1c0ff83230d21042eab18ebf0d823b441bc866d00a224ba007c3f107ce3b140078ecc814b021c0258def2ac63afc8c3818d014a391c0d4810b02b207d476893a71c42409436386cd240a11b43368492814b063406b80872ac63afc0198017230e370c0d28ec5001e3b3406f83e31da63b241e082470d660292123c7250fca3b42007d5631d7e021c0258def230e370c1bb800f1da106961e68ebf1b860fac1f983f107ca3b2476a8ed31d9a396418490490d5e1c4438c83a91d0e0b4c1758eba82bf0b8c47840e5952a2a7c6288a9681bf0f9c74540c9849e057c87a40b5a8ea2d2433d40ada3f246a2047c0e501be36ba045d49f13ed0226045891b034a02243d3808f048d024675e8bbc811f3f4c3244089816a02240458247034a023c01e80c91efa15f440a85b31035023e1ff808a811b14049604089811e0224048808d0eb242dc045888910160b8c2be87d4811302b4048808d0eb2023c85b80890116069409380510afa2302044c24705be1d640458089104a0ec418d40ad8e6e0f1c3ac868f0116091c170857d0fad023e12382df101d022e04782e7111e02b43d3873701160f1c44f40ad85920b9c05681a481170b9c447809101161cdc89c8759063a44f4164431d85ce0234048842f087a12d446142c9811e0b9c44781a5048e234410d82c9113e199401287a70eb20b843f88bd10fbd0b9e04781a5218a0f243c382170f521dbc028866523ca04c4190831d28560b9a18ec1a5011e43143c3876f23ca0c843d4866502623f4c3c5875f011a02442608cb9112e12fa173c1a5048e0b7c407849f00790b260d28131093e009444f40ad9fa61304473408f811e3044123408f815a0694046809101160b243c3878b0f521cec3af8fd30cc21994470861b0c7e04c44158895011e3cac47488cb2182387c46c42c9815a091c16482e70c910b2612382c910561bcc2f6808f8cb20244045808f0c6e4f5418e8c591d2e09746e6431d8b76151c1a2936f27aa18dc32c80890122023c7df83571a02082c74b42c98122023c81440ad85e20b24056882b0b021e9c3c281a5011e0d3c2d1831c869f0d3c048808f2052238a1a7c02924fe481c0a58d5d0b820dc44908091011e0ee2164c0ad105616043d387850122023c46d854505e2320c2cf413784963502056c2f1015a16043d382470bda091c16f8785008a43442e08e2a816b0b7c12340ad8bc606941a78505026216043d2874f026e02b47af92fb016a2304459864108f902d60d280910116049c12e8dca815b023404880ad057a33cc7238ec9098e302a056c65505922dec0ad8247015a02d4045808f1d32374c7468d871bae097412c8faf1cd9178e7cc951f06aa481a282c5810f4e19540a682f127963e642f186930a0a53a41aa92d68d271d64347c24705be0c6a2f1c639255e10ec6054581834a091c32e86610cca18fc098882b098216042f18a5f2979178e12381a52b0a3c8c4674581834a119457e88cf093e226a260c1a50cca47ec09844bf919642dc45543c78122022c88d43b98a8a167a18dc08d01220c6a18ec7590e6e024404583b91186341c18e43b9811a024485b84b5086a227c01288b6863b2344860888e817f093c05f431b901e42dc40d4247848e0c72173c1a50122023c95d424785ce21c40d28091011e0c6c3d387a50f0a2eb41dc887d21e621b443582e51e4a49a412343b986361e9c3c2875905ce21c40d28089011a024448d92fb0e4621b467d824b10be431441590b710ce21446a093c28637069404486651fa6) (ReplayFast.packedGroup 6 0x1ebc3b687ad0d3a0bc427f41998c6e19640ee8e230bfe08fa050c0a1024e18dc32c85bf05ba4bec9b893c30416046434d91dc814316fc00780a1142200f43d3874704f2066400a936f0642151c1a286370cb21e945d681e31f964e0c17285c11c5624b42c4903f03660b5a0f1c637001e1e9c3a38a0d08ae10bc31941998f5e1db43d28bad0f5a1a743d38747033227ec14e93c7008906667e58b1f09ce1fdc17e89f903c606648a4429d93f64b1437840a18052028414e82a113ce0054172800f0f4e1d1c164804524ea28b450e8a0b1eca27da164c5470c6e19642db8a27068a4202150c02901420a7417285470cb2003c3d3874700220adc90d858906c617048448f250b6e09e214ec029002a028400787a5175a1e9c3ac87470b7e132413c82a113f60a744fe42a1801e1e9c3a380a10b7e132413c8029002a1e945d687590542283450f82c913ce1eec60442c9902e151c31b89c722b2046416b42a1853a36d4507429d89da4e3c0248d731e3909e65168d1b143a09969628f6284c7527413284ed04c6256a132c95d04c71a9c4358044848f0a8c4f040a18052028431b8e23047f341c00d40a18bde341c32c80a083bb17bc68380a18bca18dc53c90f0801f022c332800f123604c2045c6611fa619042c7800f804a0774332808b001e26141b292e9029a507411f803d0cbe127c050924a847f0d94974814d283a0b8c16f82dd19d202861788271298e1434425830b010a04b40b4400f83ba022c050907509f63d6c2f7814d25d2439c1b28447063219cc09e84db2aba43f474e894911f239f400741dd9dc2022a082c4a31871022e330863f1fa6022c56982df2775022e3328fd3020a022ca3684a129b9042e10f8126820b0774082810b027a0d9493b924c84631d0438f410b83ba0d9405085b9029a4ba491484f9021504160ee80a1048e544c11f85b904c609941b2814d25d248a408284f909fa0364118947d14a64f2a123c3650c56493211fc1dd1fa6521c94c41dd8cca3f4c32e81d90746127ca3540bd88be4772050c0bd0cc219047e980a1299a2182050c0a103ba0534aaf824715fa08fa123c1dd0142557c05e89270cc1077605e80a1048e0094138827908421064a8980d9178a4f2c27e81f1029a439c9748447088a07740288e9d001605a213cc0bd048e0284138814d005237dc14e952104f214ea14ec0bd0142091c0128df704e2053427c802904f214f4339813d09b6544c7768d9d1d3a003e007816884f307d40fc8051233a0362138c2ed04624f2a123c6610c7e19947e98b1d094200945c840bd814219948fd8246814302f41388665014204c2138c665017a04c4330863f0c8218ec7e98b0317022efc1d78bca817b09c401286650cc218fc31d8fd30cba2be46c8814d017a0d9480a855325d218ac2218b111f8e315c063830b010652ec6ef839a84e31e840254247826241b427a8421085908fe014901528820c443da8050811302244544205811209e20ffc0890da907de0448c22839f02246f641c9811213c20d2c0890df5064e04486be80cb0224032416b811246120acc0891f55055604489088177022405d413b81121aea091c0890d85019e04487028023151c9e780670a8e00445ba8ec502460dd42ba800d1ad205541f48205273a3b24805872b0d5a04ec0498a4b1b8504ee0088ec506ea15d4091815507d2019c102939d1d92402c3938f550a8e154c31b8847027645620aac54700222dd4006839c80cf00440338eca8023048c2a386370cb20d7c2c194db0022498c49e8eca8023004409193071d92055476686590a8e18dc2c194db0cd6271c0498da7112505562a38158824700442a386591c5624b40aa812302b30e3477341558a8e18dc2db926321e20d148ac82730919048e9838205071e151c31b866b073e26ec8ac8847022e3452008c12300223b4209dc107022e04647108fb71c8d019e2a38b75001a35a42a983750c6e19642db9263144e0d1425b9159108e0d5c08c94af0056391c6f7825d0f3e370a008c54716ea019c093800d1d8a154c1ba86370cb204c41cd839d24c60cdc19f9159108e0d5c0838117023231ec7108e4700223b22091c0670246151c31b86590b06536c768813124c6271a09ccf251701048e2a381270cb21624715892d001a048c768863702620e7c93190f1067e0d5c2464123871a3b445138130821f08644aa410b8cb22dd46b6858681f34ed4a4b40e3865a086409c86210c46158c969845a815f00a49c283ad0db50296a508a56813f110c1b085030909018e63f83290655010694d8900801f461c1a34009a5e228c2003d48f000e00240078041007e012e97d82dd05e219e41fe86da8083010432a82f112364bec16e91fb240e090c09885c10cca1e9c3c2804b0cf22674aaf82d880972f54a138bda808318dc2df891b008200a4a43801a807f4bbc51b400f8b4e0484014814b0db5001ea478007001e00fca4a804188ca1b6a01fc0070b7e18dca43929a8037195417c82f126e2481c16c8b7d12c2357a007d48f001e001c090801b14b64a6c33087ad0d3a464c6558b0907f2180c2e08c528037001c978800700360b7c540821b1522009436d401ba676001a00bc4790cc9003ea478009a46e4b92003d237147225744e982a313fa002401e87b720aa001c1fc8caa8013274c2019401093e)) (q (ReplayFast.packedGroup 6 0x27b4333805c819b523c5f48be501a22d3a05cc0af02360314a89854b0c62247c2df9467019a02e4268818905a624f413690b10ae50336a8986310812017205cc63724b2544c01480b919aa137a05cc11b015e0354062802903f618dc92c854b0b7e02e4308823f184e38d426f40b98c5a18dc2a3863101ae05dc06a80c5005207eca33854b0b7e0fa430b823f184e02e471a8e2712aa20cc249852f0199046e2a380af18de544c2df861105562f12083c79b004a4ee2047c6c103f6059a032ca6b0e12083c5e781fa80bf170410e80290b7e46dc173844f004a3af46a082630a2224f49e18107028a04a448c94cb0e5e335408d83cd0bae1c241f486c119e219f41698d4700be25544d8893906fe48e423081551756023c7248e1900ca39ea183c02911e20b8c3e542eb8862115c3a2874d175a1ebc0078c2b12a10b9e01482c98c6e137c92c4263805216fc61e94c8846b2854501823504c61d1c2198a4908b604743ac882d16020afc0fa817f02e63aa485b93c901520e8402285851859098e5018235149228543a3803d1b1a50bc1314235942a08d401e8d8d0922098e52b8f7700d508d631b8c1f1601052e2df854924da093c82989c7225101ae55382df144900460089513015e492c0bf89ed28ce0172008c06b27860b6c16b9371011a16fc0a585470cb214dc87e82b70021052e9e182d705da0bbca8985bf27aa43f43c48d7480d70b5c172937100d61e9c00787bd011a0274a35946714ae2e3c8c1406b811a544c31b8785046a01ac1318243049609240a593712496228c37f91ed05ce4d6461790dd00520b242708b93172e2e2c9678b9485cf135c31b862f04e615e42b742c9805231dc5c683a10b35052e0a5806a84c701ac16d814b8306492a035c5bf04c6006410f806b26020b6c13680a9031501ae131821f024e08d43ac808d0592187c0359371029605cc59b8b951e562de2035c2c90a7e098c10f8127011a0274925950305ce01ac34f42e785be4aa2164c243011a1e14164809c829714d4057c0af0052052a131d51304c6221429f808d0f0a0274925817f05b6090c164c2df054327e402291a9141d09e6aa7802909bd098e11a808d2a2618dc04e8263001e049c10e83ef04f2195497d82f1015e191a13cc7a5175a1e1413c82df142a454c50e4279972e2db461d8b7684c7098c327869e84c708d43c287592a26027416f86370c6610bc4fc8a15008a2cec2a28357141e37247954235814208d481a8a1a846b0b7c04e40a18366151ca8986370142042c1f7409d90a6039454b9467153a050c31b85470142049c085821d0139050e0a18a9b14fa519c54e800f0f5a1a743d3878501ca2a5c54a924b04c630e462f85c1046a05d454f8a9925f61c8c1218e052171098e54a9467153a003c3d3877304f22a3c4e782a104c62a62150c2a112362a7a150c2a10afa2a42150d467153a003c3d28bad046a4e3a13cc1431536519c54e800f0f5a1a7442691fb153e08d49c686031e4a49ac13b816b81de0f4c0e3816a846b039454b8143153617042e2827881cb050c54d82350b862a6407282c9152908d611a94671539048e07783d3024508d611a8a9f02862a6c79282e510d60b547578a98846b0a8454e81431536246c67d8a9881cb050c54d8541139e0b9c54e800f0c7e4cb480f87ad0d3a039423b86050c0603bc11a82750da503960728a9f02862a6c2e1891b15310b9e0728a9f0543050c140c5750a6903960a18a9b0ab615d433b82a1050203944b842a182862a6c32185c723064a944b8428182862a6c2e382810542180a140c1431536171c140860505431e543b989cf254e25c2140c3d3038e213413b80ef02d73aac091408b8b8e19dc2a0808b08ee4b3c1a8932d1e4a1eb411a87810d3a1bbc3ee938b07a203bc0b5427982ea2a620a1c143050225c414e8a95029602ba0a1c281153e30e417584e109ca2a440a1821705422a5410f89cf032e24520a1c28118722a7c17584e7151e139454884e105ce2a74429814304f22a7c54c82e7153a2a5c98b87a727de1e920a1c051094e135c0a18bd910510bae1738a9d153e09e4935926111fa32a2173c97105ce2a5414ec29d05410b9e54f828118720b9c2738f77151d0b9e1648a990c6a2a7c13c8a9724964d4c4178e048593523492542a184f22a5c2a0946726562a72140c28112e10a7610c89ce85030a0454e8029152a09e454b8b69139d0a062de8635290e492a131c263236109e6429867904f2174c54c4279953e273c13c8a950a8640d4131925d153909e6429859d206a078c54e4263843225c205dc1b904ee183437280ba847f40ccab2857283c718dc2a386590c660284a8981dd9a8206ce10e87f4814319642a38637014216fc87e86328143544c0cc81310a8e3b9c1908127043a042c14080a1001e1e9c31b874722b2271c139842f0232115c5488a8f26e230ec54f4199824e498c2b540a185be028414081b3002a06640ee8a2d13ee2784748896b093650020eec1e3008a498c05081dd0a8e049c898857a83c718f405081dd036600542a38127001e1e945d6939b22760b94898821d04c646ac23141dd8a8e003c3d7876d014206640d980151d1e00f433193ad007a4ed429341b38332151c0508029097a3a3c33193ad0a223c420ccc1991be200520ccc659033200f474793b5001e) (q (ReplayFast.packedGroup 6 0x17ca07816d02ce085c321914b0ee22eb4435813505ca0b445378cf914d905b64aa816d1396005c02f940f02da03e431a92a70f461dc481d8ecf244a093c5d68a6f14da06f49bc8cf882db0b7c4048c6102ee15fa0b3c217002e017ca0780f905be1e8c8a58ecf11d621ac3b8803d13d20b945a24121802e048402f8280821f272c2e38e4d05460b9443593fd008903e607c85bd0b4d03e62ff810f139605b42dc85bf008a503c2e281670f0e1e143b78795285247949e284e100c60fe421b80f882cf05b408785b9008a17142df8167281d05b60878673117239120b3d4750f4613cc6c289e2821f19cc08788b9281d043e2ad81670b724b6c00b86732a9e169c2e2810f12aa08643268dfd1b3e090c3d183a51f3629b2087ca67002e19ccaa785a70b722b9c2e2810f0f2a3e1c4aa410f8ee6043a00bc0170b7253dc00787a5175a1e9c3b9816d0f46005ca89824f291a503c0bec86b02ee0b946308c8b239905de05380a910d62f1487a8d8b02fe16120b6c7a3002e5234572416785be237a00bc01702ce1e8a00bd4f7002e003c3d387730ab604847228b23021f043c8d8416782ee53dc00b800f0f4e1e140b3877323ca18f43d6869d13c6018c463816c82ef005ca7b81670a8618f480f895482db1ee42d34017802e059e96d8044802f1e8ca7b940f0b7e0044aae800f0f5a1a740aa8167002d0556093810b843e087408b810b0a96212200bd29729ee0554a0780110b4e2c4c57584031106180c58c81e3031a3df457c801682cf53dc0aa940f0022169c093821f043a18dc7e993f50b8a1c043d6829b1e4a49ac34e91b705ca13849e28855032e20cc571943f161d03e607c803c82ab503c71187a2829f50fc0f141458b8a05120a5c25505a9042e0858637022e1954093821d0ece18ca0a2c7870f7e51ca08cc52b2429045e00d891b0232156c08b411ba61a011208cc119023504a6170864a8233195448d801102322cf208dc01b12390466050801b1236045e00787a70f0a2484247891c8223024c05380a921ea05fc0bd81c480a715f40f5401b9236044400d80a11abd006e00787af0eda1eb434e87a70eb2006c32a811125f60bc49b88723048605cc02984ad157a374424f84ff08062a1416f8a0080a7003c3d387850036014c04e82df008a150c150405380a6003c3d387850eb200f4022855513fa509c8ba85c109c242d49d54053801e1e9c3a3867705be181c5418053150e127c7bc82b31e5904162508104822b508c00a411180361c8c0254053800e2ac48f08ab28037006c029919302222c2c08a41118036464c48d811109b622e40298655024207d43298ed11a4e0d0c08a89490726058c56841159236357a088cacf0261014e00d82f705f21954199802909b625dc2fa91b9000207bc06c8053014e322200dc91b0035031e0428c268037031c17c8d0700364dc431b818b1dda0142063c029237216f417b865506660be4683882901b22f0c2ed805107560bc416c40b985be11e2048c8fb11dd023e8db919d0efa2ada02fc08f0b7e18dc92c805f0022135404840a38b7e420c02f408f8a92004202fc0110033498c0a54011815e004400c805f167600a4ab583f107ea38ac089405faa262cec2ce8112803300440578b3b005216fc02f8c4f0a22023c05189ed003200b445180ab116235741308b250fa1028e06380cb0a31023e01480af0022017c04781110b7e028c06580b88223162c1fa956a8173004401480af00be313ca6885bf014603543e840a38052313ca688fec811f00a41f8956a80bf004459d85bf0c6e544c32d8d5d279632cc2ce831505da05343188b5123b607046028d9d0c29004659d85bf0c6e0044a898cb30c62152c02f893d029e05f202fcb3b0c6e16fc00895131966151c2a58631222207046b1401181723b9c008805f011e1964186408f802202e477385bf0ada02bc31b80a3011e3af41888fbf26b20b1415d805d19860b2a047c2ef2a2616fc773856d005218dc49e811705b605fc08c81150222405c04782ab29a60b3413541178b7e14bc2b640a38b7e02e42b680af0a5e0b5202fcb3b022616fc2b6800d1dce2cec31b95130cb24f0c34d94af0232045c16b82b702d9004605c8ee7066e16fc1a2856d123e2cec008845900be028c45d8187126a544c11640a380be02e4014951d0591017e05c80110b7e15b4a8989ed02fe0b6c12e8249296a11643624011817216fc2b680af0022544c4f6817f0a5e0b6a008c0b92a3a16fc1a2891f1676544c4f6805f04f2004202fc18917910046a8980af0172046c17682ef180a27b42df856d0c6e004431981190f12017a008c5bf017215b4a8e8029015e004418384df2a260bb41778c0506ea3b9c1908345123e18dc05181291b3a269c30483f7071e09347324129aa1e33c2051c2bb0c760b4c12b825d0c2a1704a6982eb00ca154417180a282373b9c19b85bf0ada4e9416b82d5117627b41248257030a301402fc61529a6017a05cc0af0b7e151c05c82d50a5e18b42a580b9023618dc2a3863105aa09240948177028a0b5ca8989ed031230dc13c92f6825302bc2a380b9023618b42a586370c620b541248177028a199c094414585b222ec093412986de2cec01485bf14ae04a410f857306420d0424e849305c2120477d412990320b3a08dc0b905ae544c31680af02fe) (ReplayFast.packedGroup 6 0x36c11d80e700f61a9435486e90dca03ec73883731a320074182802d0e7a115419883c1188e03dc05583b7106a09a2016c02d1a3219c431c862b198606343e38c4700fa06846538c8d099e1f140da8d2923ea076c83540fb806e0dd40028c25197a0004672800b2a2603ec0108cd081f70a5440082b71c290166612803706ea001400086710cde339465e839b1a2608ec073803901f611b40218c750e7a346402c840e81f700dc1cd8005197a15d400580010ce2189c07a842b29da46dc2bb903920961e4201bc005000218dc31c8c2519ca32f411d957d13023422005c005197a309407d8d13007200dc07d81591a4e0dd42ba80010c52189c0b08ce519fa163499b823b01ce09dc005829700f604d408086a31a521c844c6900b1a31058607d839b02b104d60e3813482b303ec0a9cd27002e18dc31c8153183a0de41a18c1a82a7005c31b8639070e0e041a18cfe81f700dc00280fa821f39845ca40fb984a32f46938087071a55141b280f5197a00e40008ce501ce08ec1ba807b0d561a64354871b0dca1a943588cfd0ce219bc28e810f01f61cf422a84a900a206347f3902718f2329c623819d191903ee08e80fb0a66054c694847118f903ee01c800119ca08ec07d8cfc821f32f401c800119ca08ec67e86710cde010c39e8109034e03ee07d8ca682130004337826e810f0f94338866f002e05b460a808708da0164021873c806f00dc00286270d16043c6948cfd038e309465e80390002339411d827701ce19c469381351a260f9428a8bfd02da04241de85f3024b049466d413587020f740c941258b260f6a087c627006e1a2c0028423132e0dd42fd8109800230946728cbd19fa34a469580e7047600e413b81c707c2064a01bd51307ce00dc0808533085100de0008ce5184a001465e823b19fa00dc6848ca702121aac34c902e8213049469340fb81ce18dc31a863903720bfc7f381e9013a063428e849f01f625340f084510aba300207dd02f19ed036e0ac8c1b008e304a01bc515000a32f467e8d130016203429989968017309401c800119ca08ec13b86710c6e18e43378ca70372002c1eb8d190e520c3c6238ddd0e0a1cf2005cc250002339407381ce800b004c67986710cde3094005873d000233940ab8c7d0c6e4ad46688161000a329a005c0d3006e349c021846d19e618dc00584b92001002e0008d270086551422a811d184a3394073803b06ea15d400586c9031a036c63e816908e2419c69440db8002036c672400b8212002c63e40378736034a005c03700020af407d8cc70016337207dc03700020af407d8ccd0016338a07dc2bd02b600dc000845501b6325466081250d461a947d986b10456429c669825d1869036e0ad8639057a0ae4005809d198a0bfc64840d3802e30940b68d26810f18dc31c838d1fc9004e02d86370c7212e41a5400b847209d4114890e8003004c06d800b00022444a8980868003000400980db0c52189c0699389184a00747a140d38016544c00980db22f2021e689813501a6235a005c0010026005c06d800b184a03ecab280871a1200741b7957a8017000400986290c4e162499b8c2501f6021c00e800a80030614009810f02060f940008426821f004c038810e830b004c00b86370c720d0c6bc416d870e34220acc03b007232c209ac0170c6e18e469083772ae5004ea89801282431bd411e40f9933624fa07ac6370c6a18e43e580b116d608644cd8bb88027004c07a80f902b2034c31486270c6a0004156886905160a342778689024103e606d80f9026a056606986290cde0a1c06c80d5055903e600980f581f6040c1ce40138c5219bc0ac828701a603e406c89410dd61e3c1ba80f501fe036c314866f02da318473882570b5a51e40098c4f194e30946238d2119b633446948061149609ec0fb86a282b30dd40ac80fb020603d4983816d984a348468c8c45188d056607c80d301b220f42ef40f981a6035c07c886881ab03540628416826b04c469340d38002034a06dc0db05160a249e540db8002036c9508e1b0c56043c1b2924c821f18dc31c80171a4230941c2957281b70004a89846d0c4e21a40698cf3029a31f40878251194e06dc09f8f550d52036c14688d71c361b640568c25188e0dd452540db88da189c69586890d0e314c15b87eb0a1a334469080db05060f540ac410f8002043c3148e2f219618d42f9812180ee34aa087c639022e000408786290cde0a1c1278c20821f000431c81170be634ac5c6829b0c6e043c090804517e22ffc7e987a70c0e2d52090c639022e18dc0908bf517e5048631c8117171a003c3d387730fb22d6c9fa8b56821f18e408b8637021e172c2e18bfb14c6003c3d38773254e259a087c639022e18dc022810f001e1e9c3038b5d0b8e2d7a087cbf917ed03e63c783f3050902b66908c25002e081c80783851a11018e0569198802f005c81a95670f46048409a857500c6172c6088e4280c704d40878063021e017ca078955043204d409082df192e29d2031c01701f223ac02289e900be503c3dc89e300c61b5a087c1210b4e255408782df002e04d409085a701f252c431a922514ea29b4537939914cd048609094de826b048409a89f7026a0484a6e4167a91a02fa09ac1350b4e171c47e92690f7a1e8c3b9948d281e452c47b8798826b005c07c86350cea))))) (q (q (q (ReplayFast.packedGroup 6 0x21ac57b948e8073181c5bb40378002521a019d48d002500b611185e880472f1416a82d704a605ec06c40218b82171c052401d8802005a009c04105c64a7a006c051042e003c3d38773123a4cb48d88b010ba62482005c11705e249fc9038d5d0bc2002c9b180250a25002e16e84f6800b000432a92fb026e18ca000c00519e605943388163001a14f400580010cde184c69386710c6a18e46958ce51a421cf4300804308da2dba006c00d0042349c00286710cde0e446898c7d0ba21cf2006c7550009002e005800519e619bc0b1815d0ce21cf46938c7d1a1e34a2005c00519e619bc0058637009a4294000833d02ba03c48ce800d0c4e1fcc167400b8026008400580050c6e18d431c8d27003a0e3c65e8d0908aa114c50d401d8026349c021800b239204740108cf3000a0004338866f02ca0574042819b16d609bc13491030a7a14e4149801d1be5008600280010cde32b4aa68004801733cc00281652a26002c0108cf3000a02140ae83f50c4e1fcc16782971aba0362010c013002e349c24d8042802733cc0168036801733cc00580130c72001431b86270c6a18ac0ae81630912318c07a80f90c3a2842009c013000a19c408e81b1230e0dd4009811d031a002c31c81170b82000431b8023004200cc6718ca31a4a347407781bb07a6488c61c81e50dbe1b9c3a1840d065a23345f081ff1f39008e00283910071004e6798005002600b40118391006e00e66948d271a2611bc02140378ce219bc39e402399e600b4009800b0c72045c2e080010042008c0198ce31946349468e80ef07a6488c61c803d023e1f6c4a580bb1f3900ce31c84552a8e30e2011c02d0c72001431386350c56318caa3803d02ba12240af40218c72349caa38c390046008462d402d82c60012011c6391872008401e80050c6e189c31a862b071e121407c92810161004e0058639002e0414693400b8ce214e2002c00b0046004c00280010ce219bc30b861110e6401c20f803880170b5c0118013000a000433781d50016131401686a10a36106c01b402d8026002c2628023000a00b420d93490a46353a016c00b005a1ca40198397004500de49b93f8805b004c00584c507da000431b866f04de12e41d9400b801602540118013000a000433786170c22107c14980de801700cc314862700161634009866f0b6200dc18a82d480170014000866f0c220014011802d0836107c00983e70ce20a5c01c803b012e002a01dc671002600b41f380050046106c20f803905a900ce6128023005a5514000803319c900e634282990e1900ce0168033000a000433780230c220a5c1c68881083e004c1f891f71aba004a019ccd10076008c00283750bfe0a9a011c1531a4e309400280870045004e00986370c720d0c0698013800a00b4315862700661214693841b0736004c07a8cbc806f0004002866f0c2100ce0168005006600dcaa282e50c4e18ac24480010cde18442e0841b0c6e18d431c8d271a5231f407c809108e20cb45b88117027100de67e802d2a8a00140168c25006634a40e386270d1618ac244841b06ea018400086370c6a18e401d8d2718fa339423880f90122039c13b832d00f22dcc61c86a309d204ea019cd29000a00b46128cf3083600cc679815b194d00ceaa28d270ce218e433785210f8a30e401e811f02ae1cf2016c005004700045e04021892a010a002c00119ca00b401980210046001401b8c251a420004212828f0cde000431b8b8503fa15d403f86a31f66089c668402d804600b4612823919a100ce00280010072082c12e90a500b600cc6708c17186a016466e4033806600e410590a500b609740118005184a08e46658c33198e01661e18385016500ce01c825d000a082c852805b00ae00cc011800100b2038461286370c7201f46658c411a0609d44c0837500f607443558699054901f668480e90d4a1ac48468c4680b300046708c17186a33743a880e8807300046728037984a008c6688021004608dc65e80390aea00145788fb30d46243c1ba80591a42042407495768043008c0028001184a33946908cd10472259c3008d2b015a0dd401b8eb11a3201f40108cbc80fb09746238a411fc6020201bc00119ca08e413a842519b6080c1124023800219bc011899d04d2000431b866f04122e12011c023006d01660028206804700b400286370b0630946908d2b00c218044b3823b19e632f41478023056a0adc15e8d09188e33f402c8c7c806f309401b8d1280b30f0c0e181a4806f00b42ba8005000219bc6908207002e0e64011826f197a1ca401c807d1a32400c7f8402d80023392011c05b004500761f380df0f6610a2005c0df05ad001601b80050c52189c31a866f0c56002c1f283e307d20f9c20a8c030b5612143438d27026225b407a8cba8017349c61280370016001400e8059005901f611d8474805b0dd40008ce5197a0e6c689823b01ce00e403d86a30d4a1c843668fb30d62402c5788d1919a23d1c016812480b30074612803706ea002c0028001071a339465e80db0476039c03d86a30d4a1b347d986b115e233440168cdb07b6164c1aa8d951a56165468c402d852a32f40008ce5005a040407b8ca7188e0b4c8138191191900b604b8b2503ae11ec6948c7d1ade323200ecc25006e0dd40058005000219c4337857500b20e34aa28ce5197a) (ReplayFast.packedGroup 6 0x16f453f82e3122e02ac01b800715460e9491b8aaf09ca4d4c81a806a80a70174070805f154a16f453f8859206a01ac2a089d105c6245c055803700a6093c3dc800706b22a8c557809d09ca190c19694a7002e035473485c10cf61ef43b982b10ac503864e8897301c2039ca468e0081cf38045548aab14fe017442c80e7154603bc0788007273248dc55740f191461bfc4e340ef94fe2aac0738aa308062aa442c801701de01ac2a28e030b8625d43ca80070f0a16641218f9a81df16fc2a391dd16760d1460640e78b7e52c402e40e180ba40d4070405d93a2366c07a87a7155a216453f80ef09ba04bc02e8aaf01ce2a9409384690009039e4e880e712e5017655680f101de03d43d7876d0f5a1cb43d387370ee6005c02e8aa5078a3894551405d8cee2ab407880f50f5a1a7400b805d03c62aac1c5806a81df03c400b8aad013a045c557845d01de2a9207ac00f155903c655680f10f4e003a078ce0101ea4e5419080f1154a1dcc8f2874b155103d655680f1154a274404e8117155e3f4c3d3860714fd03c64e88aad01de2abc08b8d4d1b3503be4e88aad05c6245c051948d15562aa438081e300d5039e3b980e7254e01aa074c7850ee6150c56a91e481cf039c55182190eb21dcc8d88aa9049e153c20285b90b622abc40383a10c3e0b8c8eb8043122d039e0738aad04321dcc8d88aa91d9e366a073c2190ee646c4554824f080a05d455785c1268a3c92070caa5043201aca33932d155900060008f7081bf000487540db80025222069c001250502ee0008dde816700042f340b18002480a056c001105d02ae0009224814b00041ab4095800244d2049c001125502460009144810f00048224081800247b203cc00124b100ae0008632804f12c49bd85288047008c0b2816302ba02140138081005616e4a89886b049e15a43f98c64805700ac0428487088214ec20a80790ad102060138085000216e4a89886b049e0bb415d82b705de2f1418b859106c229c203fc001005e01e41b3803100a23b7c6ed817902a1009e013808502620d8403ec36500f7544c5e28cae804f04c41ef800102624934221800725d2111421784e10bfa05940b18083001e1e9c3ac8071004e12c40b981be80e308840188095012601c2015c02b026244241c792ae80574484041807900f6049c2a485b706761ccc015846680f74484041874b06ce014203cc0950126498c8ce807183520142011c07900f60204048804d02ca058c0ae8071010e008a038d2632339008e00787ad0dee01c432e85eb042e01f424a807f18e202140268023014901f603e8958814b085c00787ad0dee029457086fd00fd02960468366812301e4040807b02ca058c0428cb509ea16e402882bf0bf23aa2043c775224200ba040c65d00f617ac03c80710102021c3a58050810f197401e849f0bd6003c3d6869d1b82273c36589f8810300f424c849f001e1eb437b821700fe00946e0807d80fa273a03fc95b13a201f6151824080f701e40418165010a01ec03e85492a3a051c508407d80f601f401e849f001e1e945d687a70ee60144341874b022e28740198a1280fb08841058557260216d203dd103005204f4269836680f304c403c843b022e110c0038447088a10bc1ef846d001e1e9c3ac8773029a020c0b28163008a01ec24384e100fa479403f89e1143a115417084b10dba376203fc443000e10ec31887a5175a1e9c6d692270b824c2411a407d801e1e945d68a51104e36b40188553149101ee1c8847f0a7611ac01e4079800204c41ef865b249a0534042901523b60d7431985591cea08444ed4061865e001a02dc327280900ae105802a80b3000433a40438afa001a020c183000d00fe00085f48077052c4584007a8ce001a019c5b9049e05f200dc5c50089004e7e59143285d00260bb8c60800f004c0038009291e4b943dc801a8013001c01985930022002201cc2fd163d0026004803325ca003c3d38773000e004c3dc80390fb2524201cc14305be283a019c001000e004c019803909ba00ec89a8bd28077000400980391efa00cc00385bd25ca003c01f948700761ebc3b692e5179a04c45d18ba9163d00fe0008039000e004c26e9135156900e6000803325ca003c00380130bea00e45598ab5013a2ac410d854c807300cc972800f0f4e010401d8b470072011201dc007002646e42de92e5001e1e945d6863d049e05dc435826d05ca085c0b84033800e028c009400780664b8c003803b007d001e00392e50026049c2df955d0216523a01dc001000e4b940098127043e08742df955d001e1e945d687ad0d3a1e9c3c2863d27ea4e6c89d93c505ca00ec353915310aa053c4d7403b84ee071c42d82e90e26048a003c03325ca001ca47803b15662f545e986a7135900ee9728007291e18f401d800f0f5a1a743d38785008628dc46389fc808700ec0198044800f00ec9728033001e1e9c3b98677000e0114518947b13f900ee9728033001e1e9c3b9803b0cee001c16f8ab3156a51ec540403ba5de4b94a47863d0066003c3d482df1566051455a4033807600cc004404185be28c201dc03b25ca010402c81170086523a02ccae90025010e972808b042e003c3d6869d0f4e010c10c8bb11465010e4ae898b0c0e2662020c967043228da01dc5b925ca003c3d28bad0f4e1dcc2b0891b049e)) (q (ReplayFast.packedGroup 6 0xbe011805115d2000a011c00f0f4e1dcc001855b042e12e42b085650a7e0c84016802304424d845de402d801e1e9c3b985650642000c8d881410e162bbc4904023a26e00ba005c00b001e1e9c3d487850046150c03887cf2681008e0328003004a008c2d48a7e804716e400190430b72000c48d886b21ea0b94697908302e6001c9f090bf0429002e0018023001600b4028800f004a085c3d3877323622a2464f8a8d14fe2a1c5418b0510d500b60118a890f72000a011c0230017002c0344023a96e18f40018023005a327c5ae8543002a407c4b3402d8006009401181311fa61ebc3b6803316822d2c01c802c8067000c2ad800d8f720032011c003004a21ac17292611e4a17046bd83ff005a008c003928917d9008ea89802301924d84028402d968236fc5a54003822e003c3d38773006600b402385b90132000c53b821700120142001c047005a000c2dc800f0f4a2eb43d387590ee621ac12790f505ca05cc7928c8b0b8216bc1d090b7000e15f48e680508007011c01981170b7200b400787a70eb2000c87a817305c224cc2be80f127e6001a023c033001e045c01680470f5201940348071296e000a038c63d028901a6a4c801480cb30445434047801e1e9c3b988af0c32011a001c117006600b42ad8a8d0d2a000c6b54047801e1e9c1968607067100b60168033166a045c59c808b166218f400787a9028a2ccc4358aed02e900b601980ed0066492c032802d000e0274608809d022e003c3d3878509e651aa016c0332496019408b800f0f4e1e143ac8773005a01a44538b970a8647941d291a9008e0c94121824505b610e49c84069801e1eb434e87a701d2046a016c0332496019400787ad0d3a1e9c3b98117236215848a58b8b172e14fc30c8c3b16da267c04e8f87005a2e82032d513022e003c3d387590ee616e487a80090afa05cc0788217000e0e8479d8560806700cc01f924b0066003c3d3877300ca085c53b803f122500ce00787a70ee6019410b806914ee003c3d3877323621e945d6855b122601c48dc803302820b7c5434069801e1e9c3b98065042e46c43d28bad013a452c925807105be2274019804480cb003c3d3874700ca005c03480070426027403d8c3900fa0b7c4fc407d801e1ebc3b687ad0e5a1e9c39b8773078a01c203dc03f00a101a6056805080cb0144aaf805120c6003c3d4800900e2019401e804500d2086c03d9445000d01ee00787a70f0a22441b482e51b7e2832034c7af0eda1e945d687a70f0a27e44e695090cae001c1b489fa80cb18f4007855b05be02744b78065203e150c0344071822e01c416f809d00ca2a32038c1171a7d01a614e8a830a9a2a1a032c00f0f4e181c2aa4031a33a32d2011c0690e46142409581330cb63592001c0310046005c032807d029a461c0128003020a058c208403180fa008c21180170062014425c802506920e22018c0231efa0d0c03e84230712005a011c06500fa05340128117004605a4038812d183201ec65a803106ca40541858487217a110c1178964806301940a6807d004a008c0b48071025a306403d8cb5025a053432d8031016606840df4031829a196c65782ef05da02cc05d803107360e7c125878f04cd01ee0128071031a04741ba800f0f4e1dcc10b84b9233a42bc1068081005e06fc0d094ad01f61c2c0a040718e3a0142011c065004a021c03e81630046020c08b8065029a196c51d8365202a2694243844300e2024c03f8a5319bd008e6578065004a021c01180dd010a01f40a6865b0166348c047839506c201ea047cf33132e1f842434087829a11b466c816f031a32fc70d91b71c42396c7688ea3036e04fc07586d10dc63b0c0f2860d1d9a148475d87e11da501f60a6806518e2021c0608df709fa01f47a44087804a05340328ae1010e19cc09e84db2aba3bb425c818b1d3a05a402681be810f00940a6806518e2196c29e8539011e4a848db80d90f6203dc07e8017068605a458d847f010e01441338231049602cc427408f829a019463880c304e201ea032c09f029a040403281f103f22b84003865b001e4a64012924b289a1384596800f011e43d416b8bc52a423b62032c09f0e1203cc32d814d004a040400787a700ca0304245811106ca005c48e91df249503ce080800f013e1c2403d80f301fe1d8c76c4101804a045a04fc1f503e607b40848101093e3df404e8105002e053404f811100f5027e007814d0cb6045c8ed941b013e10bc270800726ba51aa084c00f0f4e1d1c7be81f51872042c20e811f000e0d8400b84a10211047e08581f51efa30e401e814d022e10740038433023e13842434109a842042208fc00f26ba4ce2085c10b2a2609c44254111822e041400b901506ca0522085c1f300f504260fa8abd0203077c0fa8f7d0212045c0858acd03be003c3d7876d1a721384080410b83e6003c3d381df1a7213840a691df002e506c03ec07d25d1042600787af0eda045c04e8c391a72138416f8a1d0203436c891800681f7374424f8abc81f30c9c00b40f5aa3609aa066cbe3019903c60bf824f0b4230b42d782c30a9e38ba077c11118c1039e201937102e643a400387231239001600285672a26195400282f11c220b62070c5bf043a092c0d593a081ab544c0ee93c281570b7c029406b84020e5c00b405393a2014c554805d01c2) (q (ReplayFast.packedGroup 6 0x43d46c580090b5e05fc2c2804d07c621741f5806a8027028c06080510f720b7c022807d0046027403780130432048402e81d30446107405f808d0bba50ca044c5bd006e0222073c5bd0c2e378c4df861081c3032403740dd805a0b7c02240cf9bc616f4179865506f503363dc808681930b7c03940c3800e10f40c1811880a3304402840038006043a060c003021900860018020806b000c01a40bf8006295a05dc00316b102e600189d68167000c53d40ad80061a7a050c0031589027e00188768133000c0e5409580062d4a049c0030b9d01de00180768123000c594408f80062ae2046c0031575022e0018f308113000c95f408780064bda042c0031081020e001883a8103000c5d7407f800628aa03ec003158501ee0018ada80eb000c59b407380062822038c003168501be0018a8a80d3000c5b0406780062d32032c00313bd01860018a1a80a3000c56b404f800626d2023c00317d501160018ade8073000c5b2403380062f1a018c00317dd00be0018b9c805b000c532402b8006264a014c0031219009e00189688047000c4bf401b80062682007c0031731000632a82f124fe35747cc82d7015e01e426183ad0002062a005c00314ca006c2f540058302001a001c005123600140cc8023004e0014a89800309b60254005857d049e05dc0168762801716e40024003800a16e40028003004e008c005800f0f4e1d64a89857d049e05dc87a800726021d8c0b9817f005a20a42eb8d8b0df216bc3188c55074242dc2598b8909ca30e2005c023031a009c002800b0006005c015800f2a261eb437b85b90afa093c004817710d6085c25c8763170e0a6c11e824100ea01cc016803f089a00a49658bbc805b38bc29840298b2611342968e9b0d6e3752011c027000a008c48d80288057023400240298b72017c05f4027800a153c2e9824f004e000c01784b9177a15f448e4027805a001200ac02b1b1630b4a708c2d049e0242006cc5f278e5092002c00500220032002c005004e00340058015005200bc94c89210e022c02014c01f04fe001c00787ad0d3a00a401e8045255200bca848247058100a613f800f05be0274003818d005e00c4a848029158100c600787af0eda1eb434e87a70f0a1974066803303b221e410240298f4a2eb43d387852a12454c55f4015801a001400787a5175a1e9c3c2801505be00bc2874027804e134c45c800c804f0034003802700520014005865d001e1e9c3c2803103c600cc01c85eb008a4f8c52c4039800e003c3d3878505be2b7456993e315b100ce5af8b6316b601bc1518a8c80630034093821f043a009c0188005253100c600691931f063412013c00d004e3f4c0028ed9005f035405040279c460036011800500062b34005800d004e000c08a86a71821009e31e800d001e1e945d687ad0d3a000c0058ac710ca2b249fa93c522764e6c14f816a801b00fc002802f001e1e945d68027001a001c44884d703060b9487c8d96804f000c566400d8f52000c2728c3b26be51340068f7d167e0e945da400d97060e945974005822e009c3dc8117004e1374002800d0caa00c40178fa90baa3892017c0031579009e0118005822e0094002400d822e0094006800583c6049c10e82dd1c72044c002400d822e00940988003001a009c5648025154a039c5424027822e0094098800305be288c08a80e71401003600681168047000c48e400b801602340058027002200cca8980d501c2044c01189c30caa0bc40aa8e3905b1008e019802f001e1eb434e800b01aa544c00b801112ce009c0118e0312c626f4171815511e500ce005801112ce009c0118117006625ac3ff849f05c6199405c8994805f002c008896700461474012802f1d4a26a40678e39000d00ce0138117134500be005801112ce16fc01194d7004a04c433287ad0f5e1a743b6802f0806228467a8c43060225e2017c027132a33ec4c740278016008c017850100223f4c4b387ad0f4a1a745d68039004e3c9462f8991278a4fd428f82fb0fde0222013c00b005e14040088967004e19dc1e585c5006500e6005802f0a023f4c3d28bad0022259c013867724d64e6c1e5803381aa267a017c027001616fc31e86770046001c27292c1002249ac4b383cb0b8a3e5c4cf94d7002d009e00585bf0046127c7c480270a9214040304027805e002c011849f1f121ebc3b687ad0d3a00444b380330ff601140138990806718f4011849f1f121e945d6800b0022259c2e487ad0d3a4f1c9cd93c522764fd43f784eb08160bec13b8066805f002c0938023093e3e243d6869d05c600bc3f48957000e0ec40088045278e259a017c49f1f121ebc3b687a70eb21d1c0c7402785be0812011c1290a2e000c3d58e231a85002e3d580038006008c318843f087a2ef400787a70ee617dc013802f0046000c2e680450046000c2e6800f087a001c21d800b05be090c02992fb18762b62017c00f0f4e1dcc001944723c9002e005800f0006008c21e80070b9a1e9c3c287a5087610bc0178543006500be8d4804505be0abc02986410c49009e01180030876173409884dd001e1ebc3b687a70eb21dcc21e8007085e46c42b2814106421c2c16f811d0826014c56084e3004d00b62dc8269009e09b2011c02300a2000c097802f005a000c0118051001e1e9c3b9911f06424794019cbbb0089) (ReplayFast.packedGroup 6 0x22e2018c4e10a1a00c42e182df00f500c62a280b70155001e0208013000d00b6a06879d278900a603485c50071002e06082190015009e045803109c600ca011c4331249001e26680068043133c00340198892001a00bc44b000d004e26b8006802338dc1ad400d8042014400580010bd601cc00680c1002200f42018013003217040118007002e009403f84e318960c849ca8086802f01cc0288007074a17ac2018061013210cc9e88843281a005c03f87350eae0b1c257402380161c8c0434019801600042f58073002200f40108051001a03042a1801928ea1e2c39d877f06420264012807f139244dc00340198016004c32880730042014404283a5000e019417080290dfe135c7cd805904be092c052812d1bf1004e00580010bd601cc008803d08060084028800d0182150c05f85c3119225d443f8099000e0e848d380868023003406080730042014400580010bd602146838007074a004405f85c301a2384c897878b00c20c843af802509b200d46d4913c802301cc0108051001600340608543000217ac04285ef002217042f888d5010e005c0f7825a8023002c0108051000217ac00680c1002619cc2f780731a0e001c1d280851eb64ffc8f8807f05e60bd4270843501b200d43ad875d010e1d2439c81ef1afe0e4c00b811d1596116c030400d8b7e006400580010bd6003405f85bf00e60084028840300220094a6b807f002e125c04393970185004628e800b00ca16fc0108051010a0184011874705c2004401493c100d6001c9e880168047002c00085eb00ca009c3ca86ca803300f401b8056802301fc03c8060801b002c32a857500022cf2005c00b0bd60084008400b80e6006400385ff00b60304006802100c201440058e12803312ac011802d017e171c02d80c100e6020c006802100c20264028806d06262cac60792f308060fec20381c704fa0722006c073005a17fc02d80c100420144005854300ba005c012807f0c8a2814003802309aa00ec05f80190f26003401e40238112008c1909136804700b402d80c10bfe017c012807f0c8a008401180508113016c060802d00420144046807f0c8a0224043408d80e617fc02f806100b60304010805100ba005c0168dc5007a100c6a4408989e61e0c3e095192275017e2e081750015016e01680850b7e01cc02f85eb0112151c010805100164f0c06a81b300c2016c003834504e5016e04283a5270201fc0358017238a1e7402d4089817e01cc2df802d0bfe171c0b38051011200f40699043000e01f40304089817e00b49fd800c80fb15141d29417256249e203cc7cb04c901ae2df80bc80c730b4435854f05ca49a405f4011810e002416a82430012224400380010b7a00dc0668061007a014400880c10a8600b416b817300c601ca010c0210bd60136004886a8043021c2ff85b900421dcc0268079074203c487a402180ca008448d802c80431e542dc824f00423e1c013404d809a001c3b9875900f200b497c806b00fd01e6a4680c1080a03bca7980be80d73df403085a5216d0176200802d0652327402888fd0802235430c8752809b15f4043404b80d200e42738afb1b8e02ec2e0817500a100ee5d6877b0169008e2a1855f23b21dc41d08bad220228d200cc43d00320b9489e8b6706420cd491d8b2b0ee213843bd8a350742474c01d8050803339ac6074001800216f4026860f0c2e178441482f50032142c93f40198032012a000c02328c6008c00c82f50dda000202bc02905c20192011c2f70032013460280570b7a02bc03c80232992184407b85c1234224141218217246e014432680c08047008c3f5909b0c160024346405783ce1a5c0818946809b02bc8dc40238b2e027c33c4019a46e0132004c0cd010e002416d8019037a01e200cc2f10012013417280230032037438380bf0182150410b864300ae0b7c03780e5065a158c04387710afa2eb4047867e80af150404c803d0ac6021c3b8857d175a33e40034023810e00247cd821700a200440608007004605cc05680e100ab10cc739402385b6002602a8259049e014416980090022030404381ad0352137426b811d000e008c0398c7300c1008e16f802300de038c04e4055810e015c003805505a6002426b80890359015e1278011009a017402a8017049600242de84ab010e1ee404680c100a2090c02b826f013601ac064405d80aa0174169800900fa021c044c24f0022092c1698291012e013437f872309ae228c05380a90f72365c0df80a50686076c43d83ed07e20c7a03ed1c7010d017602e808680d7150c1d291a906520d3202ec007049e014402a80110182150c1488243009a00242de806b05ea1ee402e8093018a029c4bb80f5042e04748b887710ef21dec3a691a9174e01d2035c7b901210156043824f00a20044060824b05a60a4404b8243009a002417285bd00ae09bc05380a900ba1ee41778bc5180a18542e089830bba509c26580bf0f0e1e0c05080070ede1f0467c80b900a9015e12e822100ae03d202ec2f5019d01362de8012801316f40048013806e021a004c013039a039c15482ab2a260364178829b03be0b946fd80a3001203040168065007a01443dc830300c21c5c8a387590f0a01cc03f83692526001a009c1cd01ce0aa4155951301b20bc414d82e5011237ec0098009aa2616f412785d91af6)))) (q (q (ReplayFast.packedGroup 4 0xb6c12190ef1f45004687a800b8022013c00e80dd02e600cc008800b001a011c0608067002a3df40138081189a31448b58051032a02fa00ac067012a30e45bf856500aa1ef43b880510eae4fcc0314011802a00c43ac876901ba00cc3af87c309ca05ec006803501660b7c0d1819f27321fdc9558051020e02fc00880c710d500d605980df27320142018c015006605cc06e90e300620e8402885b901e1005606e84e5006605cc00a8f7d00e2012c7e88f7e802b00cc0b980dd003a0304272807522ea1d743af87830f8602ec32c803500a2153c00a403580d200a425291510d0100ce0b980e10012037400e80c1009a01442a180310eba1e0c8a791a880630e9487192f9279202047be8c38804700e401780b90045007e16f800c803b00cc00f80a32a265234028801d006100b605982df0b8a011200ec00d007602cc16f80452702014c035801d005a009407c80ac806300cc00f80a3001a523402880bf00ee00ec2a282df008a281403e8053004a027200fc0332616028c2df80310642138401b800d291a014400f803b074a02cc05690790eba028439c877e8063523400680510146038401a85bf0196035c062803123ba02fa01dc2df00dd00d62b885bf006e028caae803526e235749eb817f04661f9a01ac2f11aba32bc3f340338026) (ReplayFast.packedGroup 3 0xe0038041000a00fc00e80c110d60b5402882430006002e00e80c10a86001c0208173000a00fc00682df005a324c037400380a210cc017809d001e000c25287850f2a3e1c00d40098b3246a40144007800a0b6c26d919104be0162002c0090026010402c82d700160024009804101ba0b94008824b04be06b40d781cd000a001c010902d0032005c00a400580a20e8493c80bf0cb202c49ee83b5000a00560968f528023010416d400b80860026005801100120b5a008c0b301ba002c00e80c1002201442e2801500ce0e949c0947501021e1c7be876f0e92025461c8e83174e0acc006401580a2171400e80c109ca)) (q (ReplayFast.packedGroup 2 0x240078433001500260018025003a03042a18007008205cc01185c501c20e94a0b80ac80070034055800305ca001c020817305be4f840224003800600940038041001210d400f80528013000c16a8005004a001c0208173007e00740608243049e01442a180090f161e0c3af87c11e5601c401c804900d1) (q (ReplayFast.packedGroup 1 0x304002854300021f3c98586890f0a13842e0879528ae01bc0348f8700550016001891b00a1000e002800301b60142001c007000a010401f8003004a) (ReplayFast.packedGroup 0 0x28ce021c0019371008205cc32a82f1003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30656 : (runProg 6 (evenMask 217) (s30656,get4 s30656 0) p30656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h84 h86 h90 h91 h93 h96 h102 h108 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s30656 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4262 u90 90) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z817 1),(R (R Z5367 u90 90) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2042,Z5866,Z2042,Z2042⟩,⟨Z2888,(R (R Z7156 u52 52) u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u76 Z178 76),Z4506,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u7 Z1146 7),(R (R Z5600 u96 96) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2230,Z6238,Z2230,Z2230⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R (R Z7595 u28 28) u52 52) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4944 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u30 Z1620 30),Z5678,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2437,Z6606,Z2437,Z2437⟩,⟨Z3524,(R (R Z7835 u52 52) u116 116),Z3524,Z3524⟩⟩,⟨⟨Z632,(R (R Z5127 u84 84) u102 102),Z632,Z632⟩,⟨Z1827,Z5773,Z1827,Z1827⟩,⟨Z2657,Z6875,Z2657,Z2657⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4288 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5383 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2076,(R Z6014 u108 108),Z2076,Z2076⟩,⟨(R u57 Z2946 57),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z270 u22 22),Z4576,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1191,(R Z5617 u96 96),Z1191,Z1191⟩,⟨Z2256,Z6330,Z2256,Z2256⟩,⟨Z3341,(R (R Z7693 u28 28) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R Z461 u12 12),(R Z4987 u96 96),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1712,Z5703,Z1712,Z1712⟩,⟨Z2461,(R (R Z6682 u52 52) u116 116),Z2461,Z2461⟩,Z3642⟩,⟨⟨Z683,(R Z5155 u84 84),Z683,Z683⟩,⟨Z1871,Z5791,Z1871,Z1871⟩,⟨Z2746,Z6920,Z2746,Z2746⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4308 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5399 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z2119 121),Z6082,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3021 57),(R (R Z7341 u52 52) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4627,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1377 91),(R Z5634 u96 96),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2332,Z6406,Z2332,Z2332⟩,⟨Z3386,(R Z7749 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z519 u27 27),Z5022,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1758,(R Z5722 u102 102),Z1758,Z1758⟩,⟨(R u57 Z2509 57),Z6743,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3691⟩,⟨⟨(R u7 Z720 7),(R Z5188 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1931,Z5811,Z1931,Z1931⟩,⟨Z2825,(R Z6998 u28 28),Z2825,Z2825⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4442 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u86 Z1114 86),(R Z5415 u90 90),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2180,Z6150,Z2180,Z2180⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7477 u52 52) u116 116),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4691,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5654 u102 102),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2401,Z6514,Z2401,Z2401⟩,⟨Z3470,Z7797,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5082 u84 84) u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1796,(R Z5750 u102 102),Z1796,Z1796⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6840 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3754⟩,⟨⟨Z774,(R (R Z5351 u90 90) u96 96),Z774,Z774⟩,⟨(R u7 Z1997 7),Z5842,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2859,(R (R Z7066 u52 52) u116 116),Z2859,Z2859⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4268 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R (R Z5371 u90 90) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2047,Z5872,Z2047,Z2047⟩,⟨Z2908,(R (R Z7165 u52 52) u116 116),Z2908,Z2908⟩⟩,⟨⟨Z194,(R Z4523 u102 102),Z194,Z194⟩,⟨(R u71 Z1161 71),(R (R Z5605 u96 96) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2238 u108 108),Z6274,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7625 u52 52) u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4948 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1666 1),Z5685,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2441,(R (R Z6622 u52 52) u116 116),Z2441,Z2441⟩,⟨Z3550,(R (R Z7842 u52 52) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z5138 u84 84) u102 102),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1836,Z5778,Z1836,Z1836⟩,⟨(R Z2661 u116 116),(R (R Z6881 u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4294 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z942 u27 27),(R Z5387 u90 90),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z2080 u102 102),Z6030,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u121 Z2951 121),(R (R Z7281 u52 52) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u86 Z290 86),Z4586,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u86 Z1212 86),(R Z5621 u96 96),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R Z2268 u12 12),Z6346,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3355,(R Z7708 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z470 76),Z4992,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1724,Z5707,Z1724,Z1724⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6702 u52 52) u116 116),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3649⟩,⟨⟨(R Z699 u94 94),(R Z5161 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1894,Z5796,Z1894,Z1894⟩,⟨Z2764,Z6932,Z2764,Z2764⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4424 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 (R u86 Z1051 86) 93),(R Z5403 u90 90),(R u93 (R u86 Z1051 86) 93),(R u93 (R u86 Z1051 86) 93)⟩,⟨(R u121 Z2126 121),Z6098,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3045 121),(R (R Z7381 u52 52) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4646,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R Z5640 u96 96),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R Z2342 u125 125),Z6422,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3413,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z5040,(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨Z1762,(R Z5729 u102 102),Z1762,Z1762⟩,⟨(R u121 Z2538 121),(R Z6760 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3710⟩,⟨⟨(R u71 Z733 71),(R Z5192 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5817,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2833,(R (R Z7020 u52 52) u116 116),Z2833,Z2833⟩,(R Z4050 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4450 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u86 Z1124 86) u94 94),(R Z5588 u96 96),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z2187,Z6166,Z2187,Z2187⟩,⟨(R (R Z3120 u108 108) u128 128),(R (R Z7486 u52 52) u116 116),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4727,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1574 u27 27) u29 29),(R Z5661 u102 102),(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨Z2409,(R Z6542 u28 28),Z2409,Z2409⟩,⟨Z3489,(R Z7808 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R (R Z5086 u84 84) u90 90),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1808,Z5754,Z1808,Z1808⟩,⟨Z2605,(R (R (R Z6846 u28 28) u52 52) u116 116),Z2605,Z2605⟩,Z3759⟩,⟨⟨(R Z783 u12 12),(R Z5355 u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u71 Z2013 71),Z5849,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2864,(R (R Z7080 u52 52) u116 116),Z2864,Z2864⟩,(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4276 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R Z5375 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2054,Z5970,Z2054,Z2054⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z7172 u52 52) u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4546 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5609 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2243,Z6298,Z2243,Z2243⟩,⟨Z3317,(R (R Z7632 u52 52) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z418 65),(R Z4979 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1694 65),Z5691,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2448,Z6642,Z2448,Z2448⟩,⟨Z3606,(R (R (R Z7849 u52 52) u108 108) u116 116),Z3606,Z3606⟩⟩,⟨⟨Z654,(R (R Z5144 u84 84) u102 102),Z654,Z654⟩,⟨Z1851,Z5782,Z1851,Z1851⟩,⟨Z2665,Z6893,Z2665,Z2665⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4298 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z961 91),(R Z5391 u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u57 Z2086 57),Z6046,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2961 121),(R (R (R Z7288 u52 52) u108 108) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4594,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1296,(R Z5625 u96 96),Z1296,Z1296⟩,⟨(R (R Z2318 u46 46) u61 61),Z6370,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3373,(R Z7723 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z481 76),(R Z5010 u102 102),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1734,(R Z5712 u102 102),Z1734,Z1734⟩,⟨Z2484,Z6716,Z2484,Z2484⟩,Z3663⟩,⟨⟨(R Z704 u94 94),(R Z5170 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1914,Z5801,Z1914,Z1914⟩,⟨(R Z2770 u125 125),(R (R Z6969 u52 52) u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4431 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1060 93),(R Z5407 u90 90),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2138,Z6114,Z2138,Z2138⟩,⟨(R u121 Z3055 121),(R (R Z7409 u52 52) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4659,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R Z5645 u96 96),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R Z2347 u125 125),(R (R Z6442 u52 52) u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3425,(R (R (R (R Z7764 u28 28) u52 52) u108 108) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u91 Z538 91),Z5056,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1773,(R Z5740 u102 102),Z1773,Z1773⟩,⟨(R u121 Z2547 121),(R Z6775 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3725⟩,⟨⟨(R u71 Z742 71),(R (R Z5343 u90 90) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1984 7),Z5821,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2849,(R Z7031 u108 108),Z2849,Z2849⟩,(R Z4070 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z4459 u96 96),Z141,Z141⟩,⟨Z1129,(R Z5592 u96 96),Z1129,Z1129⟩,⟨Z2196,(R Z6194 u28 28),Z2196,Z2196⟩,⟨(R u126 Z3205 126),Z7549,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4908 u84 84) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u93 (R u91 Z1592 91) 93),Z5665,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨Z2423,(R Z6558 u28 28),Z2423,Z2423⟩,⟨Z3503,(R (R Z7815 u52 52) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R (R Z5117 u84 84) u96 96),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1816,Z5759,Z1816,Z1816⟩,⟨Z2611,(R Z6859 u108 108),Z2611,Z2611⟩,Z3775⟩,⟨⟨(R u76 Z791 76),(R Z5359 u90 90),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u71 Z2021 71),Z5853,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2869,(R (R Z7143 u52 52) u116 116),Z2869,Z2869⟩,(R (R Z4147 u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4282 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z879,(R Z5379 u90 90),Z879,Z879⟩,⟨Z2064,(R Z5990 u28 28),Z2064,Z2064⟩,⟨(R u57 Z2939 57),(R (R Z7246 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4562,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5613 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2248,Z6314,Z2248,Z2248⟩,⟨Z3326,(R (R (R Z7683 u52 52) u108 108) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z431 65),(R Z4983 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1701 65),Z5698,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2452,(R (R Z6666 u52 52) u116 116),Z2452,Z2452⟩,Z3620⟩,⟨⟨(R u30 Z664 30),(R Z5149 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R Z1867 u116 116),Z5786,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6899 u52 52) u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4304 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z976,(R Z5395 u90 90),Z976,Z976⟩,⟨(R u57 Z2102 57),Z6066,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7294,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4614,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u91 Z1373 91),(R Z5630 u96 96),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2323,(R Z6386 u108 108),Z2323,Z2323⟩,⟨Z3380,(R (R Z7730 u52 52) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z5014,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1746,(R Z5716 u102 102),Z1746,Z1746⟩,⟨(R (R Z2503 u108 108) u128 128),Z6732,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3675⟩,⟨⟨(R u7 Z713 7),(R Z5184 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1922 u102 102),Z5805,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u126 (R u86 Z2807 86) 126),(R (R Z6990 u52 52) u116 116),(R u126 (R u86 Z2807 86) 126),(R u126 (R u86 Z2807 86) 126)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4436 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1105 86),(R Z5411 u90 90),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6134,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7450 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4671,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5649 u96 96),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u126 Z2386 126),(R Z6478 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3441,(R (R Z7785 u52 52) u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5078 u84 84) u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1790,(R Z5745 u102 102),Z1790,Z1790⟩,⟨Z2556,(R (R Z6791 u52 52) u116 116),Z2556,Z2556⟩,Z3735⟩,⟨⟨(R u71 Z749 71),(R (R Z5347 u90 90) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1992 7),Z5831,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2855,(R (R Z7051 u52 52) u116 116),Z2855,Z2855⟩,Z4086⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4465 u96 96),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1139 7),(R Z5596 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2210,(R Z6218 u108 108),Z2210,Z2210⟩,⟨Z3231,(R (R Z7566 u52 52) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z365 71),(R Z4940 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u91 Z1598 91),Z5671,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2432,Z6582,Z2432,Z2432⟩,⟨Z3515,(R Z7827 u108 108),Z3515,Z3515⟩⟩,⟨⟨Z626,(R (R Z5122 u84 84) u96 96),Z626,Z626⟩,⟨Z1820,Z5766,Z1820,Z1820⟩,⟨(R Z2634 u52 52),Z6866,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3782⟩,⟨⟨(R u76 Z802 76),(R (R Z5363 u90 90) u102 102),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z2030,Z5859,Z2030,Z2030⟩,⟨Z2875,(R Z7148 u108 108),Z2875,Z2875⟩,(R Z4163 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4263 u90 90) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R (R Z5368 u90 90) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2044,Z5868,Z2044,Z2044⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7158,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z182 76),Z4509,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u7 Z1148 7),(R (R Z5601 u96 96) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2233,Z6242,Z2233,Z2233⟩,⟨Z3256,(R (R Z7616 u52 52) u116 116),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z370 71),(R Z4945 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5679,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2438,Z6610,Z2438,Z2438⟩,⟨Z3545,(R Z7837 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u93 Z635 93),(R Z5128 u84 84),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1829,Z5775,Z1829,Z1829⟩,⟨Z2658,(R (R Z6876 u52 52) u116 116),Z2658,Z2658⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4290 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R Z5384 u90 90),Z917,Z917⟩,⟨(R Z2077 u102 102),Z6018,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u57 Z2947 57),(R (R Z7263 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z271 u22 22),Z4582,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1200,(R Z5618 u96 96),Z1200,Z1200⟩,⟨Z2259,(R Z6334 u108 108),Z2259,Z2259⟩,⟨Z3351,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R Z462 u12 12),(R Z4988 u96 96),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1715,Z5704,Z1715,Z1715⟩,⟨Z2463,Z6686,Z2463,Z2463⟩,Z3644⟩,⟨⟨Z685,(R Z5156 u84 84),Z685,Z685⟩,⟨Z1874,Z5792,Z1874,Z1874⟩,⟨Z2757,Z6925,Z2757,Z2757⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4310 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R Z5400 u90 90),Z1023,Z1023⟩,⟨(R u121 Z2121 121),(R Z6086 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3029 57),(R (R Z7358 u28 28) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4635,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1384 91),(R Z5636 u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2334,(R Z6410 u28 28),Z2334,Z2334⟩,⟨Z3388,(R (R Z7750 u28 28) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z520 76),Z5027,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1759 u102 102),(R Z5723 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z2512 57),(R Z6744 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3696⟩,⟨⟨(R u7 Z722 7),(R Z5189 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1937,Z5814,Z1937,Z1937⟩,⟨Z2826,(R (R (R Z6999 u28 28) u52 52) u116 116),Z2826,Z2826⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4443 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u86 Z1115 86),(R Z5416 u90 90),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R Z2183 u108 108),(R Z6154 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7481 u52 52) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4711,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5655 u102 102),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2402,(R Z6518 u108 108),Z2402,Z2402⟩,⟨Z3471,Z7798,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5083 u84 84) u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1797,(R Z5751 u102 102),Z1797,Z1797⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6841 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3756⟩,⟨⟨(R Z779 u12 12),(R (R Z5352 u90 90) u102 102),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u71 Z2007 71),Z5844,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2860,Z7068,Z2860,Z2860⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4271 u90 90) u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R (R Z5372 u90 90) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2050,Z5954,Z2050,Z2050⟩,⟨Z2914,(R Z7167 u108 108),Z2914,Z2914⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4527 u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5606 u96 96) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2239 u108 108),(R Z6278 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7627 u108 108),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4949 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1672 1),Z5686,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2443,Z6626,Z2443,Z2443⟩,⟨Z3564,(R (R (R Z7844 u52 52) u108 108) u116 116),Z3564,Z3564⟩⟩,⟨⟨Z647,(R (R Z5140 u84 84) u102 102),Z647,Z647⟩,⟨(R Z1839 u52 52),Z5779,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2662 u116 116),(R (R Z6883 u52 52) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4295 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z943 u27 27),(R Z5388 u90 90),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2081,Z6034,Z2081,Z2081⟩,⟨(R u121 Z2952 121),(R Z7283 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z295 u102 102),Z4587,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u86 Z1224 86),(R Z5622 u96 96),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2295,Z6350,Z2295,Z2295⟩,⟨Z3357,(R Z7714 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z473,Z4995,Z473,Z473⟩,⟨Z1726,(R Z5708 u102 102),Z1726,Z1726⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6710 u52 52) u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3651⟩,⟨⟨(R Z701 u94 94),(R Z5163 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1897,Z5797,Z1897,Z1897⟩,⟨(R Z2766 u125 125),Z6933,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4426 u96 96) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 (R u86 Z1054 86) 93),(R Z5404 u90 90),(R u93 (R u86 Z1054 86) 93),(R u93 (R u86 Z1054 86) 93)⟩,⟨(R u121 Z2128 121),Z6102,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3046 121),(R (R Z7390 u52 52) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4647,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R Z5641 u96 96),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R Z2344 u125 125),Z6430,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3415,(R (R Z7759 u28 28) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z526 76),Z5041,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1763 u102 102),(R Z5735 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2541 121),Z6761,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3712⟩,⟨⟨(R u71 Z736 71),(R (R Z5340 u90 90) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5818,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2836,(R Z7023 u108 108),Z2836,Z2836⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4451 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z5589 u96 96),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R Z2188 u108 108),Z6174,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7499 u52 52) u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4730,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1579 u27 27) u29 29),(R Z5662 u102 102),(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨Z2411,(R Z6546 u28 28),Z2411,Z2411⟩,⟨Z3498,(R (R Z7810 u52 52) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R (R Z5087 u84 84) u90 90),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1813,Z5755,Z1813,Z1813⟩,⟨(R Z2607 u116 116),(R (R Z6854 u52 52) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3760⟩,⟨⟨(R Z784 u12 12),(R Z5356 u90 90),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u71 Z2016 71),Z5850,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2865,(R (R Z7105 u52 52) u116 116),Z2865,Z2865⟩,(R (R Z4138 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4278 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R Z5376 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2055,Z5974,Z2055,Z2055⟩,⟨(R Z2928 u128 128),(R (R Z7186 u52 52) u116 116),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4548 u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5610 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2244,Z6302,Z2244,Z2244⟩,⟨Z3321,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4980 u96 96) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1695 65),Z5692,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2449,(R (R Z6646 u52 52) u116 116),Z2449,Z2449⟩,⟨Z3611,(R Z7850 u108 108),Z3611,Z3611⟩⟩,⟨⟨Z657,(R (R Z5146 u84 84) u102 102),Z657,Z657⟩,⟨Z1857,Z5783,Z1857,Z1857⟩,⟨Z2719,Z6894,Z2719,Z2719⟩,Z3826⟩⟩,⟨⟨⟨Z35,(R Z4299 u90 90),Z35,Z35⟩,⟨(R Z966 u84 84),(R Z5392 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2089 57),Z6050,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R Z7290 u52 52) u116 116),(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z4599,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u30 Z1305 30),(R Z5626 u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6374,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3375,(R (R Z7725 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z484,(R Z5011 u102 102),Z484,Z484⟩,⟨Z1736,(R Z5713 u102 102),Z1736,Z1736⟩,⟨Z2489,Z6726,Z2489,Z2489⟩,Z3665⟩,⟨⟨Z705,(R Z5174 u84 84),Z705,Z705⟩,⟨(R Z1919 u102 102),Z5802,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2771 u125 125),(R Z6972 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4432 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1064 93),(R Z5408 u90 90),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2140,Z6118,Z2140,Z2140⟩,⟨(R u121 Z3056 121),(R (R Z7421 u52 52) u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4663,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1487 93),(R Z5646 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 Z2377 126),Z6450,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3427,(R (R (R Z7766 u28 28) u52 52) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z573 76),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1787,(R Z5741 u102 102),Z1787,Z1787⟩,⟨(R u121 Z2548 121),Z6786,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3729⟩,⟨⟨(R u71 Z745 71),(R (R Z5344 u90 90) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1986 7),Z5824,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2852,(R (R (R Z7032 u52 52) u108 108) u116 116),Z2852,Z2852⟩,(R Z4071 u96 96)⟩⟩,⟨⟨⟨Z157,(R Z4462 u96 96),Z157,Z157⟩,⟨(R u7 Z1132 7),(R Z5593 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2198,Z6202,Z2198,Z2198⟩,⟨(R u126 Z3207 126),(R (R Z7559 u52 52) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4916 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u93 Z1594 93),Z5666,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2428,(R (R (R Z6562 u28 28) u52 52) u116 116),Z2428,Z2428⟩,⟨Z3505,(R (R Z7821 u52 52) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z599,(R (R Z5118 u84 84) u96 96),Z599,Z599⟩,⟨Z1817,Z5760,Z1817,Z1817⟩,⟨(R Z2612 u116 116),(R (R Z6861 u52 52) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3776⟩,⟨⟨(R u76 Z795 76),(R Z5360 u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u71 Z2022 71),Z5854,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2872,Z7145,Z2872,Z2872⟩,(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4283 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z885 u22 22),(R Z5380 u90 90),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2073,Z5998,Z2073,Z2073⟩,⟨(R u57 Z2940 57),(R Z7250 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z247,Z4567,Z247,Z247⟩,⟨Z1182,(R Z5614 u96 96),Z1182,Z1182⟩,⟨Z2250,Z6318,Z2250,Z2250⟩,⟨Z3328,(R (R Z7685 u52 52) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R Z436 u89 89),(R Z4984 u96 96),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u65 Z1703 65),Z5699,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2453,Z6670,Z2453,Z2453⟩,Z3633⟩,⟨⟨(R u30 Z669 30),(R Z5150 u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5787,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6915 u52 52) u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4305 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z982,(R Z5396 u90 90),Z982,Z982⟩,⟨(R u121 Z2112 121),Z6070,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3018,Z7300,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z317 7),Z4618,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1374 91),(R Z5631 u96 96),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2325,Z6390,Z2325,Z2325⟩,⟨Z3382,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R Z515 u12 12),Z5015,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1752,(R Z5717 u102 102),Z1752,Z1752⟩,⟨(R (R Z2505 u108 108) u128 128),Z6733,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3677⟩,⟨⟨(R u7 Z714 7),(R Z5185 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1923,Z5806,Z1923,Z1923⟩,⟨(R u126 Z2809 126),(R Z6995 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4437 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u86 Z1106 86),(R Z5412 u90 90),(R u86 Z1106 86),(R u86 Z1106 86)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6138,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 (R u91 Z3060 91) 121),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨Z334,Z4679,Z334,Z334⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5650 u96 96),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u126 Z2390 126),(R (R Z6486 u52 52) u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3443,(R (R Z7789 u52 52) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5079 u84 84) u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1791,(R Z5746 u102 102),Z1791,Z1791⟩,⟨Z2560,(R (R Z6804 u52 52) u116 116),Z2560,Z2560⟩,Z3737⟩,⟨⟨(R u71 Z751 71),(R (R Z5348 u90 90) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1993 7),Z5832,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2856,Z7054,Z2856,Z2856⟩,Z4093⟩⟩,⟨⟨⟨Z164,(R Z4466 u96 96),Z164,Z164⟩,⟨(R u7 Z1141 7),(R Z5597 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2212,Z6222,Z2212,Z2212⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7586 u52 52) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4941 u90 90) u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u30 Z1608 30),Z5672,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2433,(R Z6586 u108 108),Z2433,Z2433⟩,⟨Z3517,(R (R (R Z7828 u52 52) u108 108) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z5123 u84 84) u96 96),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1822,Z5768,Z1822,Z1822⟩,⟨(R Z2635 u52 52),(R (R Z6867 u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3784⟩,⟨⟨(R Z808 u96 96),(R (R Z5364 u90 90) u102 102),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z2033,Z5861,Z2033,Z2033⟩,⟨Z2876,Z7153,Z2876,Z2876⟩,(R Z4173 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4266 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z825 1),(R (R Z5369 u90 90) u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2045,Z5869,Z2045,Z2045⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7161 u52 52) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z185 76),Z4510,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u7 Z1149 7),(R (R Z5602 u96 96) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2236 u108 108),(R Z6254 u28 28),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3257,(R (R Z7621 u52 52) u116 116),Z3257,Z3257⟩⟩,⟨⟨Z386,(R Z4946 u90 90),Z386,Z386⟩,⟨Z1659,Z5680,Z1659,Z1659⟩,⟨Z2439,(R Z6614 u108 108),Z2439,Z2439⟩,⟨Z3546,(R (R (R Z7838 u52 52) u108 108) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u93 Z637 93),(R Z5132 u84 84),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1831,Z5776,Z1831,Z1831⟩,⟨Z2659,(R Z6878 u108 108),Z2659,Z2659⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4291 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z938 u27 27),(R Z5385 u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z2078 u102 102),(R (R Z6022 u52 52) u116 116),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7270 u52 52) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z272 u22 22),Z4584,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1203 u22 22),(R Z5619 u96 96),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R Z2264 u12 12),Z6338,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3352,(R (R Z7703 u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z464 u12 12),(R Z4989 u96 96),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1718,Z5705,Z1718,Z1718⟩,⟨Z2472,(R Z6690 u108 108),Z2472,Z2472⟩,Z3645⟩,⟨⟨Z687,(R Z5158 u84 84),Z687,Z687⟩,⟨Z1879,Z5793,Z1879,Z1879⟩,⟨Z2758,Z6926,Z2758,Z2758⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4311 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z5401 u90 90),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u121 Z2123 121),Z6090,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3030 57),(R Z7359 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4639,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1386 91),(R Z5637 u96 96),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2336,Z6414,Z2336,Z2336⟩,⟨Z3390,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z5034,(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R Z1760 u102 102),(R Z5724 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z2518 57),(R (R Z6746 u52 52) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3707⟩,⟨⟨(R u7 Z723 7),(R Z5190 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5815,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2827,(R (R Z7007 u52 52) u116 116),Z2827,Z2827⟩,(R Z3923 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4445 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u86 Z1121 86),(R Z5417 u90 90),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2185 u108 108),Z6158,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7483 u108 108),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4716,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1553,(R Z5657 u102 102),Z1553,Z1553⟩,⟨Z2404,(R (R Z6526 u52 52) u116 116),Z2404,Z2404⟩,⟨Z3472,(R Z7799 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5084 u84 84) u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1799,(R Z5752 u102 102),Z1799,Z1799⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6843 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3757⟩,⟨⟨(R Z780 u12 12),(R Z5353 u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u71 Z2010 71),Z5846,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2862,Z7069,Z2862,Z2862⟩,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4274 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R Z5373 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2052,Z5958,Z2052,Z2052⟩,⟨Z2920,(R (R (R Z7168 u52 52) u108 108) u116 116),Z2920,Z2920⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4531 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5607 u96 96) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2240 u108 108),(R (R Z6286 u52 52) u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R (R Z7628 u52 52) u108 108) u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4950 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1689 65),Z5687,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2444,Z6634,Z2444,Z2444⟩,⟨Z3568,(R (R Z7846 u52 52) u116 116),Z3568,Z3568⟩⟩,⟨⟨Z652,(R (R Z5142 u84 84) u102 102),Z652,Z652⟩,⟨Z1845,Z5780,Z1845,Z1845⟩,⟨(R Z2663 u116 116),Z6887,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4296 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z954 91),(R Z5389 u90 90),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z2082 u102 102),Z6038,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u121 Z2955 121),(R (R Z7285 u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4590,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5623 u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2310,(R Z6362 u28 28),Z2310,Z2310⟩,⟨Z3359,(R (R Z7716 u52 52) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z477 76),Z4997,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1729,(R Z5710 u102 102),Z1729,Z1729⟩,⟨(R (R Z2480 u46 46) u64 64),Z6713,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3656⟩,⟨⟨(R Z702 u94 94),(R Z5166 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1908,Z5799,Z1908,Z1908⟩,⟨(R Z2767 u125 125),Z6939,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4429 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u86 Z1056 86),(R Z5405 u90 90),(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨Z2131,Z6106,Z2131,Z2131⟩,⟨(R u121 Z3047 121),(R Z7392 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4649,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R Z5642 u96 96),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R Z2345 u125 125),(R Z6434 u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3422,(R (R (R Z7761 u28 28) u52 52) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u91 (R u76 Z529 76) 91),Z5045,(R u91 (R u76 Z529 76) 91),(R u91 (R u76 Z529 76) 91)⟩,⟨(R Z1764 u102 102),(R Z5736 u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 Z2542 121),(R (R Z6762 u52 52) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3713⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5341 u90 90) u96 96) u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1977,Z5819,Z1977,Z1977⟩,⟨Z2842,(R (R Z7025 u52 52) u116 116),Z2842,Z2842⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4455 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z5590 u96 96),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2189,Z6178,Z2189,Z2189⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R Z7520 u52 52) u116 116),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z4732,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5663,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨Z2413,(R Z6550 u28 28),Z2413,Z2413⟩,⟨Z3500,(R Z7812 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R (R Z5115 u84 84) u96 96),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1814,Z5757,Z1814,Z1814⟩,⟨(R Z2608 u116 116),Z6856,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3762⟩,⟨⟨(R u76 Z785 76),(R Z5357 u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u71 Z2018 71),Z5851,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2866,(R (R Z7126 u52 52) u116 116),Z2866,Z2866⟩,(R (R Z4139 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4279 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z859 u89 89),(R Z5377 u90 90),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z2061,Z5978,Z2061,Z2061⟩,⟨(R (R Z2929 u116 116) u128 128),Z7212,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4551 u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5611 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2245,Z6306,Z2245,Z2245⟩,⟨Z3323,(R (R Z7671 u52 52) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z424 65),(R Z4981 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1698 65),Z5695,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2450,Z6654,Z2450,Z2450⟩,⟨Z3613,(R (R (R Z7851 u52 52) u108 108) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u30 Z658 30),(R (R Z5147 u84 84) u102 102),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5784,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2735,Z6895,Z2735,Z2735⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4300 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z971,(R Z5393 u90 90),Z971,Z971⟩,⟨(R u57 Z2095 57),Z6058,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7292 u52 52) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4602,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5628 u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6378,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3376,(R Z7727 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R Z491 u90 90),Z5012,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1740,(R Z5714 u102 102),Z1740,Z1740⟩,⟨Z2495,(R Z6727 u108 108),Z2495,Z2495⟩,Z3671⟩,⟨⟨(R u7 Z707 7),(R Z5176 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1920 u102 102),Z5803,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u126 Z2800 126),(R Z6982 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4434 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1067 93),(R Z5409 u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2151,Z6122,Z2151,Z2151⟩,⟨(R u121 (R u91 Z3057 91) 121),(R (R Z7442 u52 52) u116 116),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4666,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z5647 u96 96),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R u126 Z2380 126),(R Z6454 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3428,(R (R (R Z7768 u28 28) u52 52) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5076 u84 84) u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1788,(R Z5743 u102 102),Z1788,Z1788⟩,⟨(R u121 Z2550 121),Z6788,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3732⟩,⟨⟨(R u71 Z746 71),(R (R Z5345 u90 90) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1987 7),Z5825,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2853,(R (R Z7034 u52 52) u116 116),Z2853,Z2853⟩,(R Z4079 u102 102)⟩⟩,⟨⟨⟨Z160,(R Z4463 u96 96),Z160,Z160⟩,⟨(R u7 Z1135 7),(R Z5594 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2204,Z6206,Z2204,Z2204⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7561 u108 108),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4917 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u93 Z1595 93),Z5667,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2429,(R Z6566 u28 28),Z2429,Z2429⟩,⟨Z3509,(R Z7823 u108 108),Z3509,Z3509⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z5120 u84 84) u96 96),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1818,Z5761,Z1818,Z1818⟩,⟨Z2613,Z6864,Z2613,Z2613⟩,Z3778⟩,⟨⟨(R u76 Z797 76),(R Z5361 u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u71 Z2023 71),Z5856,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2873,Z7146,Z2873,Z2873⟩,(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4286 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z897 86),(R Z5381 u90 90),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z2074,Z6002,Z2074,Z2074⟩,⟨(R u57 Z2941 57),(R Z7251 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z268 u22 22),Z4572,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1187,(R Z5615 u96 96),Z1187,Z1187⟩,⟨Z2253,Z6322,Z2253,Z2253⟩,⟨Z3335,(R Z7690 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z440,(R Z4985 u96 96),Z440,Z440⟩,⟨(R u65 Z1704 65),Z5701,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2454,(R Z6674 u108 108),Z2454,Z2454⟩,Z3635⟩,⟨⟨Z680,(R Z5151 u84 84),Z680,Z680⟩,⟨(R (R Z1869 u108 108) u116 116),Z5788,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6918,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4306 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5397 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 Z2115 121),Z6074,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3019 57),(R (R Z7305 u52 52) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4619,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 Z1375 91),(R Z5632 u96 96),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2326,(R (R Z6394 u52 52) u116 116),Z2326,Z2326⟩,⟨Z3384,(R (R Z7744 u28 28) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z5019,(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨Z1753,(R Z5718 u102 102),Z1753,Z1753⟩,⟨(R (R Z2506 u108 108) u128 128),Z6740,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,Z3689⟩,⟨⟨(R u7 Z716 7),(R Z5186 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1925,Z5808,Z1925,Z1925⟩,⟨(R u126 (R u86 Z2813 86) 126),(R Z6996 u28 28),(R u126 (R u86 Z2813 86) 126),(R u126 (R u86 Z2813 86) 126)⟩,Z3882⟩⟩,⟨⟨⟨Z87,(R Z4438 u96 96),Z87,Z87⟩,⟨(R u86 Z1108 86),(R Z5413 u90 90),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6142,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3071,(R (R Z7466 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z335 7),Z4683,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R Z5651 u96 96),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R u126 Z2393 126),Z6502,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3445,(R (R (R Z7792 u52 52) u108 108) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5080 u84 84) u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1793,(R Z5747 u102 102),Z1793,Z1793⟩,⟨Z2570,(R (R Z6816 u52 52) u116 116),Z2570,Z2570⟩,Z3738⟩,⟨⟨Z754,(R (R Z5349 u90 90) u96 96),Z754,Z754⟩,⟨(R u7 Z1995 7),Z5837,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2857,Z7055,Z2857,Z2857⟩,Z4094⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4467 u96 96),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u7 Z1143 7),(R (R Z5598 u96 96) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2213,(R (R Z6226 u52 52) u116 116),Z2213,Z2213⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7590 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4942 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u30 Z1609 30),Z5673,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2434,(R (R Z6594 u52 52) u116 116),Z2434,Z2434⟩,⟨Z3519,(R (R Z7830 u52 52) u116 116),Z3519,Z3519⟩⟩,⟨⟨Z629,(R (R Z5124 u84 84) u96 96),Z629,Z629⟩,⟨Z1823,Z5771,Z1823,Z1823⟩,⟨Z2652,(R (R Z6872 u52 52) u116 116),Z2652,Z2652⟩,Z3786⟩,⟨⟨Z811,(R (R Z5365 u90 90) u102 102),Z811,Z811⟩,⟨Z2038,Z5864,Z2038,Z2038⟩,⟨Z2877,(R Z7154 u108 108),Z2877,Z2877⟩,(R Z4182 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4267 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z827 1),(R (R Z5370 u90 90) u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2046,Z5871,Z2046,Z2046⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7163 u108 108),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z190 u84 84),Z4512,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1158 71),(R (R Z5604 u96 96) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2237 u108 108),Z6262,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7623 u108 108),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z387,(R Z4947 u90 90),Z387,Z387⟩,⟨(R u1 Z1663 1),Z5684,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2440,Z6618,Z2440,Z2440⟩,⟨Z3547,(R (R Z7840 u52 52) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u93 Z641 93),(R Z5136 u84 84),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1833,Z5777,Z1833,Z1833⟩,⟨(R Z2660 u116 116),(R (R (R Z6879 u52 52) u108 108) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4292 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z940,(R Z5386 u90 90),Z940,Z940⟩,⟨(R Z2079 u102 102),Z6026,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z2949 121),(R (R Z7276 u52 52) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u86 Z287 86),Z4585,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1205 u22 22),(R Z5620 u96 96),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2267 u12 12),(R (R Z6342 u52 52) u116 116),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3353,Z7705,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z467 76),(R Z4990 u96 96),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1723,Z5706,Z1723,Z1723⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R (R Z6694 u52 52) u108 108) u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3647⟩,⟨⟨Z689,(R Z5159 u84 84),Z689,Z689⟩,⟨Z1893,Z5794,Z1893,Z1893⟩,⟨Z2761,(R (R Z6930 u52 52) u116 116),Z2761,Z2761⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4422 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1049 u29 29),(R Z5402 u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 Z2125 121),(R (R Z6094 u52 52) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3032 57),(R (R (R Z7360 u28 28) u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4642,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1387 91),(R Z5639 u96 96),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2339,Z6418,Z2339,Z2339⟩,⟨Z3412,(R (R Z7755 u28 28) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z523 76),Z5036,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1761 u102 102),(R Z5728 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2535 121),Z6757,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3708⟩,⟨⟨(R u7 Z725 7),(R Z5191 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5816,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2830,(R (R Z7014 u52 52) u116 116),Z2830,Z2830⟩,Z3967⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4447 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u86 Z1123 86) u94 94),(R (R Z5587 u96 96) u102 102),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R Z2186 u108 108),(R (R Z6162 u52 52) u116 116),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z7484 u52 52) u108 108) u116 116),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4719,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1563,(R Z5659 u102 102),Z1563,Z1563⟩,⟨Z2407,(R Z6538 u28 28),Z2407,Z2407⟩,⟨Z3475,(R (R Z7801 u52 52) u116 116),Z3475,Z3475⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5085 u84 84) u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1805,Z5753,Z1805,Z1805⟩,⟨Z2596,(R (R Z6844 u28 28) u108 108),Z2596,Z2596⟩,Z3758⟩,⟨⟨(R Z781 u12 12),(R Z5354 u90 90),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u71 Z2012 71),Z5848,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2863,Z7075,Z2863,Z2863⟩,(R (R Z4126 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4275 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R Z5374 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2053,Z5962,Z2053,Z2053⟩,⟨(R (R Z2925 u116 116) u128 128),(R (R Z7170 u52 52) u116 116),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4539 u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5608 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2241,Z6294,Z2241,Z2241⟩,⟨(R Z3263 u125 125),(R (R Z7630 u52 52) u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4951 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1692 65),Z5688,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2446,(R Z6638 u108 108),Z2446,Z2446⟩,⟨Z3569,(R (R Z7848 u52 52) u116 116),Z3569,Z3569⟩⟩,⟨⟨Z653,(R (R Z5143 u84 84) u102 102),Z653,Z653⟩,⟨Z1848,Z5781,Z1848,Z1848⟩,⟨(R Z2664 u116 116),Z6888,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4297 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z958 91),(R Z5390 u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2083,Z6042,Z2083,Z2083⟩,⟨(R u121 Z2956 121),(R Z7287 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4592,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u30 Z1293 30),(R Z5624 u96 96),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6366,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3372,(R (R Z7721 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z479 76),Z5000,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1731,(R Z5711 u102 102),Z1731,Z1731⟩,⟨Z2482,Z6715,Z2482,Z2482⟩,Z3661⟩,⟨⟨(R Z703 u94 94),(R Z5167 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1911,Z5800,Z1911,Z1911⟩,⟨(R Z2769 u125 125),(R (R Z6944 u52 52) u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4430 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 (R u86 Z1058 86) 93),(R Z5406 u90 90),(R u93 (R u86 Z1058 86) 93),(R u93 (R u86 Z1058 86) 93)⟩,⟨Z2136,Z6110,Z2136,Z2136⟩,⟨(R u121 (R u91 Z3048 91) 121),(R (R (R Z7393 u52 52) u108 108) u116 116),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4651,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R Z5644 u96 96),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R Z2346 u125 125),Z6438,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3424,(R (R Z7763 u28 28) u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u91 Z535 91),Z5052,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1765,(R Z5737 u102 102),Z1765,Z1765⟩,⟨(R u121 Z2544 121),Z6764,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3716⟩,⟨⟨(R u71 Z740 71),(R (R Z5342 u90 90) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u7 Z1981 7),Z5820,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2848,(R (R Z7029 u52 52) u116 116),Z2848,Z2848⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4458 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u86 Z1128 86) u94 94),(R Z5591 u96 96),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z2194,Z6182,Z2194,Z2194⟩,⟨(R u126 Z3204 126),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4905 u84 84) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5664,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨Z2417,(R (R Z6554 u28 28) u108 108),Z2417,Z2417⟩,⟨Z3501,(R (R (R Z7813 u52 52) u108 108) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R (R (R Z5116 u84 84) u96 96) u102 102),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1815,Z5758,Z1815,Z1815⟩,⟨(R Z2610 u116 116),Z6858,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3763⟩,⟨⟨Z788,(R Z5358 u90 90),Z788,Z788⟩,⟨(R u71 Z2019 71),Z5852,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2868,(R (R (R Z7135 u28 28) u52 52) u116 116),Z2868,Z2868⟩,(R (R Z4145 u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4280 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R Z5378 u90 90),Z864,Z864⟩,⟨Z2062,Z5986,Z2062,Z2062⟩,⟨(R (R Z2930 u116 116) u128 128),(R (R Z7236 u52 52) u116 116),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4554,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5612 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2247,(R Z6310 u28 28),Z2247,Z2247⟩,⟨Z3324,(R (R Z7676 u52 52) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z428 65),(R Z4982 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1700 65),Z5696,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2451,Z6662,Z2451,Z2451⟩,Z3615⟩,⟨⟨Z663,(R Z5148 u84 84),Z663,Z663⟩,⟨(R Z1866 u108 108),Z5785,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6896,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4303 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z973,(R Z5394 u90 90),Z973,Z973⟩,⟨(R u57 Z2099 57),(R Z6062 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7293,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4607,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u91 Z1372 91),(R Z5629 u96 96),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2321 u61 61),Z6382,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3378,(R (R (R Z7728 u52 52) u108 108) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z493,Z5013,Z493,Z493⟩,⟨Z1741,(R Z5715 u102 102),Z1741,Z1741⟩,⟨(R (R Z2501 u108 108) u128 128),(R (R Z6729 u52 52) u116 116),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3672⟩,⟨⟨(R u7 Z710 7),(R Z5183 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1921 u102 102),Z5804,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u126 Z2803 126),Z6987,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4435 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1103 86),(R Z5410 u90 90),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6130 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3058 121),(R (R Z7449 u28 28) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4670,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z5648 u96 96),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R u126 Z2384 126),Z6462,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3430,(R (R Z7780 u52 52) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5077 u84 84) u90 90) u102 102),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1789,(R Z5744 u102 102),Z1789,Z1789⟩,⟨(R u121 Z2551 121),(R Z6789 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3733⟩,⟨⟨(R u71 Z748 71),(R (R Z5346 u90 90) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1990 7),Z5827,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2854,Z7050,Z2854,Z2854⟩,Z4083⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4464 u96 96),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1137 7),(R Z5595 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2207,Z6214,Z2207,Z2207⟩,⟨Z3211,(R (R Z7564 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4939 u90 90) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1597 91),Z5670,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2430,Z6570,Z2430,Z2430⟩,⟨Z3512,(R (R Z7825 u52 52) u116 116),Z3512,Z3512⟩⟩,⟨⟨Z621,(R (R Z5121 u84 84) u96 96),Z621,Z621⟩,⟨Z1819,Z5764,Z1819,Z1819⟩,⟨Z2632,(R Z6865 u108 108),Z2632,Z2632⟩,Z3780⟩,⟨⟨Z799,(R Z5362 u90 90),Z799,Z799⟩,⟨Z2024,Z5857,Z2024,Z2024⟩,⟨Z2874,Z7147,Z2874,Z2874⟩,(R Z4159 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4287 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z909 86),(R Z5382 u90 90),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨Z2075,Z6010,Z2075,Z2075⟩,⟨(R u57 Z2945 57),(R (R Z7253 u28 28) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z269,Z4575,Z269,Z269⟩,⟨Z1189,(R Z5616 u96 96),Z1189,Z1189⟩,⟨Z2254,Z6326,Z2254,Z2254⟩,⟨Z3337,(R Z7692 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z459,(R Z4986 u96 96),Z459,Z459⟩,⟨Z1706,Z5702,Z1706,Z1706⟩,⟨Z2459,Z6678,Z2459,Z2459⟩,Z3641⟩,⟨⟨Z682,(R Z5153 u84 84),Z682,Z682⟩,⟨(R (R Z1870 u108 108) u116 116),Z5790,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R Z2745 u61 61),Z6919,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4307 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5398 u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u121 Z2117 121),Z6078,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),Z7337,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4623,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 Z1376 91),(R Z5633 u96 96),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2330,Z6398,Z2330,Z2330⟩,⟨Z3385,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z5021,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1754,(R Z5719 u102 102),Z1754,Z1754⟩,⟨Z2507,Z6741,Z2507,Z2507⟩,Z3690⟩,⟨⟨(R u7 Z719 7),(R Z5187 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1928,Z5810,Z1928,Z1928⟩,⟨(R u126 (R u86 Z2816 86) 126),(R (R Z6997 u28 28) u108 108),(R u126 (R u86 Z2816 86) 126),(R u126 (R u86 Z2816 86) 126)⟩,Z3883⟩⟩,⟨⟨⟨Z88,(R Z4439 u96 96),Z88,Z88⟩,⟨(R u86 Z1112 86),(R Z5414 u90 90),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2171,Z6146,Z2171,Z2171⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7472 u52 52) u116 116),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4686,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5652 u96 96),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2396 u102 102),Z6506,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3469,(R (R Z7794 u52 52) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5081 u84 84) u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1794,(R Z5749 u102 102),Z1794,Z1794⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6837 u52 52) u116 116),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3739⟩,⟨⟨Z758,(R (R Z5350 u90 90) u96 96),Z758,Z758⟩,⟨(R u7 Z1996 7),Z5841,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2858,Z7061,Z2858,Z2858⟩,Z4107⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4478,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1145 7),(R (R Z5599 u96 96) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2226,Z6234,Z2226,Z2226⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7593 u28 28) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4943 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1614,Z5674,Z1614,Z1614⟩,⟨Z2435,Z6602,Z2435,Z2435⟩,⟨Z3521,(R (R Z7832 u52 52) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z5125 u84 84) u96 96),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1825,Z5772,Z1825,Z1825⟩,⟨Z2655,(R Z6874 u108 108),Z2655,Z2655⟩,Z3787⟩,⟨⟨(R u1 Z814 1),(R (R Z5366 u90 90) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2041,Z5865,Z2041,Z2041⟩,⟨Z2878,Z7155,Z2878,Z2878⟩,(R Z4185 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30656 ok30656)
