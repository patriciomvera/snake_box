import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s37575 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 7453367402570055188518) (lf 57349)) (node (lf 30239724216359) (lf 981884780365135912) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455614661) (lf 7822320312737077985344) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369789603) (lf 7674638242969750470664) (lf 15369789603) (lf 15369789603))) (node (node (lf 106507) (lf 3375485) (lf 936856482015215684) (lf 106507)) (node (lf 11745452199) (lf 1117019159478976552) (lf 11745452199) (lf 11745452199)) (node (lf 8117504253868195217548) (lf 8265105225299742343240) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726117) (lf 6272640659568023879692) (lf 15906726117) (lf 15906726117))) (node (node (lf 1204243) (lf 864793392365174842) (lf 1204243) (lf 1204243)) (node (lf 1581241) (lf 9150620983040286703660) (lf 1581241) (lf 1581241)) (node (lf 14295916691) (lf 9150566961834990714964) (lf 14295916691) (lf 14295916691)) (node (lf 16712130775) (lf 7674539171474529533974) (lf 16712130775) (lf 16712130775))) (node (node (lf 981886983751221386) (lf 1026937272333533268) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1613893) (lf 8855446061760190873654) (lf 1613893) (lf 1613893)) (node (lf 999920078253867162) (lf 909811794976522266) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3375389) (lf 7674638252865355120666) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597573) (lf 3440987) (lf 1044942877098541098) (lf 1597573)) (node (lf 162730942472230) (lf 954868679756480552) (lf 162730942472230) (lf 162730942472230)) (node (lf 1663051) (lf 8043735284817523802176) (lf 1663051) (lf 1663051)) (node (lf 15906676933) (lf 1044943974328483848) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046280383705464964) (lf 123154362794024) (lf 127556905713738) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 8043618180232095678508) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448523) (lf 8486529204579442917448) (lf 14027448523) (lf 14027448523)) (node (lf 13503521126143398363182) (lf 127555697999884) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5704425477) (lf 900825487650652224) (lf 5704425477) (lf 5704425477)) (node (lf 4362575931) (lf 7896071254737473241142) (lf 4362575931) (lf 4362575931)) (node (lf 990909030104334484) (lf 8634058128869695373398) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1007675) (lf 765694407407386646) (lf 1007675) (lf 1007675))) (node (node (lf 1302559) (lf 1053959969877868630) (lf 1302559) (lf 1302559)) (node (lf 112713432342661) (lf 8043645209526441345082) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832853205) (lf 999895882152001584) (lf 14832853205) (lf 14832853205)) (node (lf 3457321) (lf 909811794506760218) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630618117) (lf 3408231) (lf 891809490625151024) (lf 4630618117)) (node (lf 129205167022243) (lf 1117002666804314152) (lf 129205167022243) (lf 129205167022243)) (node (lf 129206509461699) (lf 8855419045659984740416) (lf 129206509461699) (lf 129206509461699)) (node (lf 1108013067185963174) (lf 7305577262904345001996) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1302667) (lf 963864887586111532) (lf 1302667) (lf 1302667)) (node (lf 1466515) (lf 9150449846254446313516) (lf 1466515) (lf 1466515)) (node (lf 101553901283135817486237712) (lf 9150539935839179931724) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974965) (lf 7231817312605183361044) (lf 974965) (lf 974965))) (node (node (lf 10671546515) (lf 981894675969933319) (lf 10671546515) (lf 10671546515)) (node (lf 1532079) (lf 9150485880549023481910) (lf 1532079) (lf 1532079)) (node (lf 999917328870719638) (lf 8634103167064992415834) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3350935) (lf 882787997719232534) (lf 3350935) (lf 3350935))) (node (node (lf 1826975) (lf 1053965467436007520) (lf 1826975) (lf 1826975)) (node (lf 47834057990211) (lf 9150485882748046737466) (lf 47834057990211) (lf 47834057990211)) (node (lf 15101321423) (lf 5903624711100845686792) (lf 15101321423) (lf 15101321423)) (node (lf 3309873) (lf 7305793446681575456800) (lf 3309873) (lf 3309873)))) (node (node (node (lf 581639) (lf 3482023) (lf 999910180299456586) (lf 581639)) (node (lf 15906218155) (lf 1026938369496236072) (lf 15906218155) (lf 15906218155)) (node (lf 114912724082885) (lf 8043699260418551283784) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117020816129425608) (lf 6272586616372495335436) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 3288473609) (lf 963870384875814966) (lf 3288473609) (lf 3288473609)) (node (lf 12416639143) (lf 8634031084182186917932) (lf 12416639143) (lf 12416639143)) (node (lf 123709085524113) (lf 8634103159368411021388) (lf 123709085524113) (lf 123709085524113)) (node (lf 1859795) (lf 891813891221798932) (lf 1859795) (lf 1859795))) (node (node (lf 87970997764232) (lf 954875280517398604) (lf 87970997764232) (lf 87970997764232)) (node (lf 106115221553312) (lf 9150539923744552026166) (lf 106115221553312) (lf 106115221553312)) (node (lf 1794139) (lf 9150639028225121796196) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 8191075029336124031002) (lf 3162383) (lf 3162383))) (node (node (lf 1400995) (lf 1117021359777448042) (lf 1400995) (lf 1400995)) (node (lf 7896134315035445444742) (lf 8412697184591615311930) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123710025212113) (lf 7305604282303086018568) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522881) (lf 828755801064947750) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548869) (lf 3178833) (lf 1044943976341749798) (lf 548869)) (node (lf 88858040197222780681601030) (lf 1053942375476805672) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912455614601) (lf 8412616123096857378880) (lf 114912455614601) (lf 114912455614601)) (node (lf 15772442819) (lf 909828288926007304) (lf 15772442819) (lf 15772442819))) (node (node (lf 1155211) (lf 3473789) (lf 8191264204709729747014) (lf 1155211)) (node (lf 35737416605737) (lf 6863008545114027376684) (lf 35737416605737) (lf 35737416605737)) (node (lf 8707854109071898083468) (lf 9150548940839411433544) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177933) (lf 8191102043237306908684) (lf 16175177933) (lf 16175177933))) (node (node (lf 10134659219) (lf 954865384644313146) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 7084387493895012302902) (lf 1531963) (lf 1531963)) (node (lf 14698569923) (lf 8855446078252865290324) (lf 14698569923) (lf 14698569923)) (node (lf 2023607) (lf 7231844335302459260950) (lf 2023607) (lf 2023607))) (node (node (lf 6241394715) (lf 1053958870366240852) (lf 6241394715) (lf 6241394715)) (node (lf 55531042054213) (lf 8855464076158700388406) (lf 55531042054213) (lf 55531042054213)) (node (lf 1810525) (lf 909815093914058784) (lf 1810525) (lf 1810525)) (node (lf 3490077) (lf 127555698114586) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3277151) (lf 8191264189316566958122) (lf 1204363)) (node (lf 32438613270563) (lf 1035933474257109032) (lf 32438613270563) (lf 32438613270563)) (node (lf 58829979607107) (lf 8634031095177303195712) (lf 58829979607107) (lf 58829979607107)) (node (lf 65428391780423) (lf 909801898902110216) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 385041) (lf 131950724382760) (lf 385041) (lf 385041)) (node (lf 864788446912544912) (lf 8855274919476792344620) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14966972619) (lf 8634112164368642523208) (lf 14966972619) (lf 14966972619)) (node (lf 202317723713616) (lf 7674737324360576057356) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14295408787) (lf 981890281211904064) (lf 14295408787) (lf 14295408787)) (node (lf 532541) (lf 8486367065097252634678) (lf 532541) (lf 532541)) (node (lf 6376054855) (lf 8634085150467459645526) (lf 6376054855) (lf 6376054855)) (node (lf 1711434936395464764) (lf 7674638250666331865110) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 2080595991) (lf 1008926172627337306) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 8633941019886220738618) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832804045) (lf 111063023394890) (lf 14832804045) (lf 14832804045)) (node (lf 3244331) (lf 7453232291282698944544) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122437) (lf 3359083) (lf 1044949474571059248) (lf 1122437)) (node (lf 8633913990596238000266) (lf 1053954470104891432) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634004080183119200394) (lf 8634085138372831739968) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1108012517094375590) (lf 1044916486805815308) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433735) (lf 1035922479140667403) (lf 1433735) (lf 1433735)) (node (lf 12550824099) (lf 8043681230626878980140) (lf 12550824099) (lf 12550824099)) (node (lf 123709085573325) (lf 9150548943038434689100) (lf 123709085573325) (lf 123709085573325)) (node (lf 974947) (lf 6493974571253223391252) (lf 974947) (lf 974947))) (node (node (lf 118209782145171) (lf 1008916274136809483) (lf 118209782145171) (lf 118209782145171)) (node (lf 864793395251757214) (lf 8265060179407863906358) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 9076798001593970114710) (lf 8855491117547673960538) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3383707) (lf 7674755344256643710998) (lf 3383707) (lf 3383707))) (node (node (lf 12953329823) (lf 1035953265466703883) (lf 12953329823) (lf 12953329823)) (node (lf 98531217821732469624815622) (lf 8043735281518988918842) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 14967070927) (lf 7453151213295266594824) (lf 14967070927) (lf 14967070927)) (node (lf 3522871) (lf 1044942876427452448) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1630343) (lf 3424627) (lf 114361558220880) (lf 1630343)) (node (lf 15906218125) (lf 1026940568519524392) (lf 15906218125) (lf 15906218125)) (node (lf 130305886871749) (lf 8633995070778330677320) (lf 130305886871749) (lf 130305886871749)) (node (lf 61030076604459) (lf 7453178237092054122508) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5436219409) (lf 1008906381149601846) (lf 5436219409) (lf 5436219409)) (node (lf 12282388631) (lf 8265105209906579554348) (lf 12282388631) (lf 12282388631)) (node (lf 8265082710607389065360) (lf 9150639015030982262860) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 991349) (lf 7453367392674450538516) (lf 991349) (lf 991349))) (node (node (lf 101165808386184) (lf 1026932874287022156) (lf 101165808386184) (lf 101165808386184)) (node (lf 5033746499) (lf 8486466144289054965814) (lf 5033746499) (lf 5033746499)) (node (lf 104576584825608357357961242) (lf 9150666053121420951658) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293455) (lf 7453232287984164061210) (lf 3293455) (lf 3293455))) (node (node (lf 12013854883) (lf 864785690750451752) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489704943750) (lf 9150566947541339553850) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123709958095056) (lf 7305631303900850290696) (lf 123709958095056) (lf 123709958095056)) (node (lf 3342661) (lf 828759099599880230) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286739) (lf 3342673) (lf 828759099868315690) (lf 286739)) (node (lf 127005875298467) (lf 954865381221548072) (lf 127005875298467) (lf 127005875298467)) (node (lf 128106595131529) (lf 9150485886046581620800) (lf 128106595131529) (lf 128106595131529)) (node (lf 1603345245797105732) (lf 7305793433487435923464) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 1155085) (lf 100064886702087) (lf 1044949476047454278) (lf 1155085)) (node (lf 62126769446953) (lf 7896026213243641315372) (lf 62126769446953) (lf 62126769446953)) (node (lf 6376005711) (lf 8634058121173113978952) (lf 6376005711) (lf 6376005711)) (node (lf 15906480301) (lf 7453250294686092181516) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 1008908580441292858) (lf 10403111059) (lf 10403111059)) (node (lf 11585104750433446281258) (lf 8043618185729653817398) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 5704933445) (lf 8634112170965712289876) (lf 5704933445) (lf 5704933445)) (node (lf 2039929) (lf 8191075027137100775446) (lf 2039929) (lf 2039929))) (node (node (lf 4093861901) (lf 981902375571374166) (lf 4093861901) (lf 4093861901)) (node (lf 112713432342723) (lf 9150620988537844842550) (lf 112713432342723) (lf 112713432342723)) (node (lf 761947) (lf 127554489901094) (lf 761947) (lf 761947)) (node (lf 3162407) (lf 882790196742488090) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3514795) (lf 936849889374634032) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 954873077803057192) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385788735498) (lf 8265105220901695832128) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 128108608643271) (lf 5534689831825006821388) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 647199) (lf 819749699509993516) (lf 647199) (lf 647199)) (node (lf 1080969475564863632) (lf 7822284272944942678060) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 44535523156041) (lf 9150639012831959007304) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057856689) (lf 1044946173620207628) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14295408773) (lf 1035933474257109003) (lf 14295408773) (lf 14295408773)) (node (lf 1581243) (lf 7527172402059630149686) (lf 1581243) (lf 1581243)) (node (lf 122609976631495) (lf 9150611998930776129622) (lf 122609976631495) (lf 122609976631495)) (node (lf 2015454) (lf 909828289865531414) (lf 2015454) (lf 2015454))) (node (node (lf 10805829783) (lf 1053962168901124186) (lf 10805829783) (lf 10805829783)) (node (lf 7822338331541218279556) (lf 7822320309438543102010) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 12913153249393756520526) (lf 5682227753418909384712) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3375405) (lf 7231916398394055458848) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221601413) (lf 3506539) (lf 909834889216999492) (lf 13221601413)) (node (lf 26941055131661) (lf 981901273039798312) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 9150611986836148224064) (lf 1679437) (lf 1679437)) (node (lf 132506789404873) (lf 6493929530858903093260) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1695919) (lf 837769595577647158) (lf 1695919) (lf 1695919)) (node (lf 1466517) (lf 9150485875051465343020) (lf 1466517) (lf 1466517)) (node (lf 132506252353743) (lf 8634058123372137234508) (lf 132506252353743) (lf 132506252353743)) (node (lf 1007699) (lf 7453205263087864905748) (lf 1007699) (lf 1007699))) (node (node (lf 12416376981) (lf 1035937874518523976) (lf 12416376981) (lf 12416376981)) (node (lf 175926223011872) (lf 9150503894947532996662) (lf 175926223011872) (lf 175926223011872)) (node (lf 6510272585) (lf 8634103170363527299168) (lf 6510272585) (lf 6510272585)) (node (lf 3260681) (lf 999881588031078422) (lf 3260681) (lf 3260681))) (node (node (lf 15101075617) (lf 1117018061242564708) (lf 15101075617) (lf 15101075617)) (node (lf 118210990497987) (lf 9150539925943575281722) (lf 118210990497987) (lf 118210990497987)) (node (lf 8265145767599913156766) (lf 666607519023661064) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3473723) (lf 891800694532128800) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9740205138888510980100) (lf 3375481) (lf 7674737355146901635140) (lf 9740205138888510980100)) (node (lf 3288719399) (lf 1026943867054456872) (lf 3288719399) (lf 3288719399)) (node (lf 121510062301381) (lf 8043735289215570313288) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307900137643) (lf 6493974566855176880140) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14026940557) (lf 1035927978913873974) (lf 14026940557) (lf 14026940557)) (node (lf 16577388695) (lf 8634058105779951190060) (lf 16577388695) (lf 16577388695)) (node (lf 8855446076609772716176) (lf 8412679184486756958292) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8121147495) (lf 8191246162823429537812) (lf 8121147495) (lf 8121147495))) (node (node (lf 6107389979) (lf 1117004866834595916) (lf 6107389979) (lf 6107389979)) (node (lf 14161584323) (lf 8265123229802647207990) (lf 14161584323) (lf 14161584323)) (node (lf 122610379350219) (lf 792710508083281932) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162391) (lf 828755800259641370) (lf 3162391) (lf 3162391))) (node (node (lf 1417379) (lf 1008900880973791272) (lf 1417379) (lf 1417379)) (node (lf 40136939708425) (lf 8855446063959214129210) (lf 40136939708425) (lf 40136939708425)) (node (lf 123709823778976) (lf 7231871349203642138632) (lf 123709823778976) (lf 123709823778976)) (node (lf 3260743) (lf 792724801264680998) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1106053) (lf 3490133) (lf 909828291207708714) (lf 1106053)) (node (lf 1035927981061849222) (lf 1053944574500093992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560226109437932765320) (lf 8412634137495366893632) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15369789637) (lf 1044942874816839688) (lf 15369789637) (lf 15369789637))) (node (node (lf 81000834017446539126980612) (lf 116557292929064) (lf 8191291228506517274698) (lf 81000834017446539126980612)) (node (lf 91882494649641645491159056) (lf 9150404810258172526636) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 7449731147) (lf 8486511190180933402696) (lf 7449731147) (lf 7449731147)) (node (lf 62129856897103) (lf 1044931879968833548) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14161240211) (lf 1053944576715079738) (lf 14161240211) (lf 14161240211)) (node (lf 12550824107) (lf 9150422830154240180278) (lf 12550824107) (lf 12550824107)) (node (lf 121510330671253) (lf 9150666041026793046100) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712122552) (lf 7305658333195195957270) (lf 16712122552) (lf 16712122552))) (node (node (lf 4093812749) (lf 1008923973604081750) (lf 4093812749) (lf 4093812749)) (node (lf 125907840311491) (lf 7379562422871689527354) (lf 125907840311491) (lf 125907840311491)) (node (lf 6241820749) (lf 882802292242808880) (lf 6241820749) (lf 6241820749)) (node (lf 3309863) (lf 891797395997245466) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3457381) (lf 1044942877501194288) (lf 872488965)) (node (lf 129204227498147) (lf 1026930672914726952) (lf 129204227498147) (lf 129204227498147)) (node (lf 120410282221763) (lf 9150548936441364922432) (lf 120410282221763) (lf 120410282221763)) (node (lf 128108608413863) (lf 6272559594774731063308) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187975) (lf 900814492802809900) (lf 1187975) (lf 1187975)) (node (lf 3959840787) (lf 8412580083304722071596) (lf 3959840787) (lf 3959840787)) (node (lf 62128917192781) (lf 8412670172889455689804) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506990739632) (lf 7305586274501646270484) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 10256777031044682629126) (lf 918844284475113544) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1581231) (lf 8265042165009354391606) (lf 1581231) (lf 1581231)) (node (lf 122609976533143) (lf 8486511200076538052698) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227907) (lf 7305793441184017317910) (lf 3227907) (lf 3227907))) (node (node (lf 1302683) (lf 1026943869671735392) (lf 1302683) (lf 1302683)) (node (lf 8412670172896167501956) (lf 8412616119798322495546) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 123710025195735) (lf 7674476113383164837896) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522861) (lf 792721502729797664) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1105927) (lf 3342703) (lf 936857586492899398) (lf 1105927)) (node (lf 1351112876580225036) (lf 1080980466318344232) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 44535388872717) (lf 9150639008433912496192) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803273) (lf 7674521151578461880332) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 2214731789) (lf 918834388602028086) (lf 2214731789) (lf 2214731789)) (node (lf 1396180759362289702) (lf 8043735273822407524396) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 132506252353741) (lf 8486511192379956658252) (lf 132506252353741) (lf 132506252353741)) (node (lf 111830139851395718072385586) (lf 7453250299084138692628) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805747849) (lf 1080973870792310856) (lf 10805747849) (lf 10805747849)) (node (lf 12953526449) (lf 8412670160794827784246) (lf 12953526449) (lf 12953526449)) (node (lf 8120967253) (lf 9150666047623862812768) (lf 8120967253) (lf 8120967253)) (node (lf 3195149) (lf 7231844337501482516506) (lf 3195149) (lf 3195149))) (node (node (lf 2886000675) (lf 1080990363735162982) (lf 2886000675) (lf 2886000675)) (node (lf 127008023060679) (lf 8486466146488078221370) (lf 127008023060679) (lf 127008023060679)) (node (lf 53332689952801) (lf 7453160220494521352200) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375425) (lf 909815093041643552) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13490004101) (lf 3473785) (lf 7674755369545411149892) (lf 13490004101)) (node (lf 7449468967) (lf 1117015860944044072) (lf 7449468967) (lf 7449468967)) (node (lf 130306155323533) (lf 8634031099575349706824) (lf 130306155323533) (lf 130306155323533)) (node (lf 129758144315562) (lf 7453205258689818394636) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 11879587985) (lf 1080963975187660854) (lf 11879587985) (lf 11879587985)) (node (lf 16711622839) (lf 9150593961442522431532) (lf 16711622839) (lf 16711622839)) (node (lf 6107619411) (lf 8265123246295321624660) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 1044946174157078548) (lf 7986798647) (lf 7986798647))) (node (node (lf 120409073868947) (lf 981901276059746388) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235342531) (lf 9150566945342316298294) (lf 15235342531) (lf 15235342531)) (node (lf 122610245066907) (lf 792716006044074006) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 1044928582373425178) (lf 3293463) (lf 3293463))) (node (node (lf 1876141) (lf 900819985864507432) (lf 1876141) (lf 1876141)) (node (lf 5436416069) (lf 8855491099955487916090) (lf 5436416069) (lf 5436416069)) (node (lf 7181492323) (lf 7305676339897124077576) (lf 7181492323) (lf 7181492323)) (node (lf 3244363) (lf 936849888703545382) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 90117) (lf 3457357) (lf 7674728331454972461094) (lf 90117)) (node (lf 56628003282983) (lf 1008906378532012072) (lf 56628003282983) (lf 56628003282983)) (node (lf 128106595147973) (lf 7896107289032050409536) (lf 128106595147973) (lf 128106595147973)) (node (lf 15772475619) (lf 1044931879700398088) (lf 15772475619) (lf 15772475619))) (node (node (lf 221195) (lf 3391869) (lf 1044957172494745668) (lf 221195)) (node (lf 1433771) (lf 1080992560946429992) (lf 1433771) (lf 1433771)) (node (lf 8707800064226900869260) (lf 8412679177889687191624) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726093) (lf 6494001588452941152268) (lf 15906726093) (lf 15906726093))) (node (node (lf 1543675923) (lf 900822189115768890) (lf 1543675923) (lf 1543675923)) (node (lf 16711688377) (lf 8855491092258906521644) (lf 16711688377) (lf 16711688377)) (node (lf 14698602707) (lf 8412724220483030745172) (lf 14698602707) (lf 14698602707)) (node (lf 16712130743) (lf 1044919786011836438) (lf 16712130743) (lf 16712130743))) (node (node (lf 8043618172539877081226) (lf 1026937272601968724) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 46734412128323) (lf 9150593966940080570422) (lf 46734412128323) (lf 46734412128323)) (node (lf 999920078253801626) (lf 909811795379175450) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3391773) (lf 1044931880908357658) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204359) (lf 3473755) (lf 7674737340853250474026) (lf 1204359)) (node (lf 162730472685576) (lf 963875879145439272) (lf 162730472685576) (lf 162730472685576)) (node (lf 50033081294923) (lf 8265096213702441074752) (lf 50033081294923) (lf 50033081294923)) (node (lf 1062977070778040516) (lf 7674755336560062316552) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 918828891648401546) (lf 126450682626059) (lf 999913473868283984) (lf 918828891648401546)) (node (lf 132504104607917) (lf 8412553061706957799468) (lf 132504104607917) (lf 132504104607917)) (node (lf 14027448519) (lf 8634103157169387765832) (lf 14027448519) (lf 14027448519)) (node (lf 13503516619794991923246) (lf 7305793435686459179020) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1243039678052057092) (lf 918839886428602432) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4094124077) (lf 8043645207327418089526) (lf 4094124077) (lf 4094124077)) (node (lf 120960574849172) (lf 8855419057754612645974) (lf 120960574849172) (lf 120960574849172)) (node (lf 1007709) (lf 828759098526138390) (lf 1007709) (lf 1007709))) (node (node (lf 2214846491) (lf 1080981567373705302) (lf 2214846491) (lf 2214846491)) (node (lf 125908377215173) (lf 8265006138411358617658) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832853197) (lf 127555160940592) (lf 14832853197) (lf 14832853197)) (node (lf 3522857) (lf 8191291202118238208026) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4630683653) (lf 3424615) (lf 7674755358550294872112) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 954875276826345512) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129207314800843) (lf 9150566950839874437184) (lf 129207314800843) (lf 129207314800843)) (node (lf 1044962122311188646) (lf 7453151215494289850380) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1433739) (lf 981879286095626284) (lf 1433739) (lf 1433739)) (node (lf 12550856883) (lf 7527172396562072010796) (lf 12550856883) (lf 12550856883)) (node (lf 101553901350691461298487312) (lf 8043744298613848326220) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 958563) (lf 7305604288900155785236) (lf 958563) (lf 958563))) (node (node (lf 12282159251) (lf 981894675969933323) (lf 12282159251) (lf 12282159251)) (node (lf 1532063) (lf 7822338321638029361206) (lf 1532063) (lf 1532063)) (node (lf 1108007568553951382) (lf 9150612001129799385178) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3449251) (lf 7453376400973216923670) (lf 3449251) (lf 3449251))) (node (node (lf 1318945) (lf 1080987064931844192) (lf 1318945) (lf 1318945)) (node (lf 56630687948871) (lf 8043699252721969889338) (lf 56630687948871) (lf 56630687948871)) (node (lf 15101321375) (lf 6124985639985762959368) (lf 15101321375) (lf 15101321375)) (node (lf 3359031) (lf 7453367399271520305184) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122439) (lf 3539313) (lf 127556906319946) (lf 1122439)) (node (lf 11879686285) (lf 1080981565829988392) (lf 11879686285) (lf 11879686285)) (node (lf 121510062301387) (lf 8265060189303468556360) (lf 121510062301387) (lf 121510062301387)) (node (lf 1117024664621465800) (lf 828747003226963980) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 5435957257) (lf 963870385144250422) (lf 5435957257) (lf 5435957257)) (node (lf 12416639127) (lf 8855392013067104190508) (lf 12416639127) (lf 12416639127)) (node (lf 132505178546321) (lf 9150611993433217990732) (lf 132505178546321) (lf 132505178546321)) (node (lf 1859763) (lf 909828289731313684) (lf 1859763) (lf 1859763))) (node (node (lf 101165808402580) (lf 981896878281670732) (lf 101165808402580) (lf 101165808402580)) (node (lf 1597507) (lf 8043744286519220420662) (lf 1597507) (lf 1597507)) (node (lf 52232909840411) (lf 9150666049822886068324) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 720660610156855322) (lf 3211535) (lf 3211535))) (node (node (lf 1466531) (lf 1117024658043895920) (lf 1466531) (lf 1466531)) (node (lf 8486430125394151096454) (lf 8486484160886587736122) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123710025212065) (lf 7453178234893030866952) (lf 123710025212065) (lf 123710025212065)) (node (lf 3547567) (lf 7231889380094826070054) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3211601) (lf 1044946175365038118) (lf 155659)) (node (lf 88859811084653856798556166) (lf 1116992771199516712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595147913) (lf 8486403099391829803072) (lf 128106595147913) (lf 128106595147913)) (node (lf 15772442787) (lf 936849886690279432) (lf 15772442787) (lf 15772442787))) (node (node (lf 1269899) (lf 3506557) (lf 1044946177512521798) (lf 1269899)) (node (lf 26941055115281) (lf 7084369473998944649260) (lf 26941055115281) (lf 26941055115281)) (node (lf 1695823) (lf 8265123239698251857992) (lf 1695823) (lf 1695823)) (node (lf 16175177901) (lf 1044926382410612748) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403094675) (lf 954865384912748602) (lf 10403094675) (lf 10403094675)) (node (lf 33539064487963) (lf 7379535399074901999670) (lf 33539064487963) (lf 33539064487963)) (node (lf 14698569875) (lf 9150593983432754987092) (lf 14698569875) (lf 14698569875)) (node (lf 16577781975) (lf 7305631311597431685142) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111373) (lf 1080980467862077524) (lf 1812111373) (lf 1812111373)) (node (lf 55531042086981) (lf 9150611981338590085174) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510321755) (lf 127554087198752) (lf 6510321755) (lf 6510321755)) (node (lf 3522845) (lf 7305793443383040573466) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3318163) (lf 909820590599782442) (lf 1335435)) (node (lf 58827831877675) (lf 1053947873035026472) (lf 58827831877675) (lf 58827831877675)) (node (lf 99739700883462732043010058) (lf 8855392024062220468288) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61029808136231) (lf 8191291192222633558024) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647185) (lf 136348502523944) (lf 647185) (lf 647185)) (node (lf 1080969475564880044) (lf 9150422824656682041388) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14966972615) (lf 8855473093253559795784) (lf 14966972615) (lf 14966972615)) (node (lf 202317723713584) (lf 1044943974596919308) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1220741) (lf 1008911878707740736) (lf 1220741) (lf 1220741)) (node (lf 499757) (lf 8633941017687197483062) (lf 499757) (lf 499757)) (node (lf 6376054807) (lf 8855446079352376918102) (lf 6376054807) (lf 6376054807)) (node (lf 1941725) (lf 8191147084731138834454) (lf 1941725) (lf 1941725))) (node (node (lf 6375596059) (lf 1026940570868416602) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289221) (lf 8855301948771138011194) (lf 117111747289221) (lf 117111747289221)) (node (lf 1008927827197329612) (lf 111063023444042) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3260715) (lf 1044926383752790048) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221568645) (lf 3391851) (lf 936845486898937904) (lf 13221568645)) (node (lf 8633913991695749628042) (lf 1080976068271767592) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058124478226456714) (lf 9150593972437638709312) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132506789404901) (lf 666609718046916620) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1695879) (lf 1116987274648551468) (lf 1695879) (lf 1695879)) (node (lf 12550824083) (lf 8265042159511796252716) (lf 12550824083) (lf 12550824083)) (node (lf 132505178595533) (lf 8265123241897275113548) (lf 132505178595533) (lf 132505178595533)) (node (lf 974931) (lf 828750302298767380) (lf 974931) (lf 974931))) (node (node (lf 7896026205551422750854) (lf 1008916277022687304) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1581121) (lf 8412634131997808754742) (lf 1581121) (lf 1581121)) (node (lf 6510272597) (lf 9150639022727563657306) (lf 6510272597) (lf 6510272597)) (node (lf 3178761) (lf 909809595483504662) (lf 3178761) (lf 3178761))) (node (node (lf 15100813471) (lf 1035953267949748324) (lf 15100813471) (lf 15100813471)) (node (lf 98531217821735768226848774) (lf 8265096210403906191418) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 14967070879) (lf 7674512142180183867400) (lf 14967070879) (lf 14967070879)) (node (lf 3359035) (lf 882793495277371424) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3473779) (lf 127558248497246) (lf 1122313)) (node (lf 1062946280693907596) (lf 1035947767908483112) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 112713566560397) (lf 8855355999663247949896) (lf 112713566560397) (lf 112713566560397)) (node (lf 13355992209000575549514) (lf 7674539165976971395084) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 9731940489) (lf 1008906381418037302) (lf 9731940489) (lf 9731940489)) (node (lf 100617327796375) (lf 9150548925446248644652) (lf 100617327796375) (lf 100617327796375)) (node (lf 8855378520966094717072) (lf 9150666036628746534988) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 958565) (lf 1044942875622146068) (lf 958565) (lf 958565))) (node (node (lf 1269787) (lf 1026932874555457612) (lf 1269787) (lf 1269787)) (node (lf 6644359235) (lf 8634040096878999814198) (lf 6644359235) (lf 6644359235)) (node (lf 104576584825608357357895706) (lf 127552476635144) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326223) (lf 1044926383350136858) (lf 3326223) (lf 3326223))) (node (node (lf 15235080355) (lf 900814488306286632) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 8412724206189379584058) (lf 1646665) (lf 1646665)) (node (lf 123709958095008) (lf 7453205256490795139080) (lf 123709958095008) (lf 123709958095008)) (node (lf 3162439) (lf 7305703377987562766374) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548883) (lf 3375445) (lf 7305703380186586021930) (lf 548883)) (node (lf 127005875364007) (lf 963872580610506792) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035209) (lf 7822338327135587500096) (lf 128107132035209) (lf 128107132035209)) (node (lf 195720855199842) (lf 7453367386077380771848) (lf 195720855199842) (lf 195720855199842))) (node (node (lf 3020038157) (lf 126452897726475) (lf 936857581526843462) (lf 3020038157)) (node (lf 91880723694654925561987088) (lf 8264961094718503436332) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 7449747535) (lf 8855419050058031251528) (lf 7449747535) (lf 7449747535)) (node (lf 8855504637150434525356) (lf 828759097855049740) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12013723795) (lf 1026922978950807610) (lf 12013723795) (lf 12013723795)) (node (lf 11585104750433446281242) (lf 8264979114614571089974) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 5704818709) (lf 9150621005030519259220) (lf 5704818709) (lf 5704818709)) (node (lf 206716307161204) (lf 1044923084546768918) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 6241345549) (lf 981902375839809622) (lf 6241345549) (lf 6241345549)) (node (lf 117111478853827) (lf 8855491097756464660534) (lf 117111478853827) (lf 117111478853827)) (node (lf 6510321749) (lf 101166479269930) (lf 6510321749) (lf 6510321749)) (node (lf 3211559) (lf 7453376403172240179226) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597603) (lf 3375461) (lf 127555698294832) (lf 1597603)) (node (lf 102816082665643) (lf 963880277192015912) (lf 102816082665643) (lf 102816082665643)) (node (lf 113813212455107) (lf 8412679173491640680512) (lf 113813212455107) (lf 113813212455107)) (node (lf 128108608643239) (lf 5682263784414951669772) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 647215) (lf 837764098019508268) (lf 647215) (lf 647215)) (node (lf 1466419) (lf 7896071249239915102252) (lf 1466419) (lf 1466419)) (node (lf 62127843434569) (lf 9150666034429723279432) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057660081) (lf 909804097925365772) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1237015) (lf 1053947875249963072) (lf 1237015) (lf 1237015)) (node (lf 12953510063) (lf 7822320307239519846454) (lf 12953510063) (lf 12953510063)) (node (lf 122609976631447) (lf 9150621006130030886998) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162371) (lf 936849887629803542) (lf 3162371) (lf 3162371))) (node (node (lf 1319071) (lf 1117012563415990362) (lf 1319071) (lf 1319071)) (node (lf 8412634141899923931268) (lf 7896107285733515526202) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 105784551419033653416149022) (lf 5903588682303826657288) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391789) (lf 7305703374689027883040) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1220741) (lf 3539307) (lf 936856486981271620) (lf 1220741)) (node (lf 33538124898317) (lf 1008922871206674472) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535388921925) (lf 8855473088855513284672) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835915977) (lf 7231799293808627335180) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7600842271574581133446) (lf 864791193341919286) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1515669) (lf 8043699245025388494892) (lf 1515669) (lf 1515669)) (node (lf 123709085556937) (lf 8855419052257054507084) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007667) (lf 7305658332095684329492) (lf 1007667) (lf 1007667))) (node (node (lf 10805764233) (lf 1035937872303685643) (lf 10805764233) (lf 10805764233)) (node (lf 1441187618913386528) (lf 7896161326730020814902) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 8120967255) (lf 9150612004428334268512) (lf 8120967255) (lf 8120967255)) (node (lf 3293449) (lf 6125039693076896153626) (lf 3293449) (lf 3293449))) (node (node (lf 123708011454609) (lf 1053968763756265483) (lf 123708011454609) (lf 123708011454609)) (node (lf 127007083520195) (lf 8043744288718243676218) (lf 127007083520195) (lf 127007083520195)) (node (lf 1843297) (lf 6124994647185017716744) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 7674755349754201849888) (lf 3506491) (lf 3506491)))) (node (node (node (lf 79791760605864921497911300) (lf 3408249) (lf 8191246189211708604484) (lf 79791760605864921497911300)) (node (lf 7449485359) (lf 1035951066443415592) (lf 7449485359) (lf 7449485359)) (node (lf 130306155323589) (lf 8265096218100487585864) (lf 130306155323589) (lf 130306155323589)) (node (lf 129207851638955) (lf 828750301761896460) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10805715081) (lf 1035927979182309430) (lf 10805715081) (lf 10805715081)) (node (lf 9076626847213796245654) (lf 8855419034664868462636) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728595) (lf 8634040113371674230868) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 1044943975133790228) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738740763) (lf 1117004867103031372) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235326147) (lf 8412697182392592056374) (lf 15235326147) (lf 15235326147)) (node (lf 122610379350171) (lf 792710508485935116) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211543) (lf 7305676349792728727578) (lf 3211543) (lf 3211543))) (node (node (lf 15369347235) (lf 1053936877918584872) (lf 15369347235) (lf 15369347235)) (node (lf 5436416071) (lf 9150593969139103825978) (lf 5436416071) (lf 5436416071)) (node (lf 1859683) (lf 7305658325498614562824) (lf 1859683) (lf 1859683)) (node (lf 3293511) (lf 882806693175001126) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3178841) (lf 936849888971980842) (lf 1138821)) (node (lf 1035927981531652230) (lf 1116994970222805032) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1044945627757707400) (lf 8633995066380284166208) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307766132933) (lf 7453376393276635529224) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 112711552868493) (lf 116557561364520) (lf 1044949476315889738) (lf 112711552868493)) (node (lf 106114751783085) (lf 7084387488397454164012) (lf 106114751783085) (lf 106114751783085)) (node (lf 6375989319) (lf 8634085142770878251080) (lf 6375989319) (lf 6375989319)) (node (lf 61030076833839) (lf 882806691430170636) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7748434236364146507923) (lf 1080966174479351866) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824091) (lf 7379562420672666271798) (lf 12550824091) (lf 12550824091)) (node (lf 120960574963908) (lf 8265123247394833252438) (lf 120960574963908) (lf 120960574963908)) (node (lf 136905708339384) (lf 6494019608349008805910) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10478164998020239933460) (lf 1026938372113596502) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 125908377182403) (lf 7527136375461634375738) (lf 125908377182403) (lf 125908377182403)) (node (lf 761941) (lf 891809491497566256) (lf 761941) (lf 761941)) (node (lf 3326247) (lf 7674755346455666966554) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3506533) (lf 7674737344151785357360) (lf 1409359877)) (node (lf 129205167038635) (lf 1035937872303685672) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206375243971) (lf 8265123235300205346880) (lf 129206375243971) (lf 129206375243971)) (node (lf 127008828350631) (lf 6493920523659648335884) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302673) (lf 954857688062918700) (lf 1302673) (lf 1302673)) (node (lf 1499315) (lf 8486367059599694495788) (lf 1499315) (lf 1499315)) (node (lf 62127843418129) (lf 8486457149184428113996) (lf 62127843418129) (lf 62127843418129)) (node (lf 132506990543024) (lf 7453160227091591118868) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 10256777044238822162438) (lf 954873081225707592) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1581215) (lf 8412616117599299239990) (lf 1581215) (lf 1581215)) (node (lf 135804653068439) (lf 8634085152666482901082) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260675) (lf 7453367393773962166294) (lf 3260675) (lf 3260675))) (node (node (lf 14966579355) (lf 1035951068658057312) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 8486403096093294919738) (lf 1630279) (lf 1630279)) (node (lf 123710025195727) (lf 1044912088490803208) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178801) (lf 909828290536620064) (lf 3178801) (lf 3178801)))) (node (node (node (lf 73735) (lf 3408241) (lf 127556637884486) (lf 73735)) (node (lf 1351112876781576204) (lf 1117009263874179112) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 12249052440094493458500) (lf 9150666030031676768320) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 9150666052579048063176) (lf 1044917586317459468) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3288473613) (lf 918834388870463542) (lf 3288473613) (lf 3288473613)) (node (lf 1396180759362289686) (lf 8265096202707324796972) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 123709085556881) (lf 8634085144969901506636) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023651) (lf 7305703368091958116372) (lf 2023651) (lf 2023651))) (node (node (lf 12416458901) (lf 1117002667811340360) (lf 12416458901) (lf 12416458901)) (node (lf 12953526433) (lf 8486457137089800208438) (lf 12953526433) (lf 12953526433)) (node (lf 8120868937) (lf 8634112179761805312100) (lf 8120868937) (lf 8120868937)) (node (lf 3244301) (lf 7305631313796454940698) (lf 3244301) (lf 3244301))) (node (node (lf 3422871587) (lf 1117019160485757030) (lf 3422871587) (lf 3422871587)) (node (lf 118211393151171) (lf 8855401027962940342330) (lf 118211393151171) (lf 118211393151171)) (node (lf 53332555735073) (lf 7674521149379438624776) (lf 53332555735073) (lf 53332555735073)) (node (lf 3408193) (lf 8191291205416773091360) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13490069641) (lf 3539321) (lf 1044946177378304068) (lf 13490069641)) (node (lf 11879702699) (lf 1035953265466703912) (lf 11879702699) (lf 11879702699)) (node (lf 121509793800333) (lf 8855392028460266979400) (lf 121509793800333) (lf 121509793800333)) (node (lf 1062978719843958954) (lf 7674566187574735667212) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14027071633) (lf 1080963975456096310) (lf 14027071633) (lf 14027071633)) (node (lf 12953526455) (lf 8634103141776224976940) (lf 12953526455) (lf 12953526455)) (node (lf 14430150867) (lf 8412697198885266473044) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 909808495971876884) (lf 7986667575) (lf 7986667575))) (node (node (lf 837756402512576650) (lf 981901276328181844) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 14161633475) (lf 8412724203990356328502) (lf 14161633475) (lf 14161633475)) (node (lf 122610245001371) (lf 101165137092630) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 828759098794573850) (lf 3326231) (lf 3326231))) (node (node (lf 1876101) (lf 918834384642424872) (lf 1876101) (lf 1876101)) (node (lf 44535120437257) (lf 9150639005135377612858) (lf 44535120437257) (lf 44535120437257)) (node (lf 15504023779) (lf 7453250292487068925960) (lf 15504023779) (lf 15504023779)) (node (lf 3293515) (lf 127555698212902) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 1044942876830105638) (lf 155653)) (node (lf 56628540153895) (lf 1026920777309929512) (lf 56628540153895) (lf 56628540153895)) (node (lf 110514274869385) (lf 8043681241621995257920) (lf 110514274869385) (lf 110514274869385)) (node (lf 15504007363) (lf 882806691161735176) (lf 15504007363) (lf 15504007363))) (node (node (lf 352267) (lf 3416479) (lf 127556503060548) (lf 352267)) (node (lf 1433767) (lf 1117021358502264872) (lf 1433767) (lf 1433767)) (node (lf 8707854109071898132620) (lf 8486466154184659615816) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726061) (lf 828753600296828940) (lf 15906726061) (lf 15906726061))) (node (node (lf 1812111379) (lf 900822189384204346) (lf 1812111379) (lf 1812111379)) (node (lf 2039993) (lf 9150638997438796218412) (lf 2039993) (lf 2039993)) (node (lf 14430134467) (lf 8486511196778003169364) (lf 14430134467) (lf 14430134467)) (node (lf 2023655) (lf 693636813369327638) (lf 2023655) (lf 2023655))) (node (node (lf 2214813717) (lf 1035944471588290644) (lf 2214813717) (lf 2214813717)) (node (lf 46734412161093) (lf 8486529194683838267446) (lf 46734412161093) (lf 46734412161093)) (node (lf 990912328639266970) (lf 792721503199559712) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3440925) (lf 909828290133966874) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335431) (lf 3490139) (lf 891806192090267690) (lf 1335431)) (node (lf 162730942472200) (lf 1008911876090232872) (lf 162730942472200) (lf 162730942472200)) (node (lf 50032947060803) (lf 8412670166292385923136) (lf 50032947060803) (lf 50032947060803)) (node (lf 1892455) (lf 8191264170624869285896) (lf 1892455) (lf 1892455))) (node (node (lf 918828891447050372) (lf 126453166161960) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 132503030833297) (lf 8486340038001930223660) (lf 132503030833297) (lf 132503030833297)) (node (lf 14966989007) (lf 8855464086054305038408) (lf 14966989007) (lf 14966989007)) (node (lf 1974385) (lf 1044942875085275148) (lf 1974385) (lf 1974385))) (node (node (lf 1220755) (lf 954868683179196480) (lf 1220755) (lf 1220755)) (node (lf 499771) (lf 8265006136212335362102) (lf 499771) (lf 499771)) (node (lf 1761367) (lf 9150566962934502342742) (lf 1761367) (lf 1761367)) (node (lf 1007677) (lf 7231916392896497319958) (lf 1007677) (lf 1007677))) (node (node (lf 2214846487) (lf 1117010364392734806) (lf 2214846487) (lf 2214846487)) (node (lf 117111478853765) (lf 8412580091001303466042) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101305045) (lf 127555160989744) (lf 15101305045) (lf 15101305045)) (node (lf 3162411) (lf 1044949473094664218) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9463472261) (lf 3457383) (lf 1044946176036126768) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 1008918473160097832) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314768067) (lf 8412724209487914467392) (lf 129207314768067) (lf 129207314768067)) (node (lf 9076843046387410583718) (lf 7674512144379207122956) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695883) (lf 1008900883591462956) (lf 1695883) (lf 1695883)) (node (lf 12282388643) (lf 7822320301741961707564) (lf 12282388643) (lf 12282388643)) (node (lf 101553901350691461298454544) (lf 8265105227498765598796) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958547) (lf 7453178241490100633620) (lf 958547) (lf 958547))) (node (node (lf 14429642899) (lf 981894679258415176) (lf 14429642899) (lf 14429642899)) (node (lf 1499311) (lf 7896125297933001785398) (lf 1499311) (lf 1499311)) (node (lf 1108003719927611542) (lf 8855473103149164445786) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3482023) (lf 7674737329858134196246) (lf 3482023) (lf 3482023))) (node (node (lf 6510092321) (lf 1117015861950873696) (lf 6510092321) (lf 6510092321)) (node (lf 98530627489893313900199942) (lf 9150503897146556252218) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 122610245099727) (lf 7231790284410349322248) (lf 122610245099727) (lf 122610245099727)) (node (lf 3408183) (lf 7674728328156437577760) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1237127) (lf 3359091) (lf 111063023337546) (lf 1237127)) (node (lf 15906250925) (lf 1117010363385823272) (lf 15906250925) (lf 15906250925)) (node (lf 130306155323595) (lf 8412634141893413404744) (lf 130306155323595) (lf 130306155323595)) (node (lf 1117024664621449416) (lf 7231817308207136849932) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 3288604689) (lf 981884783385329718) (lf 3288604689) (lf 3288604689)) (node (lf 101717107859607) (lf 9150539918246993887276) (lf 101717107859607) (lf 101717107859607)) (node (lf 132506252353681) (lf 8634112166567665778764) (lf 132506252353681) (lf 132506252353681)) (node (lf 1728691) (lf 936849887495585812) (lf 1728691) (lf 1728691))) (node (node (lf 101165137297544) (lf 1008918475777507404) (lf 101165137297544) (lf 101165137297544)) (node (lf 4765294659) (lf 8265105215404137693238) (lf 4765294659) (lf 4765294659)) (node (lf 50033349713947) (lf 9150639029324633423974) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244303) (lf 6272640667264605274138) (lf 3244303) (lf 3244303))) (node (node (lf 1859747) (lf 1117024658312331376) (lf 1859747) (lf 1859747)) (node (lf 8486466154191170060422) (lf 8634058113476532584506) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123710025113761) (lf 7674539163777948139528) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178821) (lf 7453250308979743342630) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286731) (lf 3244369) (lf 1044949473899970598) (lf 286731)) (node (lf 88859811120685952419553286) (lf 864793387331960872) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 128107132035269) (lf 8633977051981774651456) (lf 128107132035269) (lf 128107132035269)) (node (lf 8634112179769926238370) (lf 127555697967112) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1400971) (lf 3539325) (lf 909835983762571334) (lf 1400971)) (node (lf 62125695672361) (lf 7379517379178834346028) (lf 62125695672361) (lf 62125695672361)) (node (lf 5436465227) (lf 8412697192288196706376) (lf 5436465227) (lf 5436465227)) (node (lf 15906676941) (lf 828755799320117260) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 981886982677020730) (lf 12013707411) (lf 12013707411)) (node (lf 33539064422427) (lf 7822257256844736544822) (lf 33539064422427) (lf 33539064422427)) (node (lf 8043744303020015894674) (lf 8634103163766457532500) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781943) (lf 7453205264187376533526) (lf 16577781943) (lf 16577781943))) (node (node (lf 4093861909) (lf 1117009264881107028) (lf 4093861909) (lf 4093861909)) (node (lf 97926090784102505085681668) (lf 8634112154473037873206) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6241869909) (lf 792724801734443046) (lf 6241869909) (lf 6241869909)) (node (lf 3244321) (lf 7674728324857902694426) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597579) (lf 3342687) (lf 891813893100847152) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 1116998268757737512) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291179273090748661770) (lf 9150539929242110165056) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13208400242012121219110) (lf 1044949471886704648) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 253963) (lf 136348770959400) (lf 253963) (lf 253963)) (node (lf 1080961229026328720) (lf 7379562415175108132908) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 999913480378728646) (lf 9150620998433449492552) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 202317723467824) (lf 891789699415851020) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14295408773) (lf 1026926277217255488) (lf 14295408773) (lf 14295408773)) (node (lf 12953542831) (lf 8855301946572114755638) (lf 12953542831) (lf 12953542831)) (node (lf 5839052823) (lf 9150593984532266614870) (lf 5839052823) (lf 5839052823)) (node (lf 1933532) (lf 792716005171658774) (lf 1933532) (lf 1933532))) (node (node (lf 6375596055) (lf 1026940571136852058) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182341) (lf 9150449853951027707962) (lf 125908377182341) (lf 125908377182341)) (node (lf 1826911) (lf 15570763899) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 828755800662294560) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3441003) (lf 127555160883248) (lf 10000375941)) (node (lf 1417261) (lf 1117004865827602472) (lf 1417261) (lf 1417261)) (node (lf 8634058123378647646346) (lf 8634103152771341254720) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 128108608659657) (lf 5682272791614206427148) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1433759) (lf 1116987274916986924) (lf 1433759) (lf 1433759)) (node (lf 1515699) (lf 8412616112101741101100) (lf 1515699) (lf 1515699)) (node (lf 123709085573321) (lf 8412697194487219961932) (lf 123709085573321) (lf 123709085573321)) (node (lf 974899) (lf 7231844334202947633172) (lf 974899) (lf 974899))) (node (node (lf 10805764245) (lf 1026930675263766600) (lf 10805764245) (lf 10805764245)) (node (lf 1441187618913386528) (lf 8486421108292781178934) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 5839167561) (lf 9150666044325327929434) (lf 5839167561) (lf 5839167561)) (node (lf 3211529) (lf 8191291199919214952470) (lf 3211529) (lf 3211529))) (node (node (lf 12953329809) (lf 1053967666459263076) (lf 12953329809) (lf 12953329809)) (node (lf 98531217821735768159698950) (lf 8486457139288823463994) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 14967038159) (lf 8191020976244990836744) (lf 14967038159) (lf 14967038159)) (node (lf 3391803) (lf 7453376406470775062560) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40134926016521) (lf 3539315) (lf 15570763886) (lf 40134926016521)) (node (lf 1433647) (lf 1053962166686400552) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 9150503904843137646664) (lf 121509793849485) (lf 121509793849485)) (node (lf 13355992209000575549482) (lf 693631315811188748) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 10805715085) (lf 1026920779659116598) (lf 10805715085) (lf 10805715085)) (node (lf 12282290327) (lf 8265123224305089069100) (lf 12282290327) (lf 12282290327)) (node (lf 8855446076609906966672) (lf 8043744303011894837332) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 958549) (lf 7453376399873705295892) (lf 958549) (lf 958549))) (node (node (lf 3959676955) (lf 1035940071326973963) (lf 3959676955) (lf 3959676955)) (node (lf 13356277955) (lf 8855401025763917086774) (lf 13356277955) (lf 13356277955)) (node (lf 104576584816600607743361050) (lf 666609718516678668) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195157) (lf 747682207921127450) (lf 3195157) (lf 3195157))) (node (node (lf 12013887651) (lf 954857684640038952) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 8486511182484352008250) (lf 44535120453701) (lf 44535120453701)) (node (lf 1013431976714698912) (lf 7674566185375712411656) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3211591) (lf 7453277330577507614758) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548899) (lf 3391829) (lf 7453277332776530870314) (lf 548899)) (node (lf 819750800901554310) (lf 981886979388424232) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044949476249747652) (lf 8043699256020504772672) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 195720855199812) (lf 7674728314962298044424) (lf 195720855199812) (lf 195720855199812))) (node (node (lf 3020005381) (lf 102263909990440) (lf 1044957172628963398) (lf 3020005381)) (node (lf 91882494582086001678942224) (lf 8633895976193365557292) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5302214727) (lf 9150566955237920948296) (lf 5302214727) (lf 5302214727)) (node (lf 62129856929895) (lf 7305703363693911605260) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161207443) (lf 1035930175722176523) (lf 14161207443) (lf 14161207443)) (node (lf 11585104750433446215706) (lf 8486340043499488362550) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 102762974726246480931749908) (lf 8855491114249139077204) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712122600) (lf 720658411133599766) (lf 16712122600) (lf 16712122600))) (node (node (lf 2214764557) (lf 1008923973335646294) (lf 2214764557) (lf 2214764557)) (node (lf 125907571876035) (lf 9150639002936354357302) (lf 125907571876035) (lf 125907571876035)) (node (lf 6510321741) (lf 101166881873968) (lf 6510321741) (lf 6510321741)) (node (lf 3227943) (lf 7674737332057157451802) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3391845) (lf 101166881816624) (lf 7158066364012550996100)) (node (lf 129204361732267) (lf 981894675969933352) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410416455883) (lf 8634040102376557953088) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805324288199) (lf 5903624713299868942348) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81605370723245044590002182) (lf 864785695783780396) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 8043645201829859950636) (lf 3959873587) (lf 3959873587)) (node (lf 53331750395977) (lf 8043735291414593568844) (lf 53331750395977) (lf 53331750395977)) (node (lf 132506789224625) (lf 8191291194421656813580) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 47832447049751) (lf 1116998269764829248) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953510047) (lf 7896107283534492270646) (lf 12953510047) (lf 12953510047)) (node (lf 118211661586583) (lf 9150639020528540401750) (lf 118211661586583) (lf 118211661586583)) (node (lf 3187075) (lf 127555698081814) (lf 3187075) (lf 3187075))) (node (node (lf 14966595743) (lf 1117012563684425818) (lf 14966595743) (lf 14966595743)) (node (lf 8412670170696942895236) (lf 8043681238323460374586) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 12913153249393488019486) (lf 7305541231908302716936) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3440941) (lf 7453277327278972731424) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 127556503666756) (lf 13221666949)) (node (lf 1351112876781576234) (lf 1026937269984591912) (lf 1351112876781576234) (lf 1351112876781576234)) (node (lf 44535388921869) (lf 9150620994035402981440) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506789388489) (lf 7305586270103599759372) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1187857) (lf 900819990092513334) (lf 1187857) (lf 1187857)) (node (lf 12349489300) (lf 9150503889449974857772) (lf 12349489300) (lf 12349489300)) (node (lf 132505178579145) (lf 9150566957436944203852) (lf 132505178579145) (lf 132505178579145)) (node (lf 811059) (lf 7453232284685629177876) (lf 811059) (lf 811059))) (node (node (lf 12416458903) (lf 1053952273028038728) (lf 12416458903) (lf 12416458903)) (node (lf 175926222913568) (lf 8043735279319965663286) (lf 175926222913568) (lf 175926222913568)) (node (lf 8120885321) (lf 9150621011627589025888) (lf 8120885321) (lf 8120885321)) (node (lf 3326217) (lf 6493974574551758274586) (lf 3326217) (lf 3326217))) (node (node (lf 1008911880453079184) (lf 1053968765970890854) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 118211393167559) (lf 8265105217603160948794) (lf 118211393167559) (lf 118211393167559)) (node (lf 6510338129) (lf 7231799291609604079624) (lf 6510338129) (lf 6510338129)) (node (lf 3522875) (lf 8191264183819008819232) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740205152083120300038) (lf 3424633) (lf 1044943978355015748) (lf 9740205152083120300038)) (node (lf 3154468903) (lf 1053965465221333032) (lf 3154468903) (lf 3154468903)) (node (lf 114912724033677) (lf 8412670170690432434248) (lf 114912724033677) (lf 114912724033677)) (node (lf 129758144512202) (lf 7231844329804901122060) (lf 129758144512202) (lf 129758144512202))) (node (node (lf 11879456905) (lf 1053942377423388726) (lf 11879456905) (lf 11879456905)) (node (lf 12953526455) (lf 9150566939844758159404) (lf 12953526455) (lf 12953526455)) (node (lf 5839167571) (lf 8855401042256591503444) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 891794097462362132) (lf 8121147447) (lf 8121147447))) (node (node (lf 85232590957989897410068490) (lf 963886877550231636) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624729795) (lf 8634058111277509328950) (lf 13624729795) (lf 13624729795)) (node (lf 121510733373595) (lf 127552745070604) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227927) (lf 7453250302382673575962) (lf 3227927) (lf 3227927))) (node (node (lf 1876131) (lf 1116987273641295912) (lf 1876131) (lf 1876131)) (node (lf 44535120453641) (lf 9150611983537613340730) (lf 44535120453641) (lf 44535120453641)) (node (lf 6913040483) (lf 7674593206973476683784) (lf 6913040483) (lf 6913040483)) (node (lf 3342663) (lf 891813892429758502) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 127555698245674) (lf 1204357)) (node (lf 8486322024707295297670) (lf 900825483422728232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044949476249747592) (lf 9150503900445091135552) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906709733) (lf 7674737322161552801800) (lf 15906709733) (lf 15906709733))) (node (node (lf 774698310208405636) (lf 117656804573224) (lf 936859780550099018) (lf 774698310208405636)) (node (lf 132503030849709) (lf 7379535393577343860780) (lf 132503030849709) (lf 132503030849709)) (node (lf 7449731143) (lf 8855446071655795523656) (lf 7449731143) (lf 7449731143)) (node (lf 110620845065368920025317422) (lf 909828289194442764) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1220629) (lf 1116994971229945914) (lf 1220629) (lf 1220629)) (node (lf 12550758555) (lf 7527136373262611120182) (lf 12550758555) (lf 12550758555)) (node (lf 120960574963860) (lf 8412697199984778100822) (lf 120960574963860) (lf 120960574963860)) (node (lf 1007723) (lf 828755799991205910) (lf 1007723) (lf 1007723))) (node (node (lf 10478164998020239933452) (lf 1035945571099918422) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 117111747322053) (lf 7822284280641524072506) (lf 117111747322053) (lf 117111747322053)) (node (lf 761933) (lf 909823889604427824) (lf 761933) (lf 761933)) (node (lf 3408169) (lf 8191264180520473935898) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630585349) (lf 3539301) (lf 8191246178216592326704) (lf 4630585349)) (node (lf 129204361715875) (lf 1053952271081603112) (lf 129204361715875) (lf 129204361715875)) (node (lf 129207314784459) (lf 8412697187890150195264) (lf 129207314784459) (lf 129207314784459)) (node (lf 135805189808295) (lf 828743704692031500) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433745) (lf 954857688331354156) (lf 1433745) (lf 1433745)) (node (lf 1532083) (lf 8633941012189639344172) (lf 1532083) (lf 1532083)) (node (lf 62128917192777) (lf 8634031101774372962380) (lf 62128917192777) (lf 62128917192777)) (node (lf 132506722107568) (lf 6125012668180596998164) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 10256777044239291965446) (lf 954873081494143048) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12550856863) (lf 8486403093894271664182) (lf 12550856863) (lf 12550856863)) (node (lf 135804116066455) (lf 8855446081551400173658) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293443) (lf 7674728322658879438870) (lf 3293443) (lf 3293443))) (node (node (lf 1302679) (lf 1035951066443415563) (lf 1302679) (lf 1302679)) (node (lf 56630151028807) (lf 8633977048683239768122) (lf 56630151028807) (lf 56630151028807)) (node (lf 15101321435) (lf 5534689829625983565832) (lf 15101321435) (lf 15101321435)) (node (lf 3211569) (lf 936849888300892192) (lf 3211569) (lf 3211569)))) (node (node (node (lf 188423) (lf 3441009) (lf 108864000081990) (lf 188423)) (node (lf 11879686315) (lf 981902372551442472) (lf 11879686315) (lf 11879686315)) (node (lf 12249052440094493458444) (lf 7822338331533634011208) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1117024664621465828) (lf 675616917301673996) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5435957261) (lf 954863185621057590) (lf 5435957261) (lf 5435957261)) (node (lf 11437512780695877238806) (lf 8412670155297269645356) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 132505178579089) (lf 8855446073854818779212) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023635) (lf 7453277320681902964756) (lf 2023635) (lf 2023635))) (node (node (lf 12416360585) (lf 1117002668079775816) (lf 12416360585) (lf 12416360585)) (node (lf 12953460897) (lf 8634031089679745056822) (lf 12953460897) (lf 12953460897)) (node (lf 8120967241) (lf 9150621013826612281444) (lf 8120967241) (lf 8120967241)) (node (lf 3293453) (lf 7453205266386399789082) (lf 3293453) (lf 3293453))) (node (node (lf 6644097059) (lf 1117019159478976523) (lf 6644097059) (lf 6644097059)) (node (lf 127008023044291) (lf 9150548933142830039098) (lf 127008023044291) (lf 127008023044291)) (node (lf 6510223393) (lf 1044917586049024008) (lf 6510223393) (lf 6510223393)) (node (lf 3440961) (lf 936836690805915680) (lf 3440961) (lf 3440961)))) (node (node (node (lf 900799099506311300) (lf 3187075) (lf 8191291225207982391364) (lf 900799099506311300)) (node (lf 11879702695) (lf 1053967664244621352) (lf 11879702695) (lf 11879702695)) (node (lf 130305886822541) (lf 9150539933640156676168) (lf 130305886822541) (lf 130305886822541)) (node (lf 129207784521898) (lf 8191075021639542636556) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14027202705) (lf 1116992772206690358) (lf 14027202705) (lf 14027202705)) (node (lf 136902151184567) (lf 9150611975841031946284) (lf 136902151184567) (lf 136902151184567)) (node (lf 14698586323) (lf 8634058127770183745620) (lf 14698586323) (lf 14698586323)) (node (lf 2040055) (lf 6272586621870053474326) (lf 2040055) (lf 2040055))) (node (node (lf 981871590588432522) (lf 1008922873824018516) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235375299) (lf 8486511180285328752694) (lf 15235375299) (lf 15235375299)) (node (lf 120410684874907) (lf 765696606900404250) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195163) (lf 7305703371390492999706) (lf 3195163) (lf 3195163))) (node (node (lf 125355869618308) (lf 954863182198259752) (lf 125355869618308) (lf 125355869618308)) (node (lf 4899512329) (lf 9150666026733141884986) (lf 4899512329) (lf 4899512329)) (node (lf 15772459235) (lf 7305703361494888349704) (lf 15772459235) (lf 15772459235)) (node (lf 3342667) (lf 101166210727974) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 286725) (lf 3539277) (lf 7674737338654227218470) (lf 286725)) (node (lf 56628540203047) (lf 1035927976698888232) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107132035271) (lf 8265042170506912530496) (lf 128107132035271) (lf 128107132035271)) (node (lf 15504007331) (lf 891813890416492552) (lf 15504007331) (lf 15504007331))) (node (node (lf 614411) (lf 3441021) (lf 7674755370644922777670) (lf 614411)) (node (lf 1450033) (lf 1117024657037197352) (lf 1450033) (lf 1450033)) (node (lf 8707854107422429315212) (lf 8634040106774604464200) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177957) (lf 7453232280287582666764) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812127763) (lf 918836587893719098) (lf 1812127763) (lf 1812127763)) (node (lf 16711688377) (lf 9150666019036560490540) (lf 16711688377) (lf 16711688377)) (node (lf 14430134419) (lf 8634085149367948017748) (lf 14430134419) (lf 14430134419)) (node (lf 2023639) (lf 6493974572352735019030) (lf 2023639) (lf 2023639))) (node (node (lf 2214813709) (lf 1035944469373550603) (lf 2214813709) (lf 2214813709)) (node (lf 55530505183301) (lf 8634103147273783115830) (lf 55530505183301) (lf 55530505183301)) (node (lf 999919527894007962) (lf 909815093511405600) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3473693) (lf 936849887898239002) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597575) (lf 3162463) (lf 7674755355251759988778) (lf 1597575)) (node (lf 1400875) (lf 1026926274868150312) (lf 1400875) (lf 1400875)) (node (lf 58829979623499) (lf 8486457142587358347328) (lf 58829979623499) (lf 58829979623499)) (node (lf 61029808365639) (lf 1044946173351772168) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 253969) (lf 128652189450280) (lf 253969) (lf 253969)) (node (lf 132504104607889) (lf 8633913990591875072044) (lf 132504104607889) (lf 132504104607889)) (node (lf 13893198023) (lf 9150611991234194735176) (lf 13893198023) (lf 13893198023)) (node (lf 62129856716849) (lf 7453376395475658784780) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14295408787) (lf 963875882433953856) (lf 14295408787) (lf 14295408787)) (node (lf 4362575917) (lf 8412580088802280210486) (lf 4362575917) (lf 4362575917)) (node (lf 5839151127) (lf 8412724221582542372950) (lf 5839151127) (lf 5839151127)) (node (lf 761917) (lf 7453277321781414592534) (lf 761917) (lf 761917))) (node (node (lf 6375612447) (lf 1117010364661170262) (lf 6375612447) (lf 6375612447)) (node (lf 125907571875973) (lf 8486367067296275890234) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101305037) (lf 96764875882544) (lf 15101305037) (lf 15101305037)) (node (lf 3195179) (lf 936833392271032346) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000343173) (lf 3539303) (lf 909823889134665776) (lf 10000343173)) (node (lf 8633913991695816810634) (lf 1026932871938015272) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8043708269824413548682) (lf 8486511185782886891584) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1108013067185733798) (lf 8191020978444014092300) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1302663) (lf 1008900883859898412) (lf 1302663) (lf 1302663)) (node (lf 12282388627) (lf 7896107278036934131756) (lf 12282388627) (lf 12282388627)) (node (lf 114912858317001) (lf 8412679180088710447180) (lf 114912858317001) (lf 114912858317001)) (node (lf 1007735) (lf 6125039689778361270292) (lf 1007735) (lf 1007735))) (node (node (lf 14429905047) (lf 1008916276754251848) (lf 14429905047) (lf 14429905047)) (node (lf 1499295) (lf 8043699250522946633782) (lf 1499295) (lf 1499295)) (node (lf 1108007568553853078) (lf 9150621008329054142554) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3547567) (lf 1044943975268007958) (lf 3547567) (lf 3547567))) (node (node (lf 10625756967207516225552) (lf 1117015862219309152) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98531217785703672605851654) (lf 7896161328929044070458) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 14967070935) (lf 7305577260705321746440) (lf 14967070935) (lf 14967070935)) (node (lf 3424567) (lf 8191237162221244547104) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1368199) (lf 3391859) (lf 127557308973136) (lf 1368199)) (node (lf 130304007577741) (lf 1008926169741606952) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849541) (lf 8486421118188385828936) (lf 121509793849541) (lf 121509793849541)) (node (lf 1925227) (lf 7305604284502109274124) (lf 1925227) (lf 1925227))) (node (node (lf 5436088337) (lf 981884783653765174) (lf 5436088337) (lf 5436088337)) (node (lf 12282388647) (lf 8043744281021662281772) (lf 12282388647) (lf 12282388647)) (node (lf 8855446076609906966728) (lf 9150621000632472748108) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 135255098540210) (lf 7305793440084505690132) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 101165808402568) (lf 1008918476045942860) (lf 101165808402568) (lf 101165808402568)) (node (lf 5033730115) (lf 8412679167994082541622) (lf 5033730115) (lf 5033730115)) (node (lf 104576584825608357357961290) (lf 9150666050922397696102) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260687) (lf 7305658335394219212826) (lf 3260687) (lf 3260687))) (node (node (lf 11476983971) (lf 837764092583575592) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489772093574) (lf 8855419042361449857082) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 123709890896033) (lf 6125039683181291503624) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227973) (lf 1044928583178731558) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548875) (lf 3293521) (lf 1044957170481479718) (lf 548875)) (node (lf 88859811120685952352403462) (lf 900822184887795752) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455598217) (lf 8855337980866691924032) (lf 114912455598217) (lf 114912455598217)) (node (lf 1876069) (lf 101164197462024) (lf 1876069) (lf 1876069))) (node (node (lf 1663115) (lf 3383707) (lf 8191291226307494019142) (lf 1663115)) (node (lf 62126769446957) (lf 7822239236948668891180) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436465223) (lf 8486484168583169130568) (lf 5436465223) (lf 5436465223)) (node (lf 15906676909) (lf 7305676342096147333132) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 1008908580172857402) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 7896044233139708969014) (lf 32439015923739) (lf 32439015923739)) (node (lf 1744981) (lf 9150611997831264501844) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 7674566193072293806102) (lf 16577650871) (lf 16577650871))) (node (node (lf 6241345557) (lf 1117009265149542484) (lf 6241345557) (lf 6241345557)) (node (lf 97926681079912863791333380) (lf 8855473083357955145782) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6241869901) (lf 792724802137096230) (lf 6241869901) (lf 6241869901)) (node (lf 3277089) (lf 1044942876024799258) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335443) (lf 3408225) (lf 909828291610361904) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 918844280247222312) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385855918090) (lf 8043744292016778559552) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13208400238163494748198) (lf 1044957168468213768) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 385055) (lf 819749699241558060) (lf 385055) (lf 385055)) (node (lf 1080969475564880016) (lf 7527136367765052981292) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1712209) (lf 8855491107652069310536) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 7674755338759085572108) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1745045) (lf 1026926277485690944) (lf 1745045) (lf 1745045)) (node (lf 12953542815) (lf 9150449851752004452406) (lf 12953542815) (lf 12953542815)) (node (lf 52232641372183) (lf 8486529212276024311894) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023647) (lf 891813891356016662) (lf 2023647) (lf 2023647))) (node (node (lf 10805829787) (lf 1035947767908483083) (lf 10805829787) (lf 10805829787)) (node (lf 8412670172896167502018) (lf 7527172404258653405242) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 53332690034775) (lf 5460866824533992112136) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326251) (lf 7453250305681208459296) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1155205) (lf 3457387) (lf 891820490707484740) (lf 1155205)) (node (lf 33538393350187) (lf 963886874261880872) (lf 33538393350187) (lf 33538393350187)) (node (lf 8634058124478159274122) (lf 8855464081656258527296) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905372803303) (lf 5903633720499123699724) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1695903) (lf 837769595309211702) (lf 1695903) (lf 1695903)) (node (lf 12416606357) (lf 8486403088396713525292) (lf 12416606357) (lf 12416606357)) (node (lf 132505178595529) (lf 8486484170782192386124) (lf 132505178595529) (lf 132505178595529)) (node (lf 1007715) (lf 7305631310497920057364) (lf 1007715) (lf 1007715))) (node (node (lf 10134659209) (lf 1026930675532202056) (lf 10134659209) (lf 10134659209)) (node (lf 175926223011888) (lf 8633995060882726027318) (lf 175926223011888) (lf 175926223011888)) (node (lf 8120885333) (lf 8486529217773582450784) (lf 8120885333) (lf 8120885333)) (node (lf 3227913) (lf 936831193247776790) (lf 3227913) (lf 3227913))) (node (node (lf 15100813457) (lf 1117018060974129252) (lf 15100813457) (lf 15100813457)) (node (lf 113812943986883) (lf 8855392020763685584954) (lf 113812943986883) (lf 113812943986883)) (node (lf 14967038111) (lf 1044916486537379848) (lf 14967038111) (lf 14967038111)) (node (lf 3440955) (lf 7674737335355692335136) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740061023700435124228) (lf 3252619) (lf 7453376426261984362564) (lf 9740061023700435124228)) (node (lf 3288719403) (lf 1117012562409111592) (lf 3288719403) (lf 3288719403)) (node (lf 130305886871693) (lf 7896161336625625464904) (lf 130305886871693) (lf 130305886871693)) (node (lf 13355992207350703931434) (lf 6125039685380314759180) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 11879456909) (lf 1026920779927552054) (lf 11879456909) (lf 11879456909)) (node (lf 16577388711) (lf 8412697176895033917484) (lf 16577388711) (lf 16577388711)) (node (lf 8855446076609906933904) (lf 8265105231896812109908) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2023543) (lf 7674737328758622568468) (lf 2023543) (lf 2023543))) (node (node (lf 3959644179) (lf 1053954472319729740) (lf 3959644179) (lf 3959644179)) (node (lf 13624713411) (lf 9150548930943806783542) (lf 13624713411) (lf 13624713411)) (node (lf 104576584825607806998102042) (lf 666609718919331852) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326229) (lf 6494019610548032061466) (lf 3326229) (lf 3326229))) (node (node (lf 15235113123) (lf 963864884028997672) (lf 15235113123) (lf 15235113123)) (node (lf 4899528773) (lf 8634085135074296856634) (lf 4899528773) (lf 4899528773)) (node (lf 123709957996704) (lf 1044923083607244808) (lf 123709957996704) (lf 123709957996704)) (node (lf 3227975) (lf 1044931881713664038) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473749) (lf 1044931881982099498) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 1008908577555300392) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 936859236700815496) (lf 8265060184905422045248) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15638241507) (lf 8191237149027105013768) (lf 15638241507) (lf 15638241507))) (node (node (lf 5167751181) (lf 109960223064104) (lf 999907976310145094) (lf 5167751181)) (node (lf 91882494649641645491191824) (lf 8855256905078282829868) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6375989323) (lf 8412724213885960978504) (lf 6375989323) (lf 6375989323)) (node (lf 62129856929839) (lf 7453277316283856453644) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12013756563) (lf 1035930178205564986) (lf 12013756563) (lf 12013756563)) (node (lf 94905178115550791936065562) (lf 8633913996089433210934) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 117112149942421) (lf 9150639019429028773972) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905708339384) (lf 6494001593950499291158) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 6241394709) (lf 1008923970718318603) (lf 6241394709) (lf 6241394709)) (node (lf 117111747289283) (lf 9150666024534118629430) (lf 117111747289283) (lf 117111747289283)) (node (lf 794717) (lf 101166881923120) (lf 794717) (lf 794717)) (node (lf 3260711) (lf 1044943975536443418) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3424613) (lf 7305793455477668479024) (lf 1089541)) (node (lf 102815948431523) (lf 1008916274136809512) (lf 102815948431523) (lf 102815948431523)) (node (lf 129206509478091) (lf 8855401031261475225664) (lf 129206509478091) (lf 129206509478091)) (node (lf 135805324288167) (lf 6124985642184786214924) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1187979) (lf 900814492534374444) (lf 1187979) (lf 1187979)) (node (lf 3959840803) (lf 8265006130714777223212) (lf 3959840803) (lf 3959840803)) (node (lf 62127843418185) (lf 8265096220299510841420) (lf 62127843418185) (lf 62127843418185)) (node (lf 132506990739664) (lf 936825695689637900) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 10256632915856606773254) (lf 918844280247222279) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1581239) (lf 8043681236124437119030) (lf 1581239) (lf 1581239)) (node (lf 135804653068487) (lf 9150666042126304673878) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195139) (lf 101165136986134) (lf 3195139) (lf 3195139))) (node (node (lf 10671579287) (lf 1026943869403299936) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172895966150788) (lf 8265042167208377647162) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12913148743045081579550) (lf 7453115184498247565320) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3457325) (lf 1044931881311010848) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1613957) (lf 3309935) (lf 909835988728627270) (lf 1613957)) (node (lf 11068316686594672508940) (lf 1053958868151468072) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 42336231399437) (lf 8855491103254022799424) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835899593) (lf 7453160222693544607756) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1140957193) (lf 900819990360948790) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 7896161321232462676012) (lf 1499191) (lf 1499191)) (node (lf 114912724066449) (lf 8412724216084984234060) (lf 114912724066449) (lf 114912724066449)) (node (lf 679987) (lf 1044926382947483668) (lf 679987) (lf 679987))) (node (node (lf 12416376969) (lf 1053952273296474184) (lf 12416376969) (lf 12416376969)) (node (lf 1441187618913386528) (lf 8265096208204882935862) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6510256201) (lf 9150639026026098540640) (lf 6510256201) (lf 6510256201)) (node (lf 3178765) (lf 828750302701420570) (lf 3178765) (lf 3178765))) (node (node (lf 1335331) (lf 1080990361923141643) (lf 1335331) (lf 1335331)) (node (lf 127007486189767) (lf 8412679170193105797178) (lf 127007486189767) (lf 127007486189767)) (node (lf 6510338081) (lf 7305586267904576503816) (lf 6510338081) (lf 6510338081)) (node (lf 3350935) (lf 1044946174962384928) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9731907717) (lf 3449251) (lf 891820485741428804) (lf 9731907717)) (node (lf 7449468971) (lf 1080987063388209192) (lf 7449468971) (lf 7449468971)) (node (lf 121510062301325) (lf 8486457146985404858440) (lf 121510062301325) (lf 121510062301325)) (node (lf 129758144512170) (lf 7305631306099873546252) (lf 129758144512170) (lf 129758144512170))) (node (node (lf 14026940553) (lf 1053942377691824182) (lf 14026940553) (lf 14026940553)) (node (lf 1515703) (lf 8634085127377715462188) (lf 1515703) (lf 1515703)) (node (lf 6107603027) (lf 9150548947436481200212) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 7674755343157132083220) (lf 7986798679) (lf 7986798679))) (node (node (lf 102815008776339) (lf 963886877818667092) (lf 102815008776339) (lf 102815008776339)) (node (lf 14161600707) (lf 8855419040162426601526) (lf 14161600707) (lf 14161600707)) (node (lf 122610245066955) (lf 792714906532446228) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 7674611231267590848538) (lf 3277079) (lf 3277079))) (node (node (lf 1417349) (lf 864791188308672552) (lf 1417349) (lf 1417349)) (node (lf 4899528713) (lf 9150620990736868098106) (lf 4899528713) (lf 4899528713)) (node (lf 7181475939) (lf 828755799051681800) (lf 7181475939) (lf 7181475939)) (node (lf 3195211) (lf 909828290939273254) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 7305793452179133595690) (lf 1335429)) (node (lf 26940786663433) (lf 918839882200645672) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044949476249731208) (lf 7896161332227578953792) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638241477) (lf 8191246156226359771144) (lf 15638241477) (lf 15638241477))) (node (node (lf 918813498284261508) (lf 117657073008680) (lf 1044957172897398858) (lf 918813498284261508)) (node (lf 132504104607919) (lf 7822257251347178405932) (lf 132504104607919) (lf 132504104607919)) (node (lf 7449862223) (lf 9150593976835685220424) (lf 7449862223) (lf 7449862223)) (node (lf 13503521126143666798638) (lf 936849886958714892) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 5704425491) (lf 1116994971498381370) (lf 5704425491) (lf 5704425491)) (node (lf 102816283967642) (lf 7822284278442500816950) (lf 102816283967642) (lf 102816283967642)) (node (lf 117112082825364) (lf 8486484176279750525014) (lf 117112082825364) (lf 117112082825364)) (node (lf 1007707) (lf 7453250300183650320406) (lf 1007707) (lf 1007707))) (node (node (lf 10478164998019837231116) (lf 1035945568885194763) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 125907840344261) (lf 7896071256936496496698) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305051) (lf 936845487368699952) (lf 15101305051) (lf 15101305051)) (node (lf 3424553) (lf 1044946174559731738) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1409392645) (lf 3359079) (lf 1044943977012838448) (lf 1409392645)) (node (lf 129205167055019) (lf 1080973869248479272) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410416439491) (lf 8634058116775067467840) (lf 120410416439491) (lf 120410416439491)) (node (lf 1108013067185963206) (lf 7231790286609372577804) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 1695889) (lf 963864887317676076) (lf 1695889) (lf 1695889)) (node (lf 1466531) (lf 8855301941074556616748) (lf 1466531) (lf 1466531)) (node (lf 101553310987325458780586000) (lf 8855392030659290234956) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1085497268139327664) (lf 828747003763834900) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 84023517546408279781031942) (lf 963880280480464968) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1532087) (lf 8633977046484216512566) (lf 1532087) (lf 1532087)) (node (lf 1108007568553951430) (lf 9150593986731289870426) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3318163) (lf 1044942875756363798) (lf 3318163) (lf 3318163))) (node (node (lf 14966579351) (lf 1053965467167572064) (lf 14966579351) (lf 14966579351)) (node (lf 56630687899719) (lf 8855337977568157040698) (lf 56630687899719) (lf 56630687899719)) (node (lf 15101321431) (lf 5682263782215928414216) (lf 15101321431) (lf 15101321431)) (node (lf 3244337) (lf 127555698163744) (lf 3244337) (lf 3244337)))) (node (node (node (lf 319495) (lf 3457393) (lf 936859785516154954) (lf 319495)) (node (lf 11611234445) (lf 1008923970718318632) (lf 11611234445) (lf 11611234445)) (node (lf 12249052438445024641036) (lf 7896125307828606435400) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1080992019110461640) (lf 6125012663782550487052) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 2214731785) (lf 954863185889493046) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957927) (lf 8486457131592242069548) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353737) (lf 9150593979034708475980) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023603) (lf 1044931880505704468) (lf 2023603) (lf 2023603))) (node (node (lf 12416458889) (lf 954875280248963148) (lf 12416458889) (lf 12416458889)) (node (lf 106115288670369) (lf 8855392018564662329398) (lf 106115288670369) (lf 106115288670369)) (node (lf 1549291054145634376) (lf 8855491123045232099428) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3326221) (lf 7674566195271317061658) (lf 3326221) (lf 3326221))) (node (node (lf 1368227) (lf 1117019160754192486) (lf 1368227) (lf 1368227)) (node (lf 127008023109831) (lf 8265123232001670463546) (lf 127008023109831) (lf 127008023109831)) (node (lf 12986944728738600452128) (lf 5903651732698609958920) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3473729) (lf 6494019617145101828134) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1138699) (lf 3219847) (lf 1044949475913236548) (lf 1138699)) (node (lf 1450159) (lf 1117018059967332392) (lf 1450159) (lf 1450159)) (node (lf 8707854109071898132676) (lf 8043744296414825070664) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177963) (lf 720652913575460876) (lf 16175177963) (lf 16175177963))) (node (node (lf 7674638256168252833928) (lf 1116992772475125814) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622839) (lf 8855473077860397006892) (lf 16711622839) (lf 16711622839)) (node (lf 14295916739) (lf 8855419056655101018196) (lf 14295916739) (lf 14295916739)) (node (lf 16712130791) (lf 7453178242589612261398) (lf 16712130791) (lf 16712130791))) (node (node (lf 981886983952621706) (lf 1008922874092453972) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 8338874188302428700867) (lf 8634085132875273601078) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 999920078253867210) (lf 101165405528090) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277083) (lf 7453277323980437848090) (lf 3277083) (lf 3277083))) (node (node (lf 1368103) (lf 963870381587218472) (lf 1368103) (lf 1368103)) (node (lf 5436416009) (lf 7527172407557188288576) (lf 5436416009) (lf 5436416009)) (node (lf 15369789635) (lf 7453277314084833198088) (lf 15369789635) (lf 15369789635)) (node (lf 3375437) (lf 7305793449980110340134) (lf 3375437) (lf 3375437)))))))
set_option maxRecDepth 524288 in
private def p37575 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16c043874123d5218e43187e30fc20d5a8fdc77d0fd947e63f687f790fe1fda8fbc08d04f6034a225c08f08951d8602d80b50ec221f43a58073000e45f28cdc2a501a51fbe05a919b02711d9605a87610eca21f4437874b0fde01c400483c4889f023c22750efa1de13128fac06704fa034a8f9c3fb097d1e3603a878d038d479e8f3844ea3e300e404c51ef8e9e1ea28f5c48d00b60da48f551ed80b647ae1fa83c6a3cb479405a51e9901213028f3c02701a547963b2874f00e51dae3b580b4a3c7016c09c51e18cd210c2876c5d921d9477e3a7880ca34b1d8405a517da2fa082a433c88510ce1b628c2c6b5055d1e6602d91a510561e641048011000e46128d2c05b0ea61de48d251dd8d6a0ab28edc24d055146261b2848f002e02d48c487368f5b20ac3d6518b811a462a3f3c86f0fcd1fd63eb87f4a32f465c05a47638ec602d2876c0b5098a43b43b0519383be464a8ecc74f0eb5475e2c584f90b5e15a28b3c06722cd08b6042822ca3ab08848e9c7a110f14746193828906ad1f3644287cc8f5721543d551cf81de098c15451cd811203bc13191b6a39721d43ee473f8e7e20428e4c71322e71ca4439888511051e8643087a0a2cf09f48b9481f910a207a894c291069d1f2e3e5888f22cd21d643b88748ed31da405a4815910a20523d2c7a522520a4a8e3c34f0e931d243e551c586c245de0769176a38703ac3c847a7845e02d48c487a6a38321f43d251bf83b218ac107479590de1e523c6c78d0e9f21bc3a751b980be087c8dc51bd80ba02d48cd813ea377223c3e551a18f4e468414a51b9807601ba3acc87f0eb11eee3dd8294a1ab1b6439490d510c9460636c9181106546de027809ca357021402f81d9235608bc3c991b590fe1e9a8d9c05f2355465e3b0887d0ead1e46044804501391d063fa873f816a1d043b547358f221e6439a873f0e961fcc8cb51b18eca02d28cbd19700e546be05a83c70eca46b643787eea357076410551a986d214bc1e651a7820e46628d2c06f000a04da8d1c04922050a5e14b80b4a34321fc3de519f811e1284069519da33602d28ccd19901691dd64378774a3371dd44378764a3331d9c8908136852f1da414b87c18e7e1f028cbc009078d45de04491768ee321f43b8519580de45e605a91790e95464e142806705c208528c8c8550efd463e0d48136a31b21f43c8477d90fe1df28c5c1e104951fae43e87eaa31321fc3b1417f811605fa8c3c0bb05511dde3bb88550f2d461609b806f23071dc443e874a8edb21fc3b65181911e21928bdc08d22f544460479110a2ff1cfc3cc484b910a212a8bec799016a1cfc3b4517b8506091a0c1c08b0222060a3ddc0b50f7645e643e8760a2ef013404e517580ce0a148b9c1df042945c6033828503be085a42fc6ab0e8b1d1442f440f8096103a8b7c08b030545b61ce87c98b52146a3a3c7470f9145ae0978168a2d307a40f586e6a2cf1f641a85165828e0bca8b1c17103351d0e43a87430fba0d3a8b0c0fb03a920be15d82d48bbf1ca42ef882f110542fe38190be85fb1c0c17e8718a2bf445401a47498e921f628aec1e1009e07f28adc35105b645663ec87c3911e1f0a417c885105d45561809154a2af0af48aac12f05a9454e2d1872ca2a3081416c486990d21b628a7c4dd0d75207640e888f0f01453608b86e6a29703ec1b05149904a20c43e95147911e20728a2c64f0e29450e07c82a8a2831d0c3e382daa27f15a489ec6d9104221dc434513ba2721b9a14fc2a7053e034a89cc02f0062183289bc283048544d6140824489e316a434683a908fd139e27380bf09e144ce00e8031076144c618f912f811a07841418244a25b14e4298811a8a8f0dd42a3512b811e129c1ba844ea25321f43dd41bf895606fc29c85d0a24f0fcc710512580d20f8c38583e0800300240028001091e0fcc29683c50272448e3f8912190aa1dda88fc3e3223b18c431a86e6a23703140658034a2331bac30a91178e5220dc43b8886a22b078c0f286e6a22701a425383e0a22312a4227510f821e1432886c5a70909442e36d86e10a8544260da85d08e371bfc38d482790fa209a883c5a70911441605c80c703a9440e031841300f94406348872ca1ff1bf438c50fd8bca43ee25284eea1f30abc87bc0cd03a943d603180f500f943ce031841100f943c607c835f055d43be3f590ed90fa2022875c12503e200d22a3c08f094e111a2a0c5470dba1502874c5e70e59439e2f0872ca1c7023c1b790e2a1cb128c034840106da0f8a207c06301ee103c03e50e388c2128422350e1894610241f050df8a0a141c86d50dd8e520d3c44188850fb5436e0fd81f5006943662c7871f084e435e2b38729103a43564478880a1a7079c12150d18dd21c4c30990cf90e620d64428834a19b0954865c7290f6e218444450c98d22431e2d3872ca18b1c7c2c784270ad9430e2c58568a183133427080d2a17f0bfc38c50bd823205f2695c6e10dba18fa67accf51a12153c6954cf58aa6156467a50bb86520c945d54abf86520cac55f50b989fe140401a50b7851e1ab285ac721056a0c8418850b38b161c7c2d784f90acd42c62ca845aa15f42bc2a98555180d42be601855d186142b68568b350aba2d92856c5530aaa2ce2855cc391896154460850a9851e0952853c2050441429625b84bd19bd) (ReplayFast.packedGroup 6 0x9bc0ad924b0f2645fc8da8753045e46e403a8193049a0ffc05084751ded492e07681d904de46cc3128ee924931d2c8e09245a48608ba774c0e1237201d40c983ff07ee3bdc8728eec832703848dc806f007a3ba200bc01701b6064c73c92451b6d491e1b283c6a48b036c0af8e9c8327005c07481931bd63f4c8d18fd68327035402781932487093404e4193a37e064c0748e23014e03540ec826f045e1ea43ba8e131c1148c604f923103a9384e0d9835b02b6372408281551bb204e42958e25078717940ea429589460fa20c9c0e902be417c8d19062831f1c1c3984017a37e07640428295002e361c6c48e7904a2064c3d2401783b2017c1378085031e36dc128886f045e18943d487ad0eea48dc0a68dd90352041c09c87690a4a0f0c2458e1b07d20d8c1b680170082384a0c9c191032647b2920c7e10e51063e0ac815f031d36a626f86be831f3a7412881d9010a063c3d24295852a36a46f5815d1f7536a60ac815b1c110a568df81d9052a37ac6d48791234148fe26a86bea34309bc8d0822e9b53470c0ec805f04de0214126886f045e1eb46d4876903523c340ab8fba9b531a647ec4295a37e36a414a8e08a47b0db420183b4852b03b48db8294a46b124c7144dab8fc602d44049121098613042a881388f7b1a0c396429583b2017c137808510de08bc8da87ad0f7a0a540aa8dd903521da434c8e289b531e448df81d904de08bc3d4877502be01140768ee3020a418c0a9807d1e62102c0d481390a5a415a0c7c32906a236a46d58ee30fb6063c418521b8c3e0ed290ad1470acd46fe8df8fa924363fda903c26f010a0a4c3d287bf000e48163a7806ea3e70db41da51f1845e47bc03751bfa37e3a1c7fb815b246947b639487e106a1478e0ad8ff6a3c3169c0ea437386e60dc437351bf9fee013c1ad80ed0366027404f81d504d2431a8d5c7070b7e1cc28d4d179237146964028886a32f0b4c76c517d8a4a0f9a893c4ef246213aa3c6c05b0f191e9613787a4a23f02048cb50f980be45f2875c069223d1d0624a87408e6b018439a50c3825643aa858c0e323e542ae04391e0a15301848df488f892e46a2446c0f921f1222e85790aa9113069490a476780c61d9a442c069240d220e034920490ff06948f1487d891e47b243bc08123e121be13a91aa90d30ffc893407380b601ca037c05b00dd01c602d807080eb016c03a466f8e3a19ba336c71d0cd919ae38e866a8adf1c7c2b7456b8e3e15aa2b3c71f0acd082602f82088133020404c422f810a08ba0bac08302e90f2603083c8878f01841e3442d810e10b21e2c06107890f3603083cc879701841e5420f80be083a105c05f0415083602f820c827f017409f413980ba04e209dc05d027504f602e813c826f017409b442b810e10aa217c087085d218625c90b08a2b1bb428a4231810a08c2218c08708611c4e374871286231c84188456d8e3e15b22b4c71f0ad1216638f90c2862f1c8418b43158e420c52189c7210625215e19390a88c2b1bac30a46118dd61842309c6eb0c25215643b8868908721dc42147c790ee1f1a3cfc8770f3d20de43b8836906322144414801910a20023d9c8850f651e0e44287828e7321bc39c47e390fa4692399c87d0e651f863f187e08fab1f8c3ea47b98fc61ee23d1c7e30f451e2e3f1878a904b20c4412481990622062402c83110091e264188788909f2184427484590c22112401c861100520e643088388e7b223c39e4849911e212241fc88f107d1f5e3eb8858905b1f5c41648118fae20423f4c7d70fd120ae415885690532154414478f90aa1e3a39bc87f0e6d1ca64468728910f222c394488391061ca2440c8810e5121b6444872890d7221c39446d990da1b62432c86b0db11cf643286d8802f1cf400b473b8e76005a39cc739002d1cde39b80168e671ccc00b518f820e01748c751d78e3e475a380c7010e3144d60469134a26f023489b523b80ae43ca870c06921c143f607d90fc888f023c22340a581120292050c0890141085603382148893023c224444d811e113210ec067043908660338218842f019c10b421b80ce086a125c08d0495090e0468242848b02341224247811a091a869c08d21a50926046824887c701a41f1414b80ca052a04fc089013d0276044809c81470224051407d80c601f285ec08b217905f6045817c82f7022c0bd4181811606021f2c06907c90f9e03483e687c301a41f051458dfe4512889c375222543d602490f4a34703dc8d147a58f4a08ba91cc18b1db148de6e4818b1b6d48d60c58ed48f1b17741ff878ca467182401a47b790c21eda8dcc0e1237148c623c90e8a45f07f4916c68d0e5948ae9158187030a390a915ce7903163b42914c1571f09489e7dd9225830a3b8a3c8c0eb0f21488e73c8fbb03160b4c768522182be40623c8c24d0f21487e0ae8ec4a43b057c7c251b7811246da3bfc0830efd46de12691b6a43706141698ed4a4330b4c76e43e980d20fa23bfc1750efe08c23d5c68504d51dfe3d5877ea42f40bc10f8e088ffb1f5c3fe5215820604da909c031076d484604581bb2405483e0858034836306c4069520d83be07f2905c3d90a894826031804900f91d9e328807c816b1d9c05a5207881601f2902c0fd0946034a901c0fd240312940695197a32e02628ffc6a7098147f63f5874a8e83)) (q (ReplayFast.packedGroup 6 0x9c40cb80bd017603c43c6905e832f087c912804d03460394921869880030114075816d0346005c1e0819700fa053c79890630826102c82f800120ad1a660ec808504e2017c11791a110de46d43b1869920c9065e02280eb002e065c021807d20c6104482843c1802e37fc39c816d237e005c3c883c09bff005c7094739829e3cc21e0c05f01ca02140d1827103b208bc8da876309161ea43ba810702721ce429283c106c6415c8708e2907c1065e7718017802e065c7bf8e97031648620cbc017237e09c40cb80e5202a3dd473481d904a208bc3d4874f1bfe39a40ca921ea02b061c0c282d31c853f96352865e9f6b03dc8814f1f8b52147276cc1871b6d3b460ae922a832f46fc1388017032e3dd47348f5d03b2094406d822f0f521d3c0af8dff9bc6087c01c806e832f005c0b68e911f5e062c0ad8ed8802f3b4400b8fed1efe37fc0cb8fb505a6488a77dc4a307c13b7620183e0832f3dfc0419015036603b41ad815502b63c9c76e81a90076065c02792308eef04e43bb820e8e77448439d4d879b06361a774c4a309d1361e07691269b071abc396419784ea017c82180e3032e01c43a590470fc5065e1ff9042802f3b4400b8fe51bf6465c7ba8197030a3eba0cbc197204e03c47ba80e1010609c402f81b306b6055478f81a923721d2c3f1902b093e0f0c814419781c23dd4041827100be065c7d781a323721d2c77d87e2832f03847ba808304e2017c77d81551e3e06a48d440179da246fc00b821f1bc605b41698196896703c423ac477013d065e6c48de2802f005c07891bf1da2065c92643bda37622020cbc01701e246dc8df8d87032e054402681a301e2490c07280f103b2017c1378085045e21bc8d087a9236a1894352874f0eea1d8c03780750916001401e83eb077a13ac23a8f3b20de45f443f419781e23ba200bd1bf1da212cc0768017043e378c6f5818505a6372200bc4b301da46fc7688017249236046c18de3248a076413791b90e9646348e08209045e08c412782b5062646ec0cb8880a49312cc0768017237e361c16981a301aa02ec05e826f24a21e363c683ff069601d4924874aa3d30db41d84dab80660eca00bc0171eb912ce8df81d900be09bc76884b3043e378c711804f02da068c0748daa896746fc0ec805f1da246dc07284b31bc63e6c8f48ec5009a054477f81a524a512ce8db91bf1b0e013c92a81512486068c07281d900be09bc042822f10de12cc3d491b50c4a3d243a787750ec6041c03a887f09160ef41f5852507ce421a92ac1a301ca076402f925124a7490c2595251830a3bda8dbd1bf1da2005c6f18f5d02b63ba68db8ee8a49f44540fe524d9bc647a4922c2d31d8947a60ec826f23721d2c8e0804f24893be61ff8074896709bc042822f23421ea48da874f0ec612cc03a4ed1a49a47a476880eb04de46fc0ec8ef902be3d740ae81571d8a1e4477f8103045e06943d48775027214b47c9840924113be6768804501d605b403e815d0826061477c51bfa37e3da2768ced1249b3dfc0af815d1f6a488e0c28edca42f14bc09f50478926411a768ced123d33dd40af815d1f5e46260c28ed89f9b1f8c8f44efb892640aa776c7d50db13b4602280eb1da23da47cd805f03b201f40af81571eba3bfc0d2879101d209bc042822f236a1d8c7cf848f08163e4a768c26f010a011407591bf02da017c0ec80e502ba4914145c1a3236a0a2c3b14e2981ca09bc042822f236a1d8c82f848f20ae102c8314e13a44a05b26d5c085246a1da43d692449b0f46fc0b682d31b0e03ac6c44d879b0e36260c28dc89b0f0764137804502ae491407281a300be09bc04287a9236a1dd43ca87632366122c312828b030a3aec08381390a4a14b4776840907cd0a2e0c28ef709263bea0b6d1bf002e05b4911821f0516056416992168f4b0db41f4428b85163a740c58ee28517057c91b416d843e076402f826f010a05b46f58fbb1fae03ac022807d02ba055c8d1923b08163b447868fd31f863f3408281a9051505b60b680ed03b2017c1378085242e418c022815902a601f48d1923b1dc63cc4205905f20a204140d49057051703a4021918882db087c0ec828b02b605b2145c0ed04de029c14580e9045e1ea43ba815f1c26388a0b6c35b01da06cc10f815f02aa37246ec804f020a05b49188e2282db06a410f804f01da05b47144193857a0c7a0b6c1d900be09bc04284930d4e1da46d587ad08a208bc12680a0802f46fc0ec826f010a005c070816d0326361c6c48e7904a208bc3d287ad0eba21dc2ce819123d9492e2498eb2a49307648c691c1041208c416b91f186120d220c9c16d002e03848df81d904de064c0ad8e9d04a200e48f8419382da005c8df819301c2076402f826f010a055477482511c86395c082803b237206a43a587e30ee24634399848b027246cc1b185250a5a18941f48ea69dd30764137886f045e18943d4874f1dd1064e0ec826f1d3a3b8c12891b923de08ba0b6c19302da0b4c7dd416d8326005c02780e1237e076402f826f010a3b448dc874b238208bc118824d02da02743f180f1240f3f4c2498fd88327005c0c991bea2ef1d3c0394193836603840ec826f009e064c9249177049a481c117834b0f521d3c03a80ed24620ffc82f52498326013c07681d904de3b8c92491b88327013c07680e103b2) (q (ReplayFast.packedGroup 6 0x232412c91978d0a46268cb88c8a113021c042908890a3214c043808110a2213c40291890d221a0c34688c913a6272438e86eb234321b48cbc323064e2454198893090a7021c04080850e4e16544b686910d061a3446489d3139217dc33788530f7209628c4c96d230b12e422e517d81060204883c329220707140ce50f3894a13940695099810e0214343867f1392274c844c5f70cdd419627b856ca0c3017c3f991ad22fe46c4006820aa0bf168c2c250578c5a2114432505180a2027a823c44b089e0dbc88343c381f60f0a821c7590fd940de1e391fd00e540a60d78ed4a03306d407d9200827f0174297888f224604fa80ac6030ce9036e06d8457008202627e1c0db08ae010488f4fbb807a0fc41e38fafa3fa01c2759c3f707fa40da73cce7908b23f0a753ceb30c563a9a7d0c27f06b23b8a7c2c045013d3dd604585c10b7a034c7aec02302f93bfe0db811102f53b6634884869dab15e485e4ed1822e0af40bd4ebb81ea48ea758c61f076e168428e4eaf8a06167c2dc857e9d3b042c713c1af02f538960fe8e23857e0b526fdc0dd0082116404c416d8d0205b26f5c17b02fe04642bf4de38c1648ca6eccdd90922126c8434dd9a132123c8444dc98c1a1b9a6dbc3e908311e9e3848730851716fc2f440a986f20ddc373400180020a2c05487a71bf6035c8e68e908f4f02a43d38db702ba40626dbcfaf23123dd23d3d22101530a2c05480d701c6037c00090291cf21e9c7574d89905216d23d3c35d04fe3b8c758475d86e60ec2133c4a307c502a614580a91bc6099c90e8f5d01ce3e6c02280d522063e7a133ce6901b23b42054c28b1daa000405482670eba36dc06c8deb1b1238223aec15d02b21e9a133c0a904ce382413f835902b637ac073875d1c45099e02680d502ba3b6406a8eff00fa104c83140a98152099c91b475d9dc6389a133c2670eba1e9e74e80d91f751d7613387a71d39099e0af922a8153029c05480d50eba372475d8e0903660d74082827f03b205546ec81d505520934133822f0e5a1ea42f187751c4a14ac09c4f3190aa20842b3475d81aa3b643ae92269dff3eec073905e9db3018c044827f0366034c1ae804503aa470c04f85a704ce132423f90f30d6e0aba75dcdc9030a37aa258c27f01f20d74154428b85164064145800105a6473474892391ee90a2e76a805f000202140ec8275051609fc2588ebb1cd200e47cf8f8506b23b647ae8ee31f363cc4038874b238208c41848fd51dfe3e840d290149dc703f48c24ed99cd200e407c90f105521ad41268f31045e47bc0384ebb89621d747c244b184fe12c40d081a303563aec7dd906101f20d7415482650e5a178c0ea4ebba39a3b8c25881a9239a055472b8ed91d753e7625583e88ebb0d647ce44b184ea076402f91cd09623a74831875d01f2415a7ebc40307c51d7613f80851fae1da43d6822f049a1d741544fd784fe1d7415786b520be124c832475d86ba415a258c4b1017603f47eb9043030e1d727ebc35904fe02143b491b10f5a20ac3ba8231045e0c241268fd506920aac16b86a5231e1a7c7a5475d81fa03e490344b186b209fc04282a9055e093411787a9236a1eb43a787630eba122c823803910ee01c422884b103160fac82881871fa61ad47eb505182b63da477b50479d621ad4821d24b1d5d3e7613f91ce9e630ffc7cd4ee3a4560b4c82b8e9c9db30b4c7984ebb83163aea762c6830cf512ce8ac834e85173b54000828b1bc6411c76c80f500c609fc13a81d9010a017c25982a9049a08bc8da8763091648747718f9d0382410c7624ee3893e3e82762cec51eba034c04481951cd13b660d28ed1a43a3d72259c3591f090a2e14580f501de03e476c428b851612cc6ec8e0902a237240c281551bd512ce70484b31b6e36240c38dea9b13056c91b44b386b23b446f581a904ea0764042805f1b12061412682671b9208bc02691b50ec648d471184b30e593b460d4827f04ea0764042805f1da241443b14ed18366022413f848b246a034c711801924610a2e1458ee31da2415a893c5fd0c45415e0c38fba9da302447684ee382be1e9e0c581591dc50a2e82b828b0f4e053c9154fd5837a09fc1ac82e306913c3633f86788f4f06f413f827503b2017c0ab8fbb03461e9a145c28b1da23a72145c28b1e1a09fc13a81d900be36243d3824d038208bc3d487751e62041c09c852b20c10a2e022827f04ea076402f835902ba0aa4157807d049a0a2c1174f0d834606a4786428b8f5e20441f586a5008a021404f845109aa0a2c7868fd3035213043d3849103823f5282bc153036609fc0af8f3104ea076402f81a90f4e3a72828c2a9236a093411747a780c6021404491c301a6093424587a69db33b646f55047a4523bfa821c15d1f0906c603281b09b13470c04e8deb009a36227d4c6b30e593da607c84e909d61acc8744ed59ed240a4743818703163ea48f18ed4a05715840ba5029a39a000280ac4930fc53dfe0e083489c5316a43964e138d121cb26ffc32f01a521be13f81c124051e46301867a8f1b13ec8b647398bba12fa00bc3650789000600b8001205d1a66084814a8003005c000901887830dcc1da42f185e20ba43734197895614e41f3416d8bfa19ea000c0171f0a00040c3816c8003005c7c280171d3a05b48df80170002382410f81a301ca) (ReplayFast.packedGroup 6 0x3040a5813323b23abc8d592b9025e4b0c95751d9a54e476495292cea55305c44d852a580520304952814b1d5e162409983250dd21c8441887290f8a1f54189817125a2239a952c30125513abe047808b2549231e04788c31d5e231a969c08f011a19e2968c6f505b54b262fb8612a5831c849505141826645028ecc0c10052052c8ec92c113a64b2496792cb25654b3e06180c106914b363e687c4a59303040618349018200a40a592c92597074495b52c9818200a40a592c113a64a9c957813325854b1e3a3887aa58b43d41b052c38dea0ad4192914182e20c4c8a087cea5830304014814b23b24a9c0a692b7257204bc3748721255e0ad496052bd8dd21c842c5832525794b0619292bf8b224af60b892bb877a0c4a95cc12f25654ade2df85eaa56b13bc24251d9811e022c281858490ef00e403891d910ed4ace4bd855913514ac64c4855913814abe46f855911d54aa615982d4a54f2344060802902964aa4380891f0dea04cc95388b30e2621c43e182db0daa07e48688912a55b030c05b82aca54f46ac48885970e02247c1958559121604bc37a92a6a55720d441886cf0c2506369558e3d031a398a955c19903223afa954c0c101860c041a452a78dd2156448591b7121a1c7c8e452a58a06171c2c352a38502079c10b4a5584fa4a62521ca5514860e1c51852a1845622048dd8310a53f07b40f786e6a53b1b9c0f7831ea53702141378768a533077c10b51f9892a0da41e691f908614a5e07e84ec9faf0db47eb529581f20d7c154529389320da431583cca52318ac1e5528f820e1fba946c087092e1f8a945c5d70bba38aa944c5d50b693f1e2ea85dd1f8d4a1e0dc831d02f54a1607c81b301a54a0e2d384690e594a0607c927f836a034a93ec6b5094613aa93dc27b04ba49e60f08242a4b706cc92d52778bee434293ac615219f433c389526380ca498a939c5f70c2149c692a80d301160c7a937c45508a638fa936c327051e4372935c6ab24d31d1443c52679f5e0f12932c67d0d06111a931c0690a81498607d80ed1c89497e1fa83ca8f5f1f5c3d7525d8cd210b292dc27f0691496613f82a8a4af0ffc0385255811a0a0c0695253a256151c928c6830ced493614282148637045c18d924b8b8e45ba924c103020e38ca922c11722dd1fbe02e87eea487015c01a52398c0a48de38686e6a46b034405f8217003e01f2919c1b70222052a918c4ab07cd481e2539206a33b06948ce813ca45706e418e828306910ac618e913685570ac405e82aaa4530ca45ce52278bea184a912c5a50e59488e2d2851aa443140c2c0521f821605ea18ac7290faa0c5290ec4fd0a35486633f872ca40f0dd41f151fd906e21321dcc6870d7d0ebe1d78021077147be43687450d59478e1b783b0a3830c1438c51bf86021c628dbc5a109fa14728cdc4fd0a41465e32a8622a3130ea4290517d8746426627d851ea1130e8c29149dd89be17c24ebc86d109e19ba4e9c4fb0a3926f611d831e935f17f433a49878b4610f42bf47898f12221a4b6c70f028e150a464c6c90c21214e1c086108c0318042ff80348d872124440456f89fa15fa22ec96d130e15bc41187b70102021422e89d30d0a0964464445d8d8626f442989af0b3e16f433389dd08b9272636e857e930f1b0c4de8853135e167c393845c92db1b0c4de8853135e228e2cf872c90a725b439688530ade208c42788a3139242248cb89d29147214c347918890a725b442989d70ade208c427909913a642244e4872d0d1e228c464496d8e3e15bc4118803104a1b0c4de8087010216242d385a512da261c376845f07162724443832b03f2232284cc85313ae1cb44518685119141962d387bc914715bc41187b70102021412b828d114524c614e919a91271bcc3894853a0ca214c36189bd0b82170c2b78823109e42643db889300fe020404285e10d760a1c14f8931065209fc06982a504ae2322832c6c3137a214c2d2917d130d214e2b788531045267e2c69064922b472c1a84853909e4264396456f8d8626f42b78853122a27743de859d12d915be04180870b5a16f42df89af133e13e42b749dd93a616744b687310dde1bf44ee871310e6212c8db49158d8626f44298915135e117622e89870d8626f42de917d8e621c1c37e899f0a9e277222ec6c3137a16f427e857f22fa1bbc37e89dd0e2621cc400845d12da1b0c4de85bd0e5a11942f451b7a11248b44e4445d810e020422e91a9895e17a28bec6c3137a254e2de8730922b1b0c4de88530106021c832856b0ada261c2d684f309f2267c383853f0bd2439428d48538106021c2c4859f0b4a26bc83289868f0f08ec33b46c38d861e1c403c5890e591e1e361872d10a624c40418087065245f43c387810f16200c8a38807135e1c7c2b686c50e51201e3618087010216842d1898712da201c22e845f13ae12bc25a838b0d6e254c32a89c890a7214c1988914a343200c4114853864a214a8c2c2a30d75214e3908083010a0c5404180870fa61f5441287290dda1b144c3856d0b4226ba361c8530d86275c84c86870cfe1a2c42489c913a61bac38e9189110121460f082448d87214c42886c3100e25b4341868d13a642244e44807810e02048c246c3810e0214401880713921a3c34088c913a61c7433786c32341201e40387b90102021484489d30d0a)))) (q (q (ReplayFast.packedGroup 6 0x23444a82ad051a3a4c12990108d2f0e8c20d42b98b22166c15c40958602000403f891f0dd2234445980950d66244497d869710e61b544188089011a40741298ea08dab1c742b289188d67000404a8301116602244dc8907012e3a8234bc5930b160ae6485914112190ade80e8ea104a240ca04ac30100022344061801b0056085444a8095040a245c32581fc812b22cc0478089003602340158fe11d0a3fdc1288fe90d621ad40fe861f09063fe47f98453120d024e3348ff080030c0487f80950126000418088cd056e169c15c92e713690ae64668323056a05c42c8906525de278215bc089011625cc04b92f9057226d204ac00100fe0c0404982b5012a0adc8a089b5119a25cc044808b012e0ae60b88e62856f271c2d482b70f7a278215bd141136a162c466822b228226d419181711af90256000807f119a0c8c4e38093056a1c844c786ed0b26025415b82b925422782214c64d0c45109637c85f921a90ae6047808d0d0619ec2f9860321aa1be44ef42b7811e022c27984f720be26d204ac00100fe233404a80c5016e13b42b289e112e6271c4c7822b06461c8415c8229812e096204ac301000201fc4668095138e023c046822913ca0adc0b686551182278215cc5930dda432a15bc01b005607f2114c973131e023c016801b011a12e411489e102da27441db838b20a508a6115901a812b25cc4c789c7018a02dc016801b012a25720cfc5f50dd64352090c1211cb2114c729412188aa115c79e411f8dca0b5204ac4e9076212d41c290528127000447f807f860243fa000c3010d8222c4429800111d61acc03f92f911cd01fe46f859b11220c8c3748721011201fc046808b02e213dc39488810f16451c424899f0ad2024c46d8097084a3984726819f033a08a4090811f0e762222049c49702e2237c2cd88910646022403f808d011626e42d388fb1d3623dc11584291cc23bf46be8093012a06b436a82b9056e19b439b86970ec526e62d392ec8d6745042d288e702e20224046808b1ee2398c115809711ee1ef446d40019162214c00091410d6626e491289a8938307440b149b98dd216440b882b506461c8495d46b391620ad419186e90e424afc4298001228226a40e886b2934313ec2df87070a851ace3958301018602dc1b085f10d660ab24c4c1d106c100064588853060200044c489a112fe26e42c892a8937308ac15a8323256635f24d0c22b056a0c8c044808d0b3635f44d08e8d030e07447d649a186460ad4115859b1afa05c44d48eaf0a9e26624c4c8b110a60c040008989138226843de8966934325fc047808d138205b44dc8089005a006c2288097134126264588301000202240458ebf13123a6c4b080971cc64ace0b892a9a5ce25ea765c4d30be13afe458859b25713a6e047808d02da0224016801b0d064c022b2c67f25a500064588001056a1ba42c492a0800322c442983011d36169c2cf85890e560ad419187210112022c000896f25523b2a000c6f50dd2030c0478089011a00ac045816d0cf617cc301821d00023afc04b886b21aa398c41b856512f626b4859c38b0c213afe4b090d509ee258a74dc5890e560ad437a83230dd21c84047808d12fe3a6c2d189a909ee05c475f89c10cf617cc86a4ebf856a0c8c9774e9b8602259c04b897f011e0224016801b011a022c7468e6304564bc40b689b913430edc1c58e9a93071a1c39648d7884e42ca429c8b106461ba439083010d82165c2ac885311be1ca444091410f16451c473817123ae238c27d85970aba235c8b688db012e067c0ce811d0386058a429c5590ba60ad4429855312ee3abc95e92b290a70c04458855913421ba42cb83230e42260c43588370e521f5415a808f011a450418981710aa6264c27d867d0cf217cc39588530a352686374859706461c844409147056a174c75f9141256226c495491d70aba2682958c2b525413afe95089889307174c374808f01120234045855d0aa63afc4d0816d1306253c4cd914109f626b48b6817112d63b2e04b8e629d7f0ad42cb92a09343022404592b11342255c8a084fb255245b497a8e629187180c33e48c184564072458c8b111862302463cecb1d7e061c71e48c1917a15642cd8325260605c4463854f1181230e8a088c311620ad437a832502e24b92982c59125d14c0e15a87210dd24aea976c68925d94c06243848509a60ed297fc089011a0a8c96e52fd8e5609aa97dc6f50e25482e385920aa5f3167c97352f78b4a274a97ac09712dd4bce394878b033d4b96972831291e71bd437888f2a5e34aa42d0859f25614bbe1158d7ca5db023c04484d909094bae37a92e98dd24722973c08f011616f42c152d582e24b52972c7cf25c721d438952a7884e159a8a0c08f011616848a051d98bee08ac213866ea28313f42c24f6584563d92360d2cf0602030495391d90052052c75787210e0223fc4da8325056a16440b883130faa45043608728a2834a9c8ec80c10052052c380832511fe0ad4757914113694b8643687450d5135f6390808d01160c5c6be83bca5bf1a1439652dd8d1609aa3e8c84f0fa1217e42f886ca5b70c1c38052d990da4b5e41c8610a5ab08147b552d1811a4b0e044826b016e0aba935d26b0e254ae637a92af8dd21c8419191c8a54b21cc38946c38d8619b2950c72106464a828ecd2a70052) (ReplayFast.packedGroup 6 0x385e1fb92ec9b970fac74680631c2e0fcc18392bb1b95385e1f58e8d00d237a43238307257537a62d6926300d201940318de92516375c29589949b970fdc71641dd9c2e0fdc0ee447983b243e20eec1dd1b96385c1f5806908f20ff41ff907125e24162839c275236511e670b83fd1b96077483985e107d601a423c907520df1cb47b8c0cb017211cc8ad84ea88f3385c6e581dd20e617846c18e1707fa372c0ee90730bca17841f580cb019202e403484eb26023f0423c8eb322020ab223cc06900ca3ce40d280df00d2019c7ff82710172032c27584510192016401290770e5a3dc4348868308f241bc1228ea30932407c01c911ea60302e41f580cb09d6372c0ee8e1720e61784239872ca5eb2494147898aa5cb15542a6898ca497089c85a507387d6032c05c806907fa0ffc8399095211e4b949254e179b9607741f5806900c6385c71592f51c3a0fe49788e10a5eb38ac03183eb07e60fbc70a92f1a5e2056c2f852f1804e006428c92ef8b4e0ec2715c06900c6381c1f98e0a9c2f07746e58e1700ca018c2f28e2b02cd4bb6034806325cf38841f78e189c5f1a2c3964e2b85a607724d1c795041522fe4d18927051e22fa70bc3eb00d2018c70f83f307de38ac70b8e2f25cb009c00c84710a320ec2717c06300d2387c1f78e171c5e0fcc71583eb019602e4925cd830e5a11cc275511f84a2447a916c0c901720aba7b8c0cb01721abc23284ea9de3009c00c83b50d1a0ec2769c4eb0d1a19926e8c02700320ed491683b09b9b492c7f08dcd1389372e9258fe1138a372c6e6c55b12f9372e09781dc9b8701a40338f71200d191e1ff909083bb077403480631b8e191c6dec3ff1ddd191e031806903ba3bc403286470bca0582323d24b03ba191c03180691b8e019c76983eb019602e427786b51b7a3b6a0eec3f703b936f610f88a083bb492c0318dcd1b7a077403280631b9605820eec06300ce370c03480651ba218ac4dd870b0c921b842a241db83ba076c39e52d38e7a21c26e5c5e51b830fcc6e54dbd80c637340328dbd24964b4c6e083f30a5a372c2f28994a5a7018c03281c302c14afe3f891ad224246c40058138a57b1b8436d8544a577032405c86b10cca1a3c15652b99b0613ba959c5f50c21191e0348ef28c87191c36d8642a55316a44e9528f9c6a0694718524b9fc215742ab8551131a36fc4d2521b87ee416a909c0270032486a8f1c00f079946968d28f5b031639da8d2c195030a399a8c4c4fb0b5246228bbc43d0ce9456e01380190d121a1c1d94def8e0a37ba7aec1a9251d377e0638f5c9b7f1c1c75f4db38b421cb26d8cdb11b8236bc0c38dbe9b6336c46d9818b1bbd36c60ca81851b6140de00a8007206d26764d1864f13393abe7578898a27f0c0c816c6fd0e2d3fce347872c8e2b1bf438a4fe1860a43fa7ddd10502cd3ede1b28fba9f5b249c14889a29ee301a4033806307e60ffc6f94efd9dfa152c2ab893e9dfb251c2a689949d7f01a403284fb0a893abe4c2820511b93a6e47489bb040a22824cec99d11c2081444e4e8d819602e4277868909d137be03480670c8d272e4e58dee9d0b09741544e5380ce019415d82f29c9b17ec3224d9380d2018c703821f205935fe3a887f107ea0f146bec00900e11cd639a820a9af706a48ad4d23a2b20d4267fc36507de0f125edc279041527968bb880c93bf0084013802d006642e428f47e78fce1fe24ecd11b07c5275631c929893973edc10f8faa93430dbc22345798af245ba48dc3312495245e8b482149227158c0ba49118a0a24361be86e6921715ec2a3490781d601f23e9d1ab0fa523fe0e984db0bd923ee07d85ea91e73bfc2a148eba5ee4adc0a689a091cf16442cd8cfe8fa71bcc37787d312a6348a3e9c6f30dea2db436686cb11ce30dc19f8bdb064223ac2d687d317b523ae37787308fa705c418987d3104a16442b44823909e208a473c33716d9237e032806303a2058246dc067042e00ac06948d190e620d430848c18b221c7c15a8171227d22ce2b4881d033922c6382873091531c3c373429588360a5420f48a78a3a148c27f83b2914b0bdc4174895870e1842448c4fd0bca160474e91b6885317ec2144889900a20ea429c62300ae478a3c8c595234a21821d3c6950bf219aa1cac395074e00d23c5c01d24251cee193828904b51c6602880a48d67023c0468790831b0c0487f800125fe06340fc865c85733f847fb86691ff90636061802b042a000497f8301031a23ec454825313b106360008301011e023415c86b3031a2294453869520d91ace47980010602023c04686b3203a418c3898873106a1c644ea866920d91c66047808d02da1a1433d89cb0dab17cc30946b380020c04061802b042a094c836808f011a1a540c688f68573030c01582150602277c47f88ad04a708147fd418d8d0a19e204ac00111a20634097809500fe247a04ac1f91226242c37a80950be643420c6c00105722344180808901160b5436f86e303f2094c8a0890d0e3e1c6448f86f5031a4ba2129c00112262344180890b012a1c6448f4095811e023437a927521a20e2c2fb890712321a4433d4001800201fc48f80950602234437a86c10e260ae437a86e9011a022c43988710f86094c418871f0da61c746c98d7b1afe0b6413a81d90352041c3bf4253923622cc06180b70112)) (q (ReplayFast.packedGroup 6 0x3776689838b19cd15e608c85789bb703ac7c24dd784ba187c6eac1e103f9374e2c891629ba31b9c1b98dcd8c0e00d26e5c36d1df510ae1b38453085537160f39134923706e418e828305c604440a5834922de140c48d8dc18e0e14fa5edc7a7069125f63418609087619d246fc2a90d160aba468c8d11846153c62548d18a96154c616461b8db61b848b4827d042d0146028809c8a331bc42fa88d10e2511d623a897d0aa625d223ac5590a9e26520adc62b17b501660ad80590a32186c1fb806500c604741f580671ba60fcc1f78ddb1baa37747b8847511be37046e24dc78b5214826e1c68d218d36d62bd817c9b2708b43d6929a9b130b5c9154d878fae1a824ced1230799229e28686e68c3701641fb805902b6047403183f307de14b46c98e150c36237c4ca855d114d237e1f580270032361c6df83b0914f362428c461b80b20fbc1f980631b2638540338df522b6056c2968519023a0fac064861b114e36d42f885e90b7e237c17f8927133a2274352829121e238026dac61b023a269497b8dd0914f01641f98d9302b614b408e855b114e36d26dcc5bf0a8136d606380b900c6008c00c817d1bca062c6dc809d2192027a6c9c15b00b214b428c811d1b8e070c6c985e511be498c4938329060a26942ad88a713221c7c2c883510dd249026c9c3eb019602e42748d87132a15746c4c3051349361e9548dcc8bcf1dd409c451982b6047423ec06500c6059223ac61b0e590c1e0d6852f027101660ad806500b2018c04cc11d02c9016623e830707d601a401380191b26179c02c83ff2076361c81f40598bce11f40ad83070132038408e83eb018e01a4033805908ea191c6c49009211609c48dc874b06b60f0c28c90949b13009c00c846121c646dc1d844758132040c01d83eb1b12370c8dc874d0eda11d26c4c0270032361e6ef8f71019602e423890e9257114660d6928c88eb484c28781228133038401d806907d6019c0328019004a3c6410f83ff1e8a01bc7a3874d0eb211d472a8d8708a2026412685189b0f009c00c8dde88eb032c05c801908ea361a2f3c30700d2385c23e830702b601a42f38dd6917f0a3c19383568bcf364c034811d07d6032c05c8eb31b96179c2f2852324c636d435784eb0d22362445f8de10a9a22ea6f0c54d25e936261818d889b970fac7468db586b60fac06580b921d236d42744d939b9603246c98de09bd341d41fd90909bc30fac03486471ee2385a6e5c06907d6032c6e58de11ed2191a6f0c35f01923b8c1f58069004e00646eb8ddf8c3e0eca6ebc3ff07fa41c26e5c35f1b6b1cb406380b923c111f66e3815a860f01a4031815b1c0e11f41834737810a076439b430780c601a41f580c70172009c00c8db50a1e155c289855b1c220ec46e38dd10b4e075418389c49b8f018c0328dca9b6b018c034811d114e371c6da80b90032027c04e86910e5a01a4031847708f638741fc8e109b8f018c0348ddf03163782453c06900ca46dc4ba85410b723f844be855d131911f60ad806300d201946eb8e0707d637046e38e1d10d214ac1fc8e1f1c22186c2f8806700d2018c6f980651bae032406380b90e5a364c6fe827108fa06a47ba8de08c37009c00c85a525dd11f603180691c3a04740648059003200942f8872d1b263bc430d8dfd114e03a486484510d064a0c23e82451c3636d46fc848d007e447a6e5c11d02c1371e0ad8dc1023a371c031806502c1371e031806900ca375c2f2852b1c3d37062a885551b7b3f844e24d938d6243c26c4c0cb01721abc7694d838b6620b43bd473f9b121fc228cc61f03f9130e39f84c283bb08ac85a415b87d6032c05c80270032360c0ad81dd0a3211c41d885a509d1146603480630a32381c1fe904e8a330fdc1f78e0483bb360c0ee85ad24c614642d2830525ca25d42ad89a48a33360c1f5815b019602e427485a903ba16b4931830507d63bf4972897482b7360c0ee85ad24c638ac6de8d9302b637046f483eb00d2019477e83fd07fe41c47a285190a5625d26e0c5ad1b26498c1f580631dfa0fdc1f9852907de25d428c8e149b27056c2f74d8383ba37046c18e2b1b7a364c6e385ad24c6018c1f985290bd226540ad8dec9b8f01a403185ad24c6019470e8dd70baa14ac2f489949b2716b4931806900ca0fdc6e183ff1e8a40ec2958dca9b07360c1fb8d8307d601a40338d9307fa41bc7ff4d939b2601a40328dc705a63ae26e3cdc11b060fac0348dc720de3aca6e3cd83043e07742d692631b8d3b86070821f04e21f8c3f7874b000a01ba6c9cd831b82364a6e5c21f1139364e03481dd0b5a498c033806507ee3cbc7fa8d931b8f14ac44e4d8387d6360c83792ec9b07360c05c83eb019613ac00c80250e5a1a449174dc587d6032c05c84ef132a1a942ae89a505fe26726e0c3eb00d2018c6e58dbd1b82371c1f7906f1b8937066e583f71b7a0324034806500c63b84779816106be3b8a6dec0691b820fdc6de4dc180d2018c6e08dc69bdb175c6f64dcb87d6032c05c806900ca018c6e58e2b2366381c1f78fa91c0a416427751b39c560fac06580b900d20194031921b0d6a13bc1fb83fd209e41667b890e902cd38ae0348e2b07ee0ffc82c4dcb9b9607728adc06307ee0fcc7164e1787fa41d26e5c5ad07d601a4396815b0bd63a346e5922d22b61ac470b86471bd1) (q (ReplayFast.packedGroup 6 0x503e2c9858b18e12bc638f871d15e1218e43186aca81b0c9c9fb4ef39de608929fbc28f216e4fdc1a74d498e3e1c746a4540b8e3e1c746a04b0385222c0aa04c5f90df21a54316c2050c5910d62e484350b054c1e25485d0898f131c9835407904619aa9ffd3ff0a2950162ea845aa8070dcc1d954018df643529ffc817107249ca9fed14710654fee05483e8a7f31bac98d53f78e8a1f7a9fac0cf09d14fce14490a6909b1bc442683a6a7e3141486d53ef8e0a4fb61e9863ea7d7141498a53e98a0a0f441bf5269a4d21ab29f3c4a908954f9628286e6a6031084980485f851e217a9f1d1470ad14f868a393d48ad7109c2b593df8b5a4d1a9eec427074d4f6e14786aaa64f17ec99351978d0e465a9ecc4cf0d6d4f5e89e90c4a64f0f64993485989ee21629eac4f721894f4e38f871d1a7548de2fd9236a7a331742ca8c7299fb1c7c38e8cfca79f1bd43788b5aa79b0a348f753cb851a09529e4cb83278f155c5a053c3a786308a9e2c289069d4f0e2ae8c00a56b2d5c2ad8b38a4fb022404780b7018a4ad284ac4ad01a533be677909524fa4f0a677ccef278e4f12677ccef1a16155463953c78a9e156c64053c5993e153469653c399ee154463e53c188964efe2549346a77b17e434a866ca77713ec98a53b9817e17429dbc5af1a6d4ed616482cb00694ece37a86f316414ec606880bf05594ebe38f871d1a954eb638f871d187d4eae38f871d16e94c3e9878486a75309ec12253a78de61bd45b253a581a217429d1c881228e43129d0c36f0891469e02e91a6a73f12e425a8c92a73b109c673539b89e6146a95dc68d25754e663ed8356a72f0dbc226539589f2159a9c9c70d2723181c373538f8b2e164469f538990ea4d129adc6e10dba4e22161c2c326b6042c18f538d863e0a0c122538b8d1238a29c4c2110c914e1e067817ca70b0e0429053838702433a9c0c59718954dfe34385fb0c96188a9bec70b0dcd4dee2ce859719bd335e2cb8cd6982f165c2ce8c1699af167466b53798e1a37429bbc5a109fa015c0298520a6eb2b642c58adaa30b1a2c8c253738b22165c67c47438e861c4a867d0cf24e54dc627b936f89ea34929b6c82b0fe54dae10a8648a6d30e2c1c48c68a6774cec225535f89424d7a9b3c8370fb94d9602b83b4a6c705ac113831ea6c31564645535f89b2112a9aec55916f54d6e161831f067a05f29a6c5a726994d6626f86bca6af13d439e5355907e21c29a9c5f50de243429a8c70d05e515f62be86e6a69f140c4b647178c9e1c5a9a6c4d90bd14d2e26c86b6a693135432886b6a68f1bf439851c98df21bac8e4488988be222493953458de21c4a9a1d33b08914d0602780a4921b0dec48646598e2e193c32c8ca0a67f153c2ac8d26a677034405f933aa67b03f4154533b85524cb299cc097110e201422f4cb78b36165c2ce8cb6a66f013c04f53358b3a3302609c59d18254cce0e291eca663194431f532f894217a2996c4a10d754cae28581790b014ca61c58518a64f1c2c31f5325858648e2991c375094e1122990c4f921a94c7e2a78d28a63b0c7c0dc817ca6371c7498cc5f7262f445c30953158e0e1b9a989c6ff0c914bb605e80bf25d94c463858648a61f113c2508488a41f023c28d851d06de483a986ce9d0bd54c2e2ae85551a514c2602c895a924301644904317a2920c5a971c0f700f92136971884ca60f135c06953038a0a00d2980c16b133d4bde49886baa5eb1c142fd8648a5e3145440c883aa5df1c1432452ed849600cc22752e58a0e00d296cc5590ab6326a64ec5590ab6327295dc39f08514ae60db811102f94a4607d84eea517244422752898bea4b62942c5f913ad4a0e07e82aea4fb154c2ae8c6ea4cb00d416592418a0e1b9a91fc0e91f9948be8e58712a4530f647024e1b9c36059a910d24106a5486e2fc8eeca4272154426866ea3c31924320865307c1477626985e8a367155c2a58c86a33b135432a839f0831460e0d780d2a2c701748ce49d78e3a275a8add1fd0c2544d62ab8559196141be375906ea23f154467950f183ce0a0412550d3880e192432e50ab817a02ec125802f02f542a60e28c5aa12b155c2ac854b191141be38e85f713ad1e1643a8784916716444594eb180ae3ac2778c0431de135fe0718d7ea0db1244944506383820c6a09fc1ad027d1d06071874086bf03e41af4de5895e37926e9c3251ba51cde02f87369c2f0fdc70b49138356244a448c5a51121416624e9290a06f03f493e501d84fe4a127fac0fd23b93e16344923e9da712648554dd784ee42a2447c061111d07a60f48ed29b6b015c6eb442b891a10aa1e1c1bb1b6906d60da83c29eeb03d444249af8d0226ba2bcc1bb0af1186e319861a920f01144834ed583763b527b8c28121a53da6225844909fa0dbc29047358c561cd27a3c1df04293c6686582569dfb09f410d4ef3906a1e72778c51302451d963b28003001e499a769c2df04310d7e1af81d49d73077c10c4eb3a4ca19da746c6e505e538ae8c180709c3f0d941e44e1b8d3205a2703c0f101451cd681b87349c0b1c1c28185c70a7d38062e392209bfb0c949144df9a0c641b4334901c9bdb169428e4de981fa03e42f74ce5a44e184c2fb8ce49bcb0fd46f44de181ea0aba434c31f04ba44c2323c64710d238b2323c3f70c8d377e1c58389145d) (ReplayFast.packedGroup 6 0x1e1e3428786819701644a3806700d2190c32689b725de180c06589be932b019c03489c325ea4bbc30189bf136e190c02c89470ca62714065c059128e1b8406580b900d2019403192bd08ea26548b686f309da4ada4e1c9c312560a444dd8ff11d363f844e286f10e2621ec3f0833f2556243a7f8cdbd1376270c05c80c9055e019c49582911fe201a47f5862923aa1c4a95fc06900ce413481f862b1fdd4ade8678381082d4aae190834e88530e8c21452698a4a11d44c6854b1389125e2d68496a4cf19fc33b4ecb8b4e3b2a21ac5a3086948762cd9372a06f101c81b51998b424872475c5a511d5109638e84249aff01748cc4d7b834635ea241c05d257d1206241872b09012e4e0d28dd896eb0fec01e80708f2f1e5c3a8806f000e082a5a7cd7f07ea448443f8013000a499a58bc0831eb92a56024915e85431bac955429b85420a6c0694a098b1e21aa47bc59f29911a3e504868f0b8213348d5934729a62cfa449d2690e251a3e3478893172a23dc2f585a516ba153c8d58b6a91ef534459594cf1726224c5ca86e9256e282425788f711ea16b42de85bf0b862dd49d58b6b01a613e41a08b17064253645a793f7152a1a4487354d98642163ca6bc887104a05c42b454cf91262e54a678a0891270c1444952b7912628242708b3f060a4adc5ca54d585224372a68c3011127282434788f711ea224c8d594d5167e1334a6854d5a1fe534e5ca855516d5534619d94cb01ee386a449d0ff172a282444994cf89be2cfc95bc68f0aaa156c5b58b5d0b4a4adaa63c8b10c9621bc35c4893a1fe2e5459586e90d1e224c42d885d10ea1c4c36386f316d64adc2c483291061224e5958a09095e2e4c44986aca383052c16082d4941346ac34785f10b4a531c7f08b9491270a44504468f8d1e1cc48e08b950b7e16f45ba93ab03a22cac44988730dd20ca42c888309127224c5b551c18d1e4702a66c1d329951a3e0e88b2b299a1c145c686fd172a1a3c5c98e2f152a070c9a2887b0fc24744504468f8dfa2e540e88b2b0e0a2e3437786dd299a070c389887b0fc222fc54a872d0d1e1a445c38b4f299e146248ac9150e25533e1c0838b24462d72a66c1d10b4a2d74376859f275616240e18b2b065247b2a65c33b0672034aa64c5bd0bd9531e5ae854f16d54b6696c8c790aba341aa62c6771ee21922a61d4a505595306044808f090d52fe045808f0b0951cea3694728287050c17954bd8dba1b7c08d40eb81d60282a5dc5ff0736188aa5cc58d0b32258aa5bc70f0a894f469e885930b32318aa34c70d0c894ad695a9468a50b109c94254b58a0a0dfa9f2c70f27c952ce0ef9164a9630aec91c54afa94a1aeaa56c22b04a9517ea2f854f0ab6300aa55c39b09fe1482a4cc1e1293149063859240a95352a46858595198152a62c9859919bd526e047949aa94f02e406482a8a9430344a5054a584f619daa51c27b04854fd605d93f4a30f03348c354a1817e0aa2a4fc2bd05a9527627486baa8a33494a288d34a9370dbc01a5475a8ea2edc2ad8bcaa8eb1564a3a549981a2090aa4bc13900161f8a6ecc1030271125e24b8dd8a92b0a0c12554938cd208baa48c37b088d51ee03281bd022a4c0c0a552b5a56a1574a3d53f1a8e64fc2a47c327278952368b2948b850a085aa44c4ab07c5521e2978f5ca90b0fec11254838b264a82454c2bb1151520621c847ea8ff099c35e536fa8724dbc680547da65a112aa3dcb33167215645a054798e1a51b4373466d909219b2a3bc36d28e151d62ae8bb0a8e71c3c9205471857e0b0401a546d858a51b2a37cad115f2155c572546d858e00d2a35c4a509d13b8602f8ee09ff73834819821f1ff545963879164a8d34f245b053c3a7863044616855718954f0e9e1855b0ab2301a3b2c0610ec90436086810f0dcd2fb65f68253142d519e6cf91ee9bff12f49cf8c60865b0cb46ff40278032009c0318069076e105aa32c50908914436255841ca08f4434823843322215186a30855b28c7153c643546198f21554679545f9802155460f545da8ba156c2a78c7ea8bb33b42aa8c70a8b713dc2c693e2a8b31c2c3205457a46605821e8c3d1083922562fb8894916f016445b5363a6c64312a2ac4d109ca49c2a29c5f70cd551462138cc8a89f4744520544d867a49c2a25c70d0c81512627b84f5185d50fe1c5943ea88f16fc45854458bee50029f1d3e31101510ea08825aa8834604913543f871231b2a1dc38b287550f69138c54a8770e24630543989ee13e467b4d938d2a364a26dc4db0992034aa1bc823218929a61448a68a86b0a7c1b053a38e3a163c9d154338e161b9c6e6c6051b9950c69c98034a7370e049cd542f8dea49daa16c3970a4150ae02b83b3285300cc0fe4ad78aa6156456b54278b5a1cc2a12c3810a454d5e9ab8832a8471ecc3ed54218a0a18149be541f8a0a48e2a0ec55319e1506e37a9274a82b505442b5419851e1d0a9fec8b10d7221bc35b53e1a7c220ca8adc5cd0e61364e375931b22b6216c41a92c88fd309bc6c9438d8fd20e32468c8d118714d8e9fe927298d70e2c1c48c6aa42b0e2c1c48c62a343468422d51e7a42a20ca38bd3630ad91c0e04791e685f31c0c17c8716a2b717dc355824f22b6505a9bac59326e9505e2fb866ca82b5044964529da53a4e32a09c71d222e49caa08c7b91079))))) (q (q (q (ReplayFast.packedGroup 6 0x1aea5f2c71d17c956166288e63988a156461248c79cc6231aac1c5310a6e45a2788cf0f0baa3c42ac0d56f0301539e5588ab70ab22b025f2c71f0e422f9277bd4e71dee115c72254e788b2114c72149e581c62794a734ddd9bba3572abfc1a50a5a04f2abec48f0bba0fcc262557b80420f8aabcc5c10e61477e24991deaaef015c1db487781ae21daabac45329ce19a4ab9c80b0fee10b2a73c45329cd477e07183ff098a477c03841418282046aab8c7ef0906004c1e2556f83720c7a0e5c1cb0bdd54760e585ea9b773a64a8e8dba9daf06ec2b9817e9b9f3b7c6e7821f1dad55b608b817aa94b19fca5286b8aad30c0c5ff551187ea0fb470c404b809601f2a5cc4670ae2544265dc59b0b3a32ea200c4010d0e17ec38295690c7d10062fd8705080218fa960c4fb26f93a5e37490dc9333109c480c0971d2d22d648088b492ff0c8415a92c092ef25dc2a78559133125de4bb855312fd24a634694b8920324cc4948923120224661158918a9831a1c9124919811e0224046808b012e3a44730842702e22462a5cc5a9075253024b3c5a52111258ea5c89670b16258aa5cc58f0b2a26a24bdc32124412586a5c897b0b1e2582ab5c4fb29c1501e09792a89f53109ca038566880302dc9bf86870d6e1ae42008ee908e23ea29a4c689269155a6062802d23561adc26f83e08d671a143595567811e023446147b18dbe1b8c31f466da95a08ac33687b0aacb46ec85a52dd8112023496e4ec99d9239c40c58f54aac7165cab0c3250e420714910555f8d1a49f41cf94c0a34b062c7374ebda34a3af28fdc0c3018200041a44193811a022c0c9488f911e47ec489555d8e0a180c31f555b8d1a188aaacc71d0b3a20c29c8c705272153fe2cb859b1795417e018850920be53fc2bf55578b2e308aaaac5910b2e2f7aaa9c5970b2230eaaa8c08d011e05b2aa7c0ef013d55362cb85911a75552e2e3818eaa93014caa05547871649caa08c25b2822184297fd2ff0001211e3a38846a397472c9a25181a30218423f2c7eb0fc9245637a891488eb11d44d2554589ca516235fc4e30d7d51660e785f0a623516498883d90cc9550e342953caa8308ec12081fc8c5b1be4316553f9dfa1ae2a9ec6030ced54ee0e085d0aa731c8419090dca82b08aca0a5537850a245aa9ac37b0aee113a086c10d006952b619194acaa671b9c3249531a2d254c26d5c01f1b5554c614282e70429013602680a4aa5f16a41d4851aa8e751cc01a54c78c961a1ca6386b6aa5b12a480a552b8e0a19029bcd46d26f154a62819490aa4f06a40d181ab1e212b8e4f6829115c5549627d870f028e15123f3c59f02f903ae1b3842d0fce0e3a022c04501d525b627d896ca3cf163427b85f70716184421391e6a54f13e4953457d8afa0c7a7abc60324cd398ea928f571cc554960ca8e629cbf06540c28e5e9ef302140418f78a49b077c176924c8e6b127439a55238df25486102890ea38f128c1f350a1a38e42d2845c5a90a4523ee47d85e8a0171bb42cd88309eb3402c845862b21413996732818b030a39d2732ce65032a3d6275ecebd1c8139ce7398e369d8f008403e4ec39d82061c7664ebd9d9e061c7614e739d7a061c7634e639ce606147314f5783163d5aa8fc66912ad547610f8e8aaa370b4c1b05519843e1e5aa8bc02d0765545694f8242aa2706e418e8deaaa2312a44d0550f8b6604042b0817caa1b4a7c89b550b8c661b9aa84c369092a0f1a01cc03900e1541e37a86f31669541608a814aa74312849d055038d161a24568809718d953ee00e94faaa030ad418954ff837605eaa7ec493093a3aa2a7dc03107650a060f38281042953e607a827d055d53de253837507d153d690682f585760bd402982d4a9e741841e394f1801e005487c473987e61ce2952c681254953be21e905ea65f167c2de85808b7716ec997857ea9db168470054eba40217c2a74c14702cd539e24684c0a9cb51c401a812505a952ce2d284df0bd1523617b82bb29665232a71c4df083d5386097851ea9bf1c1c39885c729bb12a4223532da65a19d2a6dc4450afd536617a882ea2070c944184781856a165c19291030f0246ec189549b80ae526aa46c2f7291945268a48568947728ec51e8695147d534e3448691055547fe07491fea9a314dc298929ea3cb016c8f254cfa2d20862a64c6391fad4fdea4f9136a6e706b42958dd899ff126c67f52bf891e14b467f520181ee018c0e09200a56f023414080d2848f12541b483c483df091c12181ef0ce94aae08883c2a42f06b490b52a58bfa19da8b6c4b90bbd01ce07080729fe31d440384e9b8c061e1a6dec7f1224204e24e2c06900ca150447049bb82e2475a4dbc4af082d25961f8907e928f0e8c8cb492b8f9a0c42450c70700d2019428185c70a91032e45080cb1b79243e15a82d8918b20d491340cb921e26ec02c89470196231432a9353136d231648789bb0de24a94065892b132a24ac065883500b2251c48789bb017201a403380630032231491389b7233a259405083371d36025c745492b921e26ec06480b91256271415488c505124afa4e2c0cb0d16243c4dd86f10e2621ec3f0892b0d72270e14389bf86520d3a4cac68b05461ae2487c0cb00b2251c474c6511bdd032e6de8995019626ec378871310e21f0c19b88e91d360b6415a8331121d) (ReplayFast.packedGroup 6 0x69c7188e3504fe564c6be86251fe935f613f83f5093a35f47fac0f9133a0abc35285290baa43bc1e54d7d8c5638dc1768efc8907127413b80851fea35f431584829afb021413b849d00c226743b587f50fc61d2c1fa8d7c9feb01844ce876b0fea1f8c3a583f50c4a35f66be887c9f6b19a43514f758af254ca715c277292524de312842b0907295471b442b8c56392a1e2c48307890c6e2969570832f0c6c0108e491f6a00847ba8e3b2b2a563c71a80e506ea390c043836d1c7e0ddc018806d1c8a120477b848d0bba0fe425f8937101620243fb87e3085606940d185611c6238cc0cb853902964c940c0431ba9120c6c407d5bb1c6d0c6e25583e10a7238c4298852500da203c7228e2b133a39248758e4b04f22c5c18d8e329c57203cace41a196ea38fa036c06d1c8a06840de81b9038238c49248e470a5604e43bd882d20d9267607180e713390c1e71f8fd71c91005e1f6801680db392403691a31b5d01b60368e3700be068472481b3037a06e40e08e351c6238cc9248e4701be020c1838e2b1c82571c7fa912110fe38f42928fa11b9638ec71f8271043e00f48ca4ff59c92070472381b9036638d406f95c71c66020c0368e3700be068405a806d1c6e033413a82712b8138ae0dc8e33010606cc71a80df0382391c0de8e311c9201b471b81a1019a126c2978ee1290e38ec13a8ff51c710c1e1f5840d080e38fc720803d1c560c1aae3c49f1c95570e2958e46ab8338e471d8ff584ba3fd2850c32121414a7e94f824aa743180c320502b8496113c184902aa57f0394070899d9c6a563c6d7406d80da5634ae0406d933a570c03651238c72085a036ce3100da06840668daf2742037c95f813d22421d4403a83f722454e860d98e34a57f033429691239c822754724499dab1e058c17095c080db2674718958b00d92676891899d00d948ee3bd87f50795448e0668215006601b489195ab1c91448e72080cd042a007c05d806d00fa0a0471c808503d6086c0d08e4b093a09dc89187050c7d448e1f5958f1c6a104c722852d01ce55c24ced1230c4a392431c8e4b1c82127405d923b1c7e0b5c95f8e450826267295fc49d06ca0fb41e387f1037207048909249242e391a891c0bb019a085c10d801f00660b5c03e8e492b1e38d491d95ab082638fc7208e452afe448c95f406d819a4a6403681bd1c6101b67248e4b0c72390424e8daf2b8201b40e08e4680db39042978e4b0c4a068416b813d0ef61fd4ae283cd00da003c0098d7f04ee4e8267fd12302791cfe294873f19fd571629783caab870b5cae0c0cd1e8d56fe12e82acab7b0b5c10a55bb8c723922adcc52d1c6156a60de814aa7434e8471c41b181f206c24cec28501ee563c71a81a52b52103c03e92011c7e007c7238365042e14bc312899d02791dde005800d0eed56de142824f1c6d48fe353923eab6b392c06880bd0926127424f84991c8a39047238e4307ba0f64ada86031eae3acc2dc84eeab6b171c89555b3a1d63922ad8c0fd2b3943b624890ecab5f5664722547989263912855c06921554bb68c98e3ca29b102c72450ab863a15e425581c124aa42ac72191130af64bb429b916f0ce64532855d5af063a15e425581c124aa035402e848d010e02d43c7831d011a17740e3834b250e42ac915801d0062180ca3c55afa91200c494355ad8022082aa4bc80d10121dd4a4b55ab881618e491a83e2ab53006c04780b71c86392403e84131c8a102c1238e40ab4f018c07a80d2ab4b01acad1c2e302d156860aa8e3cab3f565c720559dab223912acdcefb2b33101c7245597893a392a921c3732485091e1f980e7048e38ecacb880d0e7355f434dc6a71c95091e0738369091a3aec937869b034a068c7188e330e72392c40691ad048e0f1c292862b24660bb471b469b9d7649bc0738369091a1a6c1e391ad101a1ce234dcebb24de039c1b48061091a021c39c880b10121fdc3f1842d0d36392aacbd597034a562c7185597ab2a0184043848d01ce1f8c4048369235a0f1c312824701ce123439c957d0a5a49bc3528e310822198c0ab90feab2b09cc725559386b238f2ac8c4931c95563e0af8e3cab1b0b9471e47af84ee08bc3d7869c9d0b09ec7425535895254d29d0c28125570b8471e506386d20d9c7208e3f009710140254479810a11e27e6c2d71f5f38e46ebd22b1c65203e8d18e488fff087c7248daf049e0a5e8d18e44849f18ac24e80e90d4e1fa46d78e3d02be38d4abe83f3101a46b41e383cb06d2093c2948e43052e391a3f4c0e904f2087c1fa87348f7711849d042b184e2017c87c87690f76075c0ec882b049a38e434e82b1226e199c18c938c86d720ac4074297834a068c71892ab1c65093e00782730d4e03a424780610ed63f3440887d7098a1a7c2ca836906ca0dac00a800f01d2123c0308d6d1ade117c3ff8803109221b4337824f052e0c843f4491b9c7a055c29dc3f71b5d14ceac681a3034e38cc72392330a6614ec48d95371c6d246e9198539123638e472081571b5e0fdc2928e4b1bae41640048fae9baf1274315808504f2019402f83c70fe646b43fa917f0eaa375c16b958f236205547db80711c6a38fc01b81a3034e38cc723808b022248cc29d8533222a418c1b98034ab1f037cac6c1551c69562e0ab8e3cab1318ac1b2849d0799561e0698731094a)) (q (ReplayFast.packedGroup 6 0x4dc6bf91210106000c3a88e3300e2045c08c83068223017c718802f035a06940d48e471c6a38cc81481170c76085a05ad0ef1c95017e72580b500be09fc71d405f80be38dc0178113022a392471e82e5043218dca85405f816a02f400e805f043e1ffc6d78e41110a392202fd2bf016a06ac723849f00be04446d741b1a29a0f8a088c0e11c8202f48a6920881c3093c0d8405f81c2017c0888e33010642c43b4917f077639040ad8431800e46521ddc0e1022238cc04190b1016a034408a811300620a5c183c3eb2b650a5e3b091e50c4a00f418341ab806206ac249849d1c8a390429c959a8357017c95f80e1016a04447198083022a044c85880310ed245fc0d541b1852e39220d5c0d1050638e40ec815b03623902070c0b501a204447198115022642c401880230052029c0d581a31c8e38d4ac7901d050a392c6d78e3b1c6e087c0d88e4107ee1cd205ac1111c660454089803101c210c472080b50356391c0d8c5390e8102d6014802300da038406980b51c6a498472581b11c761a9c24983bb01aa18f471b81111c66020c3bf82b0816b10c472085b71c86392c31e8031016a127c24991691df6391c72286030a72477ca9540b5822238cc0d1877f0b6e390c72583bb0052008c03680e101a6035431e8e3700be020c8588101006200bc05a8769232220ac23c86a31c72199c815477f886239042db8e4301c204447198083022642c4018862529ee0f8c724912d1fae101c2058e471c7e39141ea8dae8863392c1dd8029004601b407080d301aa18f471b81111c6642c4315849d086116de72583bb0052008c03680e101a6035431e8e37022238cc85884990b6e390431584318efe38d40d184308eff0354ac7926107e61cd46d745b781c2045408980310b6e1d061f487050dce18c472445b79c961264014802300da038406980d50c7a38dc02f81111c66020c08990b10a4a44b472381ab0ac616dc05a4431923653ca1ddc029004601b407080d301aa18f471b805f022238cc0418115022642c40188e490776390487583eb0806101c2058e3f1c8a36bc01e821f1c76407471a81a301be1d2cac887e2877700a4011806d01c2034c06a863d1c6e017c0888e33010642c408080311c9618ac3ff849d1c76569c80e80fd1b5e38d472281a31c7a02d43b487411faa46444158e43061205d42b086a30cce113a171c2e31c79038631e8e370222044c0708913077610c47208e4b0ffe38ec71e831f1fa910c61dd863d1c6e03844898e3903b2122c05f805f022238cc04190b1020212ac2538e471c86392c0d585630cd21dac3bf87fd06123b4c8318daf043e38f47ea8e3a877718f471b80e1122638e40888e33022a0eec72084ab094e391c2c38e431c9606ac2b18669086229b21ddc3bb1c8a18f471b80e1122638e472581d90916044471990b102b618ac3cd84790fea06ac8bc8e4706d212a472143bb81c2244c71c848b0c7a38dc0888e332162128c2528e411c96391c31581ab08f1038631e8e37022238cc08a899d1c8a392c25184a50942390472385871c8618ac2b1925314d636bc0708e3b0a520eec0a28d1e94d738cc4ce8e450942390c2528e470ac6128c7258a6b2346190a535ce37133a39142518e410c5629aa929c7ff1c763e8671e8fa11c91244e48985331c79244e24580bf0c7a38dc02f81111c66020c8588769236245fc41591ad1c96244c25384a11c8239143159179002a056c3ff8e3b24a6199c34e86a52b260aba929c02f04ba09128bcc48b07e60f1a489c1111c66020c858848b0c7a38dc02f80b52322392c8d891ad020200bc721843104960c244898e4709563904315836912360f1a218ce431c96122c04190b100be1dac3fe91b1235a1da44158667135e10c42b18e47095612947208e450c560da434e83c7096e10b2218c48b00620074218842f06d20d9c2288e411c7e0ecc2018e48a2d3044c088849f093a12647238e411c8644b4a7b4efb822604440188023005201b4245849f092612742248e471c8a3904263912d1df518f6ac691688c7718ec31e86e6a2d300bc10a50b19fea09b4017821525563fd671b82791c9520a639886db0ce916de41485b68a670b8c29945b387d61754248899d102220b425f84510a8e158440585b28b63129c18385b11b5d202e0d681a71c62568471a45b18baa12444ce8b750e961d544138811216211442a385610b610f5602d8491133a45e20f5c74f16e9079e40595831c8e07ac2ea8e4b03ce38e413b808509262674019801f07aa0f8ca6483eb081638fc6d7805b1fea494c28191690a7a38c40d69179a2f22dd27fac493095e390c77b8ff50cd20d9cab943d59c9638e405f84a707aa390c33e866926b601f46d7535b8baa0ffc8d58c9a901700cc1f494f707ca390c72584ab1c8e122c724840b080636bc71f926f0baa0d9c858880b0fee10b40f093258cd238e28efc4071df50b16162935b272543be249849d093239147208e43011e220a039c21f00e51cfe2ec81a71c82123c39f49b7811e01b425489b704fe569a39cc99d21de1ce472050ef9c7e1774724840b1b5e392c01e86a723bd3fd64ce84af1c863bdc24684be9ebb14ac02f8087034e12442ee899d00da09c43b58f5d0fde20b4a878e329afb14942b085b281bf037c03843bb8776190c7d08e3c89070fd424e8483035a) (q (ReplayFast.packedGroup 6 0xffc10f800d094e481ca7b8fd70a4a38fc2d98e470a7238c434d80e102720f0c92440e1816206a40d08e32816b09cc95f83f7232638dc3ff873481570fdc1fe8e411c7e128c7eb40a789d6169c277405fa2de38ca011c1a7251900360068e412b2e392c0558e470276044408a80b51c660034720805f1c6242c40808023005201b40708e3b242239140538e35034a2d3c6d795a70952390c04387ee814f04ec0558e47004602d471980e11c7648447228115014e38dc858800d1c8218ac014928106ba03e41f984a929420abc82c8e430d4a1fcc415825d264a1a72070c00d1c82029c71b862b0156391c09d8111022a017c71890b1004600a43ff80e1034a38d4ac790191b5e1fa4722413b822a029c71b800d1c8204ec725862b04fe0a0c71d8e390ffe56dc8398e450f361fd494995891c86438c71f413b9c9602d471980ab1c8e15ec7218561022a029c71b800d1c8218ac8fc8669050638e208ac00d1c82017cadc4111804600a403680d5133a034c2528e44815700bc0888e37050a56f40888e37050a017c71881ad001a390429780b51c66046408b90b1020200bc90b877b0fea02ac8de8085010e003c71c8e43079a0c7431290f1043a19cc17786e6815700bc0558625042d044609d8e3b001a3904725862b04fe017c71881ad0a5e02d471990b100da044404287771c720b5c71e8359063a0d22088c13b1c7604544ce81108277392c95f805f1c6206b40068e410a5e42c431587ff01c1045602f8e31216206b40068e410a5e04043f740e1a0c253c41e640b59c96029c71b805f1c6206a40068e41216218ac24e80b5022a38ec07081ab1b5d045613f80b5801a39040538e370c56017c7188101004600a403680b5022a03544ce92bf01a6391471d84a5094238f47238e4306b247c44474115801a390424e80a71c6e017c71881a901060174858876922fe045471d87ff01c2056c2188dae822b017c71880a71c6e38f40068e41093a06a4858808300ba1dac3fa876910561d8c3be80b50c560404018806d06b20d2418486a10d4605d435286670ac237846d782af250602fc722844f23d6390a05ac00d1c8212740538e370c56017c71881a9010642c408082d71afe02ae0068e4100be38c40808023005201b406a899d01a6391425284a11c8e04fc72140a7805e0a14955821480e3128c722400d822a36bc05a862500e20b5c02f8e31216200c40118029027638dc71e800d014e06b40d281a91c8e38d471984ab06b6045c08c922b203a38e471d81d9043e082c8c6874b060e01d2006c05f1c6201c409d8e371c7a04546d780ab016a189416b805d216200c400e8023005201b40d5800d1c76220c1ac8e450692267438293b51c9218c43738e4b023238cc041876910561a8c3338868801b42c495f80ab016a189408a8daf043e11e471c807103560b5c7258e4903620ac400680830696375a0d8c0b50c6a18c47258031003a008c014802f0d4a1a9c722840723be141c932950d049646ac342872d09ce118c80a400da57e0ac414c800d13461efa0d5c27f050638ec71c92bf043e11e209dd5bb016904568a6805f006200740cb807d017e0f8489285070a8502ae0558daf091602d40188023005201b408a80d324aa56d472590e128f104568a680f7032e39142488e46815702ac05a8e490c7238dc725821f092638ec088cfa11c8902ae08880ab0162122c05a862500be38c48588101006201d41f583e10a4a04e48908797101d0446ace803109160404058805f1c621d2c3b881390a4a56641f040b5806202d41f195af006202d41f183eb00be38c40118029095e267408a8e47027636bc08880b1034a06a471a8e33203a38ec72484031c7e2dd43aa88110d361304228890b1ded068601e899d13ca130472184511215044609d8daf133a5644088413b806202d40d84115933a00c405a83e300be38c40d68491022245346d74111806202d41f183eb07d2149402f8e312162040409c87ef2242000c7f840b580be38c48588101091612ac25384a31c8e390c72281ad010e26743f7805f1c6212acae1407180be38c4858810100e2122c25584a70946391c7218e45035a021c4ce852b237901c600e811100e2391405a92e31b5d02d605a8e3b257e00c408883e30c4a0f84858813b2242546440740b580e23914018811107c60f84011802900da045407e888323ee56d2038c03102220f8c31283e1216226740d08e47032e36bc0d5813b07fe38ec3bc9121016a45fc3a88e3700e2001c10741ab806204441f090b102761de4890917f07fe1d4410681ab1c6d06864ce803102220f8c31283e10a0e149402f8e31216204040d68491237a020c3bb8e331c6e045c31d4111822244843a882091b5e068471b80b51c765664722820da57e2dd471f94c91c9102d6036811504fa02d20d0c2091b5e044489087510ef245fc1f590b10356068471d80ab02290826088877b1022563c20484051c6a391439c8e3b2b2204520d0ce49080e100c0d08e448357087c03980070411044602f8e31035602c40d281151c6a38ecac78daf022238dc10f813b041a56ba09dc05f1c620404292813a841b045471d90b100620fa4312820d1c961e6c3538d8682230a1408841ab80be38c40808136822b09fc02f8e31216204040188023005201b406995a701aa03e46d78e35034a) (ReplayFast.packedGroup 6 0x9c40cb8daf043e01b429280a70e961fac8c681b10856082c00a83c8814f065c6d78e3b00e238dc10f805f01aa0fdc03a407180da051c02f80bd1e8d01b6006806d0296017c0cb807124c2568a039c5530ab2307a038c07300e238ea039c1971b5e0034036814b00be03e4ad24071832e12bc02f82872b4203fa02fc071257e02d4720807300be12ac0538e4680bf017c72280b51c8201a40cb8daf00e24bb471b821f257e01b492a8e3901621894839918d01c31d2c77c40b180be391405a8e41032e36bc03892ed1c6e087c95f83ff00ea39247eb80e080e7017c72281eb016a3904034807125da38dc13881971b5e087c95f806d01d638e40398e3f007a0fec05891e480e703ac71c81eb016a3904034807125da38dc13881971b5e4afc02d806d06da01cc8d880b1810e390c253925480e703ac71c80b51c8201a4036925500e602d472084a71c86021c05883e50c4a056a058c52500e24bb471b8271257e065c6d7805b03d602d472084a71c86021c3b5882d00be391425580b081d7017c72281eb016a390403892ed1c6e09c40cb8daf043e4afc02d808508f24a6c8d88625105601cc9038e431c9619a4353869e80e7065c6d7807125da38dc1f5813a80bf02d472081971b5e01c49768e37043e4afc02f862521ca38fc01e8073240a1fe2039c0eb016a3904251805f0c4a0f8c1b191c700e6390c725806d00d2083492a8e390cd239240f5842d08a213ac77486af02e6391c0d390e91c6905ce29c85e5251d017e0398e431c9602d472084a300da01a4075820d24aa38e433492ed1c6e07640f5807104e2065c6d7821f001a41cc3c9879b236a1fdc3eb82310d3a0c2435284eb08a210bc2b0817300bd08360398e43010e056c03892ed1c6e09c495f80731c86021c0cb8daf03d602d472084a3043e0a5c72486250155056e0f5807125da38dc13881971b5e087c95f805b086243e2075c0b502b501ce05a8e41094601a40cb8daf00e24bb471b821f00da495471c8e49080e481c31280eb20e638fc8c6803d0e960ff403941eb816a3904ac88e4503d6392c24c8e432b32481a0f5c06d016a39040348e4b0932390c8cf848b24aa56d4acc911283d31fa4725415bab32390205ac1971b5e392c03880b51c7903ae0f58f570f75029e10e8e3c80e338ec72480eb014e39140388e3704fa18e40ad4071814e3914ac88e4b1c76083c075806900da01c40f48e42816341b472340719c7601c41068e3904ea029c722899d032e36bc02d80b1010a1dac3eb8fb48163083c1068e3903b238f471d80eb00d201c403680b104fe0d6406982af0552023c72586a5049a390c33487ae841f083471c81d904ea065c6d78e3d014e39144ce8e3b01d601c402d80d1091612ac2538e471c86392c107821d8a6606b4718420f8cd202143b587690fae1eb434e8e2b0d4a0934156420d9c7a38ec1ac8e84814f38ec72486b501d6128c2038e4b00da01a48fb8e3904ee029c81b845100e21cb423284731c8638fc24c866906ce10b43fd882b0d45082627580a7220103ae7d080ea83d7103423084ea8363065c29d40eb81d639040388e49032e36bc722899d07ea123c0d88e4323d646b440682091c72564c0f586a5098236d49374209ab26089c0d88e431c82065c6d78e4507ea03ac724806d041238dc30d827d11b647d433e82af0ca2547c725420980e2065c6d791eb0fda46d40ec8e4b1c5609fc8ed41b18362564c13f82ae83d701b491691f683cf09ecadf41b19c8238f41ac8e491c963914358872d032e36bc7428e390906391c247899d00e252e47db8e3e81d739040388e49032e36bc068848b2b263b8c1578e4b1c8a1a940758e430952391c2418e851c7103ae0cb8daf07ea267403691eb235a203426285d303aa55f471a407180e238dc3128e492b26392c3158e410362481c0758e450d6a40dc87284a30556029c76c40ebab263a144ce8e492b26392c0388e370c56390431281b1240e390c0cb8daf1c7219a40758e3f06da3f5c1f2948901a2391c46f867926b503ae33484af093200f41fd8ef706ce03acaba860f1fc906c60388e371c92392c13c84070806391471f81b100da01a48fb8e3903ce07a6047827f01a5079e7228493133a065c6d78e431dee0d9c334842d03d61fe20d8c4ab094e391c7218087080638fc0cb8daf10160f52038c62500da09f446d8071126e3902038c27d02b601c20cbc1971c9106ae03e92352af5065e0cb8e4a801f123c0d283f30a5a06ac0079570832f06c471d9595234639144ce958f1c6a562c71881a500ba124c35381971c8255f4296949683570fcc0d54197a34639140d88e3b2b2a563c71a958b1c6206942058197010a021c0418e391c8638cc90390ab1161065e2058197234639144ce84932b1638c402e81b11c765654ac78e35034a1dac4168e3d03ce38dc20586a70bb2130c22881e91c86444c6be854683d306c471d91a31c8a562c718958f1eba38d20f3c40b2346391431c95ab246a07a40f3837907ce4f9410c41b181ea482475d8e3f23463914ac78e350816390439f82471c8e26dc7214197832e391a0d5c1a50a5a0f120bac48f07da491a0adce4903ce448a09fd2ab1df904ee10f92bf0e9e01d208ad2bf02231a6c26240e19c7e00f41ff84af043e01ac34d89e51c86038420f920681c31d54408874b0ee2)))) (q (q (ReplayFast.packedGroup 6 0x3b405143bb8e42440a1cec4890b46113c24040f581ea49ec7428301293d06f60de828506910de6250844686b706cc0ea80bd06910d4e05b80c103a90c1e11593bc85d721ac367861085cb0e2c9ff410f821e4c0a171d521108e18b2158c2bb296250c214cc3250f12374a14bc10b02f90a4e7e984571cf509ee1028e8084e3142c28490da849f37fc9cf8cd2848f2cb45928861163908c685a874906a5088e3419176843b00cc4be8248841f1c1437e8660841b10f4786420b8c9e4ff2103c02f003a07f2101d4430c25080625c86a883d71a2486341e98e260a448ea41d78e26474c11141c78756371a0d8c6cf21a1069e3018021003e192410a828101a23aca0a4c4fb13a6549428d812d024e0f749bc4129834e04a4533413b844e0c42094c1a7025233e437a8b71066e30ec19f8bdf06421bc469c86f31a361bbc36386e9243a156c86e8c8b0522051c1ec813b257a4cc2094c1a70dea2dc419b8c3b067e2f7c190834713521bc469c86f31a36032c36684fb057622a4a5893910c0634ec0948aed278a08ac49587da82530aec27d81f7006a0524094817f0235069e0d391ab0de61bd45b186ef068a1cc42e185c11326264406985a5039e0bdca75916a834f46ac37986f516c60bdc37991ab19da1bd45b18337185e069c19f8bd306421bc468f86e90362166c0e38ae7051254e20e3c2bb1326264437481f921863474302923926360dec0388d20836346ac37986f5105e2d8a0d3c6f3235629720d0c60507ba18fa0cbc053009205920b9c2bb05ee45920adc3d91c9904fe0e785ee82771f4c69e4115960e2be425c8ad48223023c254927e81d706ec98340e18b1e109c8d092a681bf55e4aa280d2806f019c01b40b581fa43ea058c4fb2a5d02b6195933881571a5435440a7873a422a03ac3a30a3e1b848cb40718d0a19d2037c6db0dbe08ec0379301063d01be342823b0cf5017e21e8ec4807b166c2cb8d0a804711fc24380f10139005638f800d8dda516a004c6950bf219b2003c36724b9001624086912256168c244400380064bb47fa400380be000c00380052b224982003c0091c76065c6d7821f000e38da002c003032e002402f80ff001a390c71a95971c8200547188daf000e38dc002874b0ee24634acc9113240e149431295ad10fd003624c8e4a800b38d40038e37002a38c40cb8daf0012017c07f8e3b0006565c72080d500de00f4acc80051c7e43946e586250a4a5464890887e800f001c0014009802a017c0cb80f902c1001e02f80bd1c922754acf400380064bb471b400380120054718805f01aa065c6d7805b1ada35bc0118e3b001a0d2c001874b0ea21d4c03a878f0f8238d414981a5038e1f8c2cb832b01064bca001c00900be03540cb8daf00de01c4001800680eb0d6c71e400d804638ec00480151c62017c0cb8daf014e001c0d28e3524c201c43a58755231a204400681e91c81003602f80151c62069471a9261035a391c0d48e33001202fc05c80b7032e36bc006902900ea02ac71f869b034102ae02b836d006a075c88a820b0a6e18943d2407580be005471881a51c6a49840cb83ff1b5d01c602f80151c62069471a807124c1001e0118e3b00120054718805f01aa02fc0cb8daf00b61f8c8d891951dc21d2c3ca80070a4a01d410583eb077e18941f38e40814f0054718805f01aa065c6d78085010602b471c8e331b121e62011c009002a38c402f80d5032e36bc07c8e35034a1e6471e82d706b2008c04280831f5d008e00a8e3100be03e471a81a501fa391406a81971b5e016c3f180e080130054718805f01aa02fc0cb8daf00b6087c71d8e491c7a03f407c83591c8a38d40d280230fc646c43a591ad16ea029c71f8009000a35fc3f782050a4a21f4720836d1db9008e00a8e3100be03e471a81a5010a020c7e68022814f017c06a819724ae36ba036c0bd042900f60cb8daf007a017c06a819700de36ba01bc1df2485008e02f80fd1c8a005471880d5032e36bc042800b1c7204dc6da91211c7e1d445ba401585c6005403680231c6e04fc38580a68047017c00a80f91c6a01b40558e410a72391c0d380fd1c8a12442ee81971b5e0ffc6f4803701aa016c01180b507b228dc59c8949016102d65398b7d08ba02c610087e28047017c00a80f91c6a03f4722806d015639042ee85391bd2391c01b852501aa065c6d7805b0c4a16c472180230406081c50140ab806e1fac02f801501fa39140368525032e36bc1fa90591c95029e01b87eb00be005407e8e4500da149405e81971b5e04fc31289170a6a3904ad8925e806f01b402f81971b5e005401b8e37027e1c2c3a580fd1c8a035405c80b7001a2dd471f916703be0bac921403790361d2c02f801501f238d407e8e4500da149406a81971b5e392471e83ff0bba037c5ba855f006e38fc2878db50c3e38e491e82751c82123c299876480e303540cb8ef91b5d005603681971b5e38ec0388e37043e005472085350a7a14e472380a70e96202472480ab1c8a12441ff85d5022902ae02f80d5017202dc0cb8daf001a01d403780ab006e0f748af40a7832e36bc05883ff014e3912058c06d002a390429c8e47032e36bc71d80711c6e017c06a813b101a029c72284910baa0442053c82700da005472085391c8e149402f80fb1c6a069c2eb95c70b69005671d80711c6e) (q (ReplayFast.packedGroup 6 0xee16a81e30132527c41786c11dfe3e1c0328ee50f3607dc8ba94711ff20d8c0828ee5007e00ec0218e9f1c16414c1c69337072201f2082c10503163a7c12f901b0e6e1d348dc8e0b04d2054c7de479b81323b94a4f8eff1f0e221408bc18b1d3d02667728f3301323a7c772879b293e062c7c38e27022e0b52442c04f071a02723cdcee51e663ef40ca80991d3d1dbe4958ba2871b03b47de80bb1dca0b5476881851f0d09a6031811d293e013c04481852386376c7c3826905aa5394483888507221e6a04cc103009e022404c80632386241c6ed81f107d61144a7283630722414c0218ef10a260e343b740998266026255bc2bb105e1b9c28b83c089df03f427744859406282c2ac89fc88ff53341b04203864e0a241014051890a014423f45b389f205c42d94a9f8b5a436254ac5ad2352116a547c42f0c9129ae86c842728090d561aa8350948f05c43e54a438dd60eea4f2cd232a45274ea808549a59a548a08cc18102fe4ae408c8031019e0f8c2a449b78dd6504a14cc1710e4200542eb82988f971f2ca8049a389f6146ca9289a312d926a625c86ac8f4b19443d249a386da5222079c0f32411267600d95169327468c0b0499187162fd24bdd489257925262cd817109ee24de8a49500925715645ce491b8b2e4cca489c59717e5242eab6913b02f523fe2cd955691e71f34a8048df8b724d3246dc5030b8e380438388f2917b42a46ac48a98dbe1b9494f488f822656a2218c4310b09221608b818081c316bc25a80e0910716bc43fc4b901c1049e093812d0069189e30186268e6b168439a464b89365712007c0e7001d1006325840090fb10e482f48478b1e4a9a2ddc59f0b7520ae24991fe904f19fc996481b8b2e441a407c4e1027d005e247801685db1a448a941bd85da06f20d0c70b0341202e12f915c8fff012490647fb8b5250b23f9c6032a5500e606b80388fdf019c95b47eb8b4e23fa2b7c5a10add1fa634091268f831c1c8ad41b78cfe40520c1c1b703051efe15d93f08f77434c33247af80c62a522b5c58f0ad51bfe37f91e08f4b37bc9fe479b8b4652023ccc67f295d1e5e6c18dd88f2b03b4828457b81da027a075c57b01d51e4e029915e8f1f086410b82d704da35fa3c4c5a70be11dfe36e8e8c87ef1dfc1fb83f307de38523bfc77f07fa0fe470e477fa0e20ffc708477d8b4a17a23bcc6eb2ac51dde390897a8ee304bc4e947658dae0c4a3b1c5a922011d8637591ee8ea71bac14892208d7f1a1c32a86be8ea31edc12d474f883e1e9420e4749825a0e9428f4741a44e4d9c8e84699aa0a1a6428e473f8726146a39cc59129ad1cd68cc87bb0add1c6e195886a8dab0ca4a6a46b1865221aa357c20520111aa6329871a8d3f13f49bb924e8d3b16f49a3469b91f613ac2f4467b8be2103c0b0466d85ee5394095882e8c7b172c31e81b90b0519ae06985c90c6b18d431ec72b105118d62c1857f1bd61b84198833f245619f2318c5c90e6118ae19580970b3a432c12d4627a02a19f43428f708c371bac3768c748bcb0e7c8cb45d98bf64df22dbc4ff0a02436a2d9c427286e19aa253c1712a010d568ac82d882773f84253855902762ac419b84a70ab22a3c1aa8ad90ba64dd409d8ab106622a7c38f86e9064a16c60b887290faa54021aac4a72a962b5a09dc4a70ab204ec2d88a8f0dea1c4c43c887b0e8a1f8435685dd06a916c6253855915ae14ec56c871f094e1564374813b06960cfc6fe85970a65129e2e9813b15ca152c57584a729ce16c435285d30e4a1c7c38e8af5160a130c08a81c510c516c657285d3094e539c2c986ed02760ca4299455f822a1ab229dc5c7269d14ce8f788310bba4e62253cae50a962bac2e9946f094e14cc54c8b010df20c0437688cd11961c1c398954b06760cc42d685cd15ea2aaca6584f7039a01ec0b383610a72060c77e89f502e223041028f6d0c4e3d9a299c5d315ca51bc2a58aeb094e1c2c1ec946f0c9a233446586a5040e45d42998dcd0c9114ce180805300f2015c16a84170dc6434a253c173066653d432692988277174c25385590a963f8446588cd15d614cca73813b153253640b982bb05ea0ccc092929903be507c01a413b894e15647f085d30a66539ca3785591fc20b5c2a58aeb0b261bb43528331155611cc39082b50a762c043268afd10da1ca441c87d502764b24582413b8e0e180c988873102760a0419c85cd0d0619f4a9489168a773f842ac8331155611cc35286250cba0ad439085590a962bac2c986ed0e521f5429d85f30bf22c14340813b827619da29dc6ed0df2435427b954b15e914de39082b510cd14ce25385591fc20a444fa44c38b8e140c4c344c190ba210c31644a78d4a2b8c558807f0d4a129c32e8ae515ae52345478adf13da0b5c1028eb9117a22ec18090df1ffa1a5457085fd254a1c1c373828306325452253c4a7158a2b9456b86a50c9a2b742608173151e4bec43988350daa4c42260c4a7158a1934a7a9174894f174c2ae83eb1fc251ba24fc05f0dc253ba17fc2ff0e0112266358c7b070e32fa243c5f50dee1b62241c7052af111e61958329156d11ce1958325155511760349476886305ec0c081bb0afd001e24c80068857048479d43c9879210ac523442f81520f82216c2851efd10ae52183c9070a28e21eac05507810f266ef8a428787) (ReplayFast.packedGroup 6 0x41ca848f98867b19d46c4427d8d4229548b3827d0ca2361a09bc6a1035630bc0ac8113080a012403191710c6e194431981370fde0cf48b38367866e53e219ec2d107d6077c8ba81a98926189416b8dcb10560cf463580431f263e2c1b381a89057022c0dc850b052d06a62498dd91ee63e4c7c586a701d255d2021c49300ba020c0d48107008635fc3f8c0e71f651fbe0ef80490d421934906863300c60a041308dcb0cea375a19ec7f1235a4484406918f1056376209bcc2f03be012435091710c9a0b44092920d049a18cc32886370c4a06ac209807b02b2044c20283eb00c604dc04681e705020984405810d05ae372c33a8363250e43c419e87ef09161ff41e387f12242463cabf8f5e8ffb36bc83847f99f1a3e047358fc31f3504de31281df2a8604dc045850b2b0205f209bcd3b0ff206a409b47f99eee3e547c6852d093a1b9c1e595350fda36f47cd413780ba020c0838ddf204641c47e786e72a6a421c24c80070ff21ff43ba876b026e039416b91672075377e24e852d027136f63fb8006827348ec09c4d3ba11e41f47d18d3b0a5a387c0838dbc9bb33df40078f548d43077ca4586a103be1c340248c2f024a05740ac8063067e0d1c0bd8dd901123e247df81871d4137666e693ed00691a860248c2f03be04940318215018637349f7803486d72dd41b586a09baf0cfc8784daf80ba40ec75490871f9e09cc24c81a51f851a8624982730d4e1a826d4d0931c3e42026c1c83f0c5d1d7e3878545257a1b943af4d3d85120a445834d1b8dd61bb46874cdd810a02040438e90987f1a2c6d44ba98b4a148a5ced0b90a41248e1b280608ebf4f94a39465399ba3ee20ebc52d110a14ac81e908f0d4e425a0d0c52d002d044e0ef804900c6075c3af814f02ae194c16a949f02260aec10a86c129ca03340d0814a8ebf077c3af948a80c3018424e91ae8ebf077c0eb804900c6464c8ba82e705aa056449183d30ebe5392491cced0ebf022c0448e5b1e26061c78141d783be075ca4546539d720cd60a788a4858713e461041d780f606ac209804903be018c31b87670ca618cc9269175042622940ac812f03ae16b42a085ef058616b44428335138e0d1c6e59094866b16b417b82bb0dd225dc336850b243a248c68d8a5f0e3e0cd436a8c30866b0cd4069875f0959248e2948f2e858716b42eb8f1083af45d492681df0092193417b8637057622940978159023a084c90686330ca601ec3b381ab082610140ff806b00c6360c491808904c6097c3368d6d0a16550c3af82c3066e075a4b5cf290bba3c1a0ebd21d12d62ea47918b9d038a34a46ab81d714e92e767878b9d1e292ea66249585187e2ea461486eb05330c9414c496b92d63c7479b8669173a3d224b5cf1b1e5a19a4793492383be01242028413035601ec31b87670ca61934319920d249a45d410988a502b204bc6c182f7049a018c6d782650d0a09843488361196e372c0908d3d124625ac4b78d7d86524fe269ec121057604bc092862507d619b46b6850b06c60b0c0c08d3d0382034c2458dd91afa3ca46eb8f069afb35f44424dd982423d3c78a8dd78bba03726bec6a71af936be0ef917500c636bc6e5c08f0ebe19b26d7d17500921934109920d00f61d9c80a8337067e37846c4d0f104d5360e15d807b07d617bc0e086e71daa360c6c3c3371bc1360e1268d83011a022497e85f09b07174c31280630cda034c1b1875f09161e246ed812101ba35f67878f01030e396206ecd7d01ba039c7274d7d8eb612fc40691ad078e348479c8e5501b63d0a6b7d0b929c1142e37385098a1614226b6d20b0a0a4b9269ecf4d1e562e747a845098a1200d23afc37b2961075e37981d688571bcc9744121824210ac72b84591e911d6e3ad875f235a20441e384bf0bba3c2a202c411080934ee09981a52a4e06b47b04d23834a04da3c7c78f026d34867d98f7d030e3a5267cc54f0ab2297a676c70d03be18fc302866c891b123c249848d21193376007904098772a1c4fa828f145930be4529174973b1a9c4424b7589261a9c2624b4f893a48ea3c7c52d247510168ba88a5081e10140ae9066880b2d3c085803100522dd45ce9175080a0fac031878f1f2e061c75590c323851e3e08081a505ae04dc3bd87f501ce042c0ef848f0f1e1894635478fa5463de43c74b4f80c6077ca4d8b9d22ea0b5c5ba8405081e0fac6178b4f01864a643128c3b2122426c24a8cdc987730ec0ae8b9d16ea1014007905a9877030c94c86250112022c5ce917505ae2dd420283eb016630ec66ecc6b0fe24484abf4c6b8a5a0f2a61dceab030e3e5a617c2ef22e92e760a782d31e692dd60ac815d1f7d2d3e16892428a2f145c8874aed8b1e17e434a8fa895cf3e7420b4ae38e3e163c9444adf88f6414256ec0cf088d25ee27286ba925734dc1df8d66910b33d46ac8d370a963462117c1d904ea08ba3cbc52f0f2d08e6342860b047219da3d5c7ab1e2a068c78247ab835206947b1479b84761eaa39bc59d0b2e337231cc179042f142c08d41ab881656ac31c8033035602f410b4017802e410c6fd438d83723b42134cb3916fa0efc5b241e392f6442a036c06d00f9043603180470219054e2ce8c64822f1b7436d85810e5619da082c59b26690266221866a8087124c91f403b9dca527c04c8eff1f0e00ec81891cd022d))) (q (ReplayFast.packedGroup 6 0x3dd478040438bde010c294849b1902265c1f791631e79017616b85d30bae0044021cf4d21463ad4296849d0102458a008c5d12332142c67782df21fd002e024800700fa03dc005909300c602f494c80b703be01b467686330022126404390868023018c024800700fa02f494c80b703be01b467680d901ee002c7a280f31f9e06944838ea901020184319870d05ae03546bf808302063e5477782e71055002e0318049000e01f405e9299016e077c0368ced01b2241c87a870d0c66021403082d701ee035407980111caa39dc7568e951d4601740d285dd29fa0fe45ba880d10121dd43f1800b1a4500460088049000e077c03688a5029e057479740118092001c0ef806d21ea01f405e92990e1a018c05b8ced0c66021403082d701e604cc0088fd11f820fe422c80431eb6464c173882b02c500460ca80111dea057482e4011800e012403e80d503be01b416b806121ea02f494c870d00c602dc6768633010a06542ee81a500ba02042498d7f01061f8c3b480110eae20243d680af1dce3b6c1fc8b74815f012400381df00da01f405e92990e1a018c05b8ced0c6602140ae80b3015e09346fd904e8167001c024807d017a4a6403180b703be01b467686330e1a43d40798907057620ac0438f731a423e4c1288e2a810b187c45282d3156d01060ba80410fda183c3ac920d049a37ea020c45900820fb41b281750fca0e3a030c00721ea0184042804900fa02f494c8063016e077c0368ced0c6602bc48381df010a098467686331b96036a043c1df0092001c036807d017a4a6438680f3249a464c173831b02c50186024800700fa02f494c8063016e077c0368ced0c66021c3ff80af254a0182057c049000e01f40ef806d05ee0aec3ff80bd25321c349fb8dc5063626ba043c0630092001c03e80bd253202dc0ef806d0c4a021c05980af05ae14b409e877b0fea0f341b1866c81b70cfc19e408781b609cc0318049000e01f405e9299016e077c0368ced010e098412680b30c661c3431280f721ea03cc483924d1e5225ac8c982e72a660fcc0b1810d06360d8c1b8833d02420c7406e40db800e43d406d8f2d02ae40d206dc24d01664934024800700fa02f494c8063016e077c0368ced0c661c3431280f701aa03cc4838f4f1cba0fcc8c982e72a66058c086831b06c60dc47a581210eb6036c7a040878092001c03e80bd2532550c030c049000e01f405e92990c66077c036870d0c4a03dc05f80b721ea018c030808701b23c841378f2c81b3012400381df066a01b2043c00721ea09dc139924d1e35018605980af05ae14b409e877b0fea0f341e5836306d20fcca36850b089e427413b9026800f012403183eb022630bc35081ab000e09b405780b325323d1c312864d05ae4834030808904c6097c8618363010a14b467f83c6810b0214820827720250216137827320490186031804903be30bc35081ab000e09b494c8f470c6e18cc32682d1022620ac1f5807b08261944030920d049a0b5c31280b3015e05642028085010e041c8c7878f0ee641dc75687591bf5021e7cc8f91034239b2042c0b3015e09dc139808701b214b404240d99efa079c7b94087820e463c3c787730eb234840f38e8f1bf6407a042cb4f0279018616b8625016602bc0ef882b010e09dc139808503ce40ec0308f80810f3e9c0309092810b3ddc8118061820e1e3a003d17503be522c350865106ce001a009c1ad0a5e33fc3254007810e30bc0ef80490d42522c3268125025e4834319865102ba1aa4312917505ae0b9c177841302b2004c2d685ef0356044c0998541035a10141f580632a660c6c41580d921860d8c0308ddb08a2075c09e87730ef61fdc3fa864b010a421c0729071000e408a030c1df025e18cc32886a90c4a0b5c2d685ef026615040d683eb19ba039c24680850352018425d888481cf125c326920d049a18940d6805d07d603943fc87fd020e14bc09c40d9805a022428692fd0b05021e61781df00921a84a45864d241a18cc328917505ce0bbc14280130b5a06ac209807b00c6202c0f3826106360cf4256944c810b021407487f0810b12440d6805d01063e646ec8f5b1ee61a9c04290ec8027077ca4586a1185e01240ef80630c6e18cc168882b026e11441e283eb080a044c61781590d42104c0d586250c6e18cc0ef82d11bb603642498293034a0dec073801305ae45d2009c05d0106021c3b58d7f0fea004c1e38f9308aa399a043c081010e39a2041c083234d0dee61781df0d420b44319863706350a4e1498e790637023c373837b02190a4e22a84531ce9036622880d91f8a3f6c3738495052503660d280d91d5253f475a852d02721b9c0838ed51cd503660d2808101b2115c838849d0635115e040845108ae248c84790870dce12562bb84a929210f1609b84510d4206ac2098c2f02b2044c20283eb22e218dc31982d11bb6125485190931fba420475b86e70a5a06941b280d908ae0f1484e848b0aee524224ac27d001e41dc22c8eac84fb3f2c22c8e7e826f1a842098c2f02ba04dc8ba827d20d103961f581df21263f7482590811b9614b40d280e506ca427424a83c484fb04dc13e86a1035630bc0ac81130092077c031948b091b0b5c09983eb03be189431b863305a2372c415848d0f56194c07487ef211a003c7ec47ef810e01743b58d7f0fea) (q (ReplayFast.packedGroup 6 0x3263728dec817316848cd40a1939606546dd40598d2a4f6a012c6f10141006606d82f701b6016400c8025060a256a012c0190192529c02c802511aa1bd4389887310f220d43d081f9129a0a1c02c889701723a1485392c912a23d5c4aa40c980b2006444b88d5020e032445b832705121bd43a1810681c71f84a4740c980b2006401288d50dea1c44063871310e620d43e68059020e07e44a686612592255474d8f572496240a063c68b0d71028634a926a804b006402c895911aa1bd43888107019202e4034806700c600944a688970cca0abc148903f1fde380c449848f040a038c7db9274804f1c7c504402580b2006446a889725f621ec3f0810703f2523c45b401981b605d40138025018e1bd416981f9003202841d1815d03510286083806900ce22644c581e91d5e1934321401981720324154806900ce018c00c919d0caa01d44af80a1113222ec04b8dba818f009401380c703561954088898c818f009c06d810d004a05d4088864d0cae276c6df80c6804b009c06d810705a60c14012898d139e06a405391b702ba25c44d983810e3e163c0d1c329223100960ba80db05a600940d480a7236e05741c086f5020e49d44b489ab0e3e163c0d0c32925d105765d49104804b05d437a8019004a07f4126802700d2019c4c0815d21a217cc977411180d2018c34b40c781b60c140638110821b0c144c640c781b6041c182810d13c5009e0ba80c7004e041c37a8329034248bc1ab41a181b6019403181c30341009e06380270ab2032c2a7806900ca068c6dc889c834701a40328db91f5904464d280c9017201a4033806511560abc1028f170a5a3faa063c027020e06ac4f180c7021b0a4445540c7804e036c16980c901720abc0d581070b360ca437680c700ca018c0b081c303aa0d5c3ed810d134a04446bc88308223041c0e183570fb6032405c82af00d214b46cd8830804f06ac088802703ad04460d18027804e137c08840278a1e009c2ac81eb0195068e0d581a302ea016408380b900d2019c0318971233a135434489cf1156081420b81e703d6032c0e287411bce21dc3968adf1cdd079e06380b903d607520ebc8e913b5068e06d84510a1e0194031802709be44140d0c2d302c1009e0348063083a19540134175834605d447081ab11fa075c47c86f3020e1ba419480b9003248b4389887310f21d140d084af09a642dc46c809f115e1674aac83bb11ea1e6c46741a18de6153c0d088dc83af23f4034806309be107420b86550ca20e04476851911e106ae18280da82eb068c29281748353018c032812f02c1068e06581a311c236fc46e8fe10ab223f20d1c0db0196154c18288fc82eb05d4470413980d20194a5b41138642540206dc06300ca059c23e8139025e036c0838329022623740e18915020d0686374877d0b7a2394389871f0b2245ca09cc0db21fe04f44c640db827243fc083806900ca018c06d81a108fa059c08e81c30652166c0d184f709ea26cc4d285b90a81068e0d18350834b17d496b41a380d2018c3ed87df102a1d1428a8381082e12bc26f84d313c625c485b838b119607e44e741a180ca018c7dd40db8ab2032c089854f00c601940b380db0652041a06dc10703860d443ee88750e26245406d81758b7e27120aec98511764d4c0fc8980827b04bc23e413980ca018c0b3806500c6059409790ff2612441408681390ab615544ba4139927e153c49d41138e12394a088c559019502ae25780aa820f3f8449a8111124e1bcc3898873106a2484083854f124a044c7f089350222249c2a7812f124904de2c883ba82272ea44b383810c2a24b2083cfe10222032c083893482233f8449a870724c616fc0658ebf0ab22492086c5bf24c5041e2a98926820704bc8db40e98b4a2772073c6eb2511039627e90bc81b71bcc37a88e081b31cac33a40af815e38b44b29090810f13e45b7408594f22a145328a4114de0384526404ba2aa1b8c36f86e5025e0c0441791570a3e147439585a908fa021404680b701861b0400080d9122e06340b28ebb00961912042c12f22aa1b9428f80570a3a16a4180915705820214043949b006a0e6c06d40dd80ae389206dc72b00ae1b8c0fe86750166036487a835d02d103661b0879504d502ce14188a8815f3794a888e2081170cac54440878e9253941c98d6e810b0afc8aa4083a22626ba040c70706821adc35c87310686480a03ed521258e4d12036cad715d2153c56d4061822219d202ed27323fa514a021c669205d0106045918280271ee4a56400b9ab2327468440078092077c003807d00da02f494c800b0e1a02dc03182bb015219b2008d45f001f30e42a68c2c8017077c024800700da01f405e92990e1a189407b80d5017e02ec05b90f501e6241c0318ced0c66018404280d90ebe002c02183f3001e00440098f251e1217741b5401387e605d402091ad1ca2393c40685dd16e9004672e80411e81003e24783f305ae003c2968013079646b44068011097e017413e401183be174c0088e7d00823f1a02ecb75097e3ec422c8e7080871c3431282d701aa010c7878fc51fba14b41f7849d00262c5c7ed8f5f2a660cfc2bc4043816e1d7c386862505ae035405f80bb00ba010c19f80810a5a55fc3bd87f5010612748f19162810742041f78da8810318947a78e591e7a02041f789230346) (ReplayFast.packedGroup 6 0x318c2a791ab18bd090e0f6854704860bee332955c85df2f042ac8bb6848707b42a3824305cf31c464a854f18fe15648d58c8a848703542c78243176231f463b86f125d20c8c39686851589090e121865b075e186c06a84f705ce2efc6598cab194a122437885f51f1e4084187918085cf13dc121858f0cb610841d7861b01aa0c6c1c58f8f20420b7c186879105f632644438107100a2a5216fcbc1066a153c6e08bb2848719c439641ed83da230c088824284ef0c8c1908aac848707b446180d525be090c6308c6d175e31745618c670b1a0b7a121d2df11860ebc06a82ef0b1e186c06a865b06360b9c33380d509ee0e2c81082d71f1e41ec2118335061e19f484285f30c1209dc8c0948920ea18a41219508866b2f042ac854f176e16fc5d9431b98ea0c56653854f0ab2320c8d58c96860b0c8407342fb81aa039a177cbb5191a31c46478ac92876166419180e685cf2ec463e8c77158a0b7e37882d986464ba2121d36d0d4507b60f686fd25be54320f6c283044e186c06a82df0b3a4b7c12181ed27220b645da8c8d18e2323c19282e685b30a0c121860b03da16741d7861b01aa196ca8a93150dde1c2439782d705b22ccc5d88c7518ee31bc15a83250bea4c82173c38b01cd0b7e06a8c61175e16440b8832506290b661c582a885af420c83d85631f1d0aa6641854f194d0a4e1c5928884a30b2c0a2863881ab3f8406a41d78b4610f402f95130b05035612880d50e3a075c65892d928c21c1c4a9428598fa50fc653427d8b8e33ba0ebc1d704a2035413cd54b19dd09ce00c850929b600d2137c6db12a5075e06a859f2432075a128c10301a9093e00c8de2843700642d084fd0b7a23ec99789530b76488c2b785e9241e1b6c39a846109d6090493341d784a2086c0eb8c11060a086c12881d721fe30420ebc71104a2086c0eb833f1636093c15e80d50da61b1c50e871310e21f0c16c81ff040a302c382826e8437093c0eb82bd01aa09cc388827d0436180c4a986e70a0613f4677421b803209f4139824f03ae064c15e8341067e035410d82790bfa07d40fd850a84fb09cc388824f03ae0d0c1a0833f01aa1b7436d87050e5e261c10d86630c6a09e43408db310a509e638886630d8e06c46c88a39167608146504273849e075c1a0833f04a209cc36d87050dfa086c6568b41196629043c3820505220aac6c74273849e075c15e833f01aa1b4c36387251fc22d046598a4105220d3c3ee87c705b207fc1028cad04df180c3f986e725de19942818082849f0354128871d0e4a3034657824f19621a7464d8a3d05220d3c3ef8745135231a418282ed0556365a127c71d04a2303451e86c70e4a0a443a1413383aa386a06ac1330fba1c7c06a8c8b04a2301439281ab838a0d42099c0190e3e1c746488133192619fc4a281d70da61b1c43a87c70e263254105833f146a323c8a88b36826706ac38a871f04a230140d5934702661c7c38e8c9103ae0a1c1478ac90d0a08ec3c3872d0f3619e4304846d29b904ce38f81d703560cfc59b93470d4a03546458251180a1c7464886d30d8e1c941a787dd0fbe1f1c3a282db0d5a04cc127868312fa09bc5648e291d361e1c63894890a964af463f426f8e3e03546458251180a1c941a786a50fbe1d14356824f0fb61ecc38e8c9104de17f4301865e84df1c7c1288c050e3a32443418677044e215a0d5c71f03563252131c1c5117d06ae363871310f61f8438f8251180a1c948948a34826b071409a40d583ae0d0400c82630e3e1c7464881d701aa1b6c3c38ac904a2301437e8c95128a1b1c39283430356034c64984e50cfe09cc35d42638e3e1c7464881d701aa1b6c3c38ac904a2301437e8c95017e06ac64982a9104d06ae3638725283103560eb83412af2035209ac1ab117d035600c871f04fa324c1378c95128a46ac9a385c301a6035438f81d7067e2cdc63f8251180a098c38f8251180a250c4a0871d0da61b1c392834f0fba1f7c3e3874505b60b6435586ad026a09e4249876b146a1f5c10286a284fb006438f826f192a0944602871d192225140eb86d30d8e1c9433f820b146a0cfc1a18c8f166e034c102897b05b20a1c259426f80321c7c1288c050e3a32444a281d70d8e1c941378c930cfe0d0c069897b04e70a1c3a1426f80321c7c1288c050e3a32444a281d70d8e1c94389887b0fc21cc40e080d3069e0a1c1478ac90d0a08ec3cd87870cf2026c136c60929b9098e1488a3484a30cc40eb41e98cfe1ae2032c59f00c9079e341915283af1c847f08bc10e3e2ed40eb8bb70b3e16f42f585e911b622445d9854f1761075e39085d31fc22f0438f8bb5020651d20d5c7df0e8a4f6a09ec5c70a8504e6194859127c5044632f8714820f1c7c86b40cb872e1f2200bc52f002d01a6108944a80cf180c342867d1ee24c4a031c3f12005006600c8063060643fc03140658b7a17aa031c019060204f4083806900ca018c0b3847d0386047409c85410b5a019c4c680cb114204444d9891d02e2374c40e885880cf041c00c8301027a04e4033806508fa047403181670386032c2ac88dd114204444bc89091ba61e1497d41a98b5e05d209cd26908e9019e00c806700ca0bec3bf813882eb0c9439c415d864a2522088c3310031041e00c8301020d043604b825a820f0064032806303a2059a06dc5ab0e59)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc365d88c01061a13e4637858f05fe2ec4600832101aa2ccc43587c72a4628c21f9cc77041622c434585ad158a159c41191d8861b0c841864367856a1be49ef8f3085cf0464033861b05ce0f341f78367180a0c84648838b0b32504a1b3c38b0b320b5c6068367228a32a21b3c32106cd0fbe5da82d717790f369a381c104da0f1e14190bf06910b9e6468bb9181213dc19082e711620dac2d690d919450b9e5dc8c090642323427b859905ce328c186ca9f268d0b9e6508c8d268e070413682e705061bdc1a482ff19050b9e9a385ad038213dc85f82e684db3c34136926685cf2ee4604832101aa2cec1a482b505060b9c2f9926682330464186430f8bee0c3a1cbc2b503750c3e06a873d10664b22173c8551e621f3c2108311044e3c3208cc0670c360cf4173831b02321c144588337067206dc1878c9118e23254a1d8b370bee0ad437a80d50ab2460464584f5288e31fa187c01906720cec45885ad066e03542c7830f18f224f463e8b33084e17dc15a86f51e6213e463787c129960a7c9508ac50d164614078918b04d50c3e18783cc86c70ad437a8854861f1c140f68396836f19fc30181b72a5a151c1b184468233006408c894518e232542a7855918fe322c3e094cb0b7e13940e985ee82330c6c30d858f02320f1c63c833716660ad4950830f15890f1e1e383cd996217dc27b838b01aa49cc0f688330dde1c2439e82b516810f1e27b83cd03da153c3848707078e32121e6c38b01aa32a42fa86f123020ad419b8b3e8233006430d856502320f3427c8c6f0f82532c153866103d10f3619b8b33056a31f463b85f5279e186c06a944082330cdc06a838b09ee04646568b41079717d415a86f92301046619b84f702320f1e1c580d50bea1bc42a791810ab20ad459c83c5a3562cd21b1c03326d50c3e330899485cf0b9c19e861b01aa163c18d8363061e31e463e8c01084e0c84443882506f631dc45885ad0ace1b2c974430f861e22c42d691e719620e5e2ac8c9b288e5182187c61b061e0e3e608837da78646aca2f430f864213dc1c5858f01aa0df421385f723ce49cc2d6883310721cc48a388490dde4f54337830f10c90df606a928919510176213805c86c7163c19e80670c3603541b18c7d18020c8439487d506f631dc45881b71eae16b42108227020e1b5c188437b81aa0c849c4886a86c7019c1b1836b8e0a180c0db854706ca54ca1b1c31b06c630442a78c030ab246ac6034363867a186c1b14369803219fc35b81e90aca21bc414436386420e2c2c780d510d620dc9598cad023315642a78c9923563212033c06706c631846348c5d18ca16349fc836302322ebc1b490fe86c7019c08c861b06c60dac1bd8c71287632442cc9413064201fc602437b80ce04641b1861b06f60df42c780d51102451c0b8856a86fb0464033832506c50dee2c7836b00ce04641b180d518f24da488c832100fe30321b5c06702320d8c30d8c7519460c9464684f702210d8e5de8bb917622ed416bd3df23cd046608c830c83770cdc598411980ce186c06a811918e22ec463c8c7d0b1e109c0dd8c770e0a0c9444091470e6216b49ca8c6f18f631c463c84270e6246ac9f384e718e612e4332909a8377213463d41198c36019c19e81190b32035419281ba83db509c8f341bb90da21ac41c8875071649cc8598cb10d921c4a08cc59901aa328c653811918120c944358875066e4bec59d4119991a13dc190811182e24e8a033c0670232044437e93470c0615e40dd92450dcd04661bd8118801b00340c1c5ad11610466033816b01aa060c6308c6d175e3174192800d0b5a153c62f87070231060e0f6836b00ce07b432d818302d60ebc06a859905ae0e2c79f837d191e32b41b190b30d92090a1bec38b02d64acc41c887906c64d1464a43639076206441991470b3213dc4cf85690a2a108c29581ad26e61dec41685b520da174c273907e85af0d8c0f6cbb917622f049948bba80cf07b436e86e10dca0b5c1b2837d268e405431388c300ce1a1489b80a929a212ac37f437d82220b5e16b837b8cca55743f985470c4d0b5e06a82d718c231b45d78c5d18ce1bc42c6824285af0cf416b836b98e231f463b83250de2163c185c0d525d10b5e0f6865b067a0ebc185836305ae0d9636e84950e610d8e2cc80d506c90c2e2cc81ed0cb60cf427983af0c360c6c1c583631f1e0dac1858cad0a9e156464292cb19310dae06a836b01ce302a1b5c0d5060a05c464743638b32196c30d832306c61cb4342831b159e0e2c185c30b1f1d0d8e1908c0918224ca4605433d97620b7e5e0854f0ab22ecc8d58bb683db07b439582df06c6180c80a854706790da6190956886cf0354944436382220b7e0f6872b05be1c143019015066b151ca9942df83da162406a82df18da2ebc1b18c6685bf07b416f8bb118ee31f4378858901aa090a16fc65b0b120ebc06a83670842151c1b4838b1f1e0cd40b882de86d3162430d8c8d1772329c27b83250a9e041c64185ad1b810d9e32d83af06ce0b5e1c5858901aa0b5c19acbb5191e0c9407342d787163e3c16b817106690c2e06a85f52566039c41980d506161cf437886f9066e2d021b3c58901aa2ee41b2cca719420d8e3788243864a4ba20f6c1ed0a8e090c9df844706fa044419ec6fd0dce54c4989424384860c366368c5d0ab2) (ReplayFast.packedGroup 6 0x140c38385c711620cec48582790b0d1166677801902a609f400692f908af167c1e584e509a2532a1f9c15304fa00342b2954b01320fcc6774451a02a180c211d1130c910fce00c85650b3e0f2c27294ca84f34c8c7024153801a054c13c40998032034405f80cf01310fbe64c854b1909054e2cd827d05de003430d85bd0b3e0e5c45888db1c5e054c2de88b1072e0c441f7415384ee167c2de81531946328456685f90456275c21089c912a50fbe13b83ef01aa22048dd83f3182210162a78c0287e70fcc11590b51682153c59a43f3a8c632c21f7c0d515a22b3c8e48a8c872f254c13786dd0e12499c915932e871f05ac700427d9fc209f21bec5f50dee51021b1cdeb0b050c6e90a9413193509f6177800d0c360c6c1be838f06c60e5c2de827c872f31f41cb8c9f0b260cdc5a082b5064a31f42d180d522022b442028c8909ea1bec0cf88b119590e5e00c895d0b461fac1cb83ca86c730441f7827d18fa327c2c983f306c510162d18503098615fc6588421045641ba1f9c32101aa22048dd85a3056a540485a816b044e38042c0849f191213cca228cb087df31f42cd83ef0dde254a1f7cc1106420354435888123760fbc1888b4087df0c8406a82b52a0242d40b58227265e127c2798cb10bee21521c7c37d001a0e3c2d188db19dd0f161768aca871f00341be85a30b7a4be41c783c5079716f42f443c580321fac1cbc4c929950e3e00685bd06fa168c177838f072e30044a985eb0e12070c48a8b32872f0034177837d071e16f42d1854f12a617ac38487070386517c48a8b34871f0bb413b437d801a09e4006837b8b7a167c4a9869b0dba16ea1b3c31116650d8e677853b25690cf69398cb0862b006424194ca85df3f84177430f8d12454a177cbc11772003418782ef062a0cdc585431583ce50bc5de430f97322f04006830f161651d4188c70912a50c3e5d883038dea1c4c43980d505ff0ca480542ef976200345d78bb907162f0417785bd0a3222c45dd40678bea019a006cfe10019060e102835481230064967820a80cf0ad437c8eed2a01003600c8067001a1a2430d80d5030602446388bb1127a0c940f58c73281e221c41289bb18de1f04a6582e789ba0a9c35d428b8dc60afc89b92668307186c06a809118e22ec463e8c01064a16440c1837b18ed060e2c88881237605c445885ad0eca04e2048c28b0122060c9b08c948307186c677870703050a2e00681eb00cd0146028809d00424442107c5a709b21a244be91ab0d6e1aec14585c107c2198410782df8c065312145c5ed0e621c2492d4091978251d4033800d09b2169c2a7828b176500367f0800c8027004c964400d80ce02440068c71176231f463a861b066e2ccc16f82e715890be637a830a85cf0cdc599832501aa0b9c63c86830e5a16242d842e7856a03542fb822b25420c442c587cf18e646ac1b184f918dd0b7e37a832501aa1a4439681198b124ba2006c09105be003464a861b066e2d04192858d01aa16c2006c61b00ce024418a811905be003419b8b3705ce1a0ca178c90801b0cdc06a858d10d613dc17c83630ab217dc006868305fe326a006d0c700190be62c682f90d064fe459f400d81aa163427b82b50dea067c0064119864a0b7a048c067012231c463d8c010b222ec41908c7502324fe463c41198c361a0c19080d5218e28c46398107852214ca048c0670c36041c19e8119191a324c64a8c051922166c19080d510da504c3db874507020c0c564828f045642dc12b906f095e0244210848086071a44173d0c726c1046630d833d0232163419280d50e521f5425382e7168104661be833d0c360b9c08c42ffa356518208cc3210b1a0354975811885f3431c95a4107820e32542ac8c8b23565172083c61b00ce041c18a400d8ab232640b8800c820f0cf408382e78e12060e27b818283770a44520418381aa1cc42d68174820f163427b868301aa06ec19287290faa041c0c1838e85af46ac9e1418381aa42d411392eb2a7a32b2083cb3d202a10840c181068377163427b80d50bea046415a86f9064a435208ccb410ab22ce42a783c480cf186c033811905ce0be416b8c6918c22ebc62e8c65037613dc17f842318cd0bfe1cb86f9061d0b5e08c806705ce0be49e0861b05ae31c45d88c7518f20cdc00c84270dfa28c449e8b3305fe13cc27c8c6f0f82532c05e8917080a08141818ff685ff0064213858f127a035417f83f285af046403382e705f24f041d7861b06ce0cdc00c83ef05ae32442fb86fd146a25141c580d5166e108c64783cb040a4acc27984f51066533c63f883f20021f04a65862d017a19a494f8fe285af0e2c16b845105fa2cfa228c4f701aa0f2c65484238c9e44fa1b3c5990dfa03546468bb9194613dc213836705fe0cdc59d43678606196217fc5f906cd0be637e867f0aca4d1c19d833904da0c3496f83cd0b550b9e08c80670c360b9c6308baf18ba31945ff84f70b1a0bfc634845108460be463344238b1a108a229d2270512004e009883c88a32ffc5d78b3108a2451463344518642111e15a842485ff4d1c0e0826d05060d2417f80190dfa24e433f9347038209b4141830d079a174405f927b2b0d108e19080d510d620dc91343cd803255e487992f6861b0a0c0f783652a190b9e08c80670c360b9c63883cd18f20c34202d14518ed)) (q (ReplayFast.packedGroup 6 0x5262b5817502921bac1858bc1196606ec64f430b829215ac0ba800d061616e42dd45bf8b42236a2ddc6eb01aa1ac497488370d921844189c3812ad50c2e2b5830b0b2e16440818c8a86171bac06a92e90de6246c64041498ad605d40068bb9194e325c37481c50aa6320c0a48b3b0f9605ac0b894ed191905262cb8ca5129e003406a896d0b5a05242d4916d18c905260a489a282eb00342db88eb0ba60c2c0ba8591192a04a43898873106a169413bc12f04ed05d637585d301aa22048dd83131782322464a817109f205d4a8085ad0f4e2d02189c6eb01aa22048dd92e90d9a1bcc0948bb302e20c4a185c00d0b6e23ac6538c83191a1bcc2c8830a8b7316242cb859111b6322a2dbc5a509fa46dc99785bd261916d60b884f9274516362c8859d18c1160e38284db0dcd1606097882e837706ecab145798b222cda2bbc1c1274a0d22290c5210a0213fc0fb81f1006915ae1948325173115a605e90f6802f416c750906b20ce3cd400b90548acf1734069442b866e47ec24c4277a84a1852105c27717320c9c54e40dd859a0372077c6e10dca2a3a037c20702f900963e08498801b00341988fe100de009400680ef180231f406a833f166610ac344872d0b12082a215cc7d067e2ccc60080d527a2082a077cc0118fa03540f58c5d0b3a0ca48d5842b18dd028e07780a2855317d4101c097040501be7f082a900de4f0a154cfe1055101860548e0480330064030456380322e72020c019008114ee00c875e8a170064285450980321422040c019010114ce00c8dca8a5f00646b6452d80321e4a093c019024d11fe00c847e8a1f00642db44eb803219b20a4c019029109c600c8270821f006408744db80323732264c01928650ac600c82b081bf006406f44c78032490a25fc019293512ee00c860089670064932449d8032531a14dc0190535126600c94ca892f0064a66449380325392248c0190f7d0cb600c832c891f0064a38448d8032136a244c01928a911f600c84c688eb0064a1a4461803237421cac0190729116600c91f688af006492a4405803249c21f9c01920390f1e00c8930878b0064437429f80320a7a1b3c01921850cf600c90da8637006486f40d38032034a181c019218100d600c803485f7006485c42ef84760bba154c06f001a0cfc95a8303193e186c06a820d8652246a09fd54b0b5503ae3c3823b0dc61b6c786831f01d61cc2083c8410c5901be7f0806e8123212c420406f80de30448d5840480df0244012800d020e07ac1d7859b027e31b41428c8909ea01bc28a811d293e0bdc520820d0b3e3254154870511620d042d681b723ce32c2154ca41168232b43308eb9040a4012106c3291c5e1cb490c8ad12a0632c414485f7282101be0f58c6d102e204c41c87b7228e0aa42cf806f15a2025c106406f992a0cf411d806f05df09b439842a98f6e38bc3968ad12a06083639d8a40827f07ac2cd810701aa0ca42a78c5f07164462048c025194e0034048810780320af43e085bf06820d0ca2a813f24e1009600681071802009463983290b2e3f8406a820d18f900960838c7b001a3f846008c7d055216242c8859d0e5a31c462e86830b7a440463c8ac5051e00944588c7685530ca406a820da5d60cfc59941079fc2041a0a9c60927d5041e0a993c302a6166c30d820d193e0ca406a8107196509f62d18e00841b054c2cd800d01aa0ca4975833f2569054e8d5815284170ca49754107820e29020a9ccef02a61624006861b01aa169c154820d1806317c13e83290716082c9448c84841b054c2d3800d0b120aa406a854f041a3044142832901ce082c656415399de003430d82a902a61ef41778c03190e0ca42cd93f885df166c00c80d50326440417088310fb6153c6598c1115a222fc0e183410bd617c42e184da85c30ca41958aac82a70aa430d8153041a09f62cd8c0318be321c194831a841b166c2a7861b18220a1465883292825054e1bd82a9001a082c106854f18fe300c62f838b02a5083630d8c95182231b41428cad06522b8a0a9c72d001a186c1058685190a054c563420b857a1c14241842f05f5054e1938ae28123153c641400d801a01fc0a9400d812231d4177832502a609f4006861b01aa1a7463985970e2a21ac3278837244e31da048c00d2a96003404885a30b120f1c177832502a609f430d8367078a186c00682ef04fa054c19283c7012216242cf83670a96082a048c00d11b60f1c177832504fa00340a986fd0c62186c106869d0b36082c1f9868910fa0f84048854b1806321c5198c8508a60bb456340918c9e024432182e120590fce30d800d05de09f40a98325078e083434e859b0416152c1e2cc5f190e0c6e1c5941284170064603894b19360c6c344820b193228dc22983c487df16f499794650b05083600c83c705de09f400681530cfe15941cb820b0b360c9430d80d504190f1e177832502a6003430d80d518121a7448d8c9686cf4d1c2e58571078e3c32106c86b106e489c1f74153801a09f41878152813300643448565087a083404c82790c7a08d4498914f0cd509e6344843d041a0a0c0f7415384fa0bbc006861b02a631d413c83f32a960d9a1f9c019127a115a1b3cc7d18e6154c637427998ba31f406a8c010642167413c891b18e509e606a85bd116231dc8e4836682a700340a983f308b2) (q (ReplayFast.packedGroup 6 0x2e92426c53710e520be192832b155120b61948c1890570ca462248238e0a142a40ec3771a5520662c88b76889300c4224481582ce1f94ad447b18f620f4c2474813894a22c20c8c19108bd1ab62ce86ac901b074476548098e0a254a3c8c4270f211efe40487bf16ad20262ac855316a51ffe5c0855916bd1ff62cd859d0b2232d23fcc59b0b2e34123fbc59b0b3a32f23f1c59b0fc51fd626684e109311fc625287308fdf166c2cb8d088fdb2d642a78b668fcb05a408481668fc7167465f477d8b861df23d5c2bd0f55172e17d82bd05a605042e594e08faf0e9402985228e7f147439f81268f930b2c3d547c78dea1bc45c247bf8a9e2d923d6c41d083e0f4c1db47ab878e0974ab747a786ce527a3cac2972261192e325832706422a923c9c09714911e3e7398e5f234a3d4a2f2c7210e3a28621cec68709aa0e7c2f28f85239a17fc1ce46398b3618e23c3c3cf095918a699f86288e2b1bc438a47858dc60afc160877f872a465a369c3290da51dee195832515491dce2ac8a568ed70ca41958aba8ed32df42ac8b5a8ecb0e340dc921f05a91d7e5898553161d1d6e1d28393091d1d662cb859d16911d5e2cd8c128e93166c2cb8b568e8716742cb8a44839307240b3473b87ae174239ac59b0b3a2d0a0adc70b02b51c962cb859b1a0501167038044825b0ad40964719838a474238ac6f30dea2da22cac3812131163e2c785951a711c36280833c8dff16742c88cd28dfb03c499b46d7884e08ac04b8e9082ef16742c88b46828305dc0a046d386562ae2356c59119991aa634691528d4f141c19e46a38e421c745fc46a186560ca44f4469d856a019a197c5550ab633c2196c301065e0cb423ac1cd08e91a6e390871d154d1a5e2e080d28cdb0e64aad421baaf2086a335ca590a9e298a085c10b2261189667c8624801715740054667a52e452c276465f883e06d40b04659978e154c5e5407380e630c42a78c228caf4fd48b04653a66e09aa327c5ff03c5132e26e84cb01a5075605f80cf03a9011638c8045083d192e55d8323174d1916194832506562a6a31ec033004207f231cc59d197107be0e889dc82c707bc33c404782c6059c02392e28b0b13f42d084310216161231bc2fb0dcd18d61a38345099d0396072913089c713f437344cf899e138c069462d87a6143431d4629a83a340a312ca4f0aa6294a30dc6470019183e39585e10d6d182e09581fc875716a427f82fb024e0eac29146018c0e1b8430281270a3917b6641854f18e917ae344934a8baf1cac35c45cb872600d22ddc483068a086a163c10b0301086e17c83030435050e16381428563142415845b7815251a22c0c71d123515de1b388a48adb141426440cb85f6032a2b5c4d90f11108e222867486d70eec439431788464052033c22b00cd0c362d788c0801b3f84006426d8cfe09b2185c5771161083e2e88730841b16bc27c88c0825b08ac909412982e213e42dd400d86160032033c42709f205c418b856c801b019c0968ca70dd630444ae8129001a035409781bb041a327a0ddc5a51bda1b74107406780ce04b46538129001a327c3758597178215ac06a8881237606ec56886eb1782327c2cb83bb0fb630440e2944e837704bc34588a51b662d042538c9480cf04b400688eb191216dc64a84f9178204a40b885a50ad6329c0978e2f0a46019c1c08cb103d64d8c636412d825a06ec604800d057a455c17b93531636302c37a8705116243448c985f30c924b04255842e841f0be4186412d837604b4374800d01aa0dac170812f22ae0bdc2c08589041d16060c98129001a1cb434485230a3a36ac02b82fa86d71ba4094800d01aa38bc2c4812f114a0ca4107412d837604a400685a51c5e04b417c85a5057a48640379130861b0d0406f42f98b8654720ddc1bb05f2301c2cb8b99001a15ac37480d5110246ec18685a1180a05c45cc800d025e15ac452950116350c3600681bb05f2301c3b8855318050be60dd856b001a04bc17c85970b2246dc64542f9801a04bc45286e901aa083e48d82f91671082e17b8580837704a400685a51c5e06ec6048b99025e46dc6f68523180a13cc36e838102e20c3460681eb26c62ffa0ddc129001a1694717820b025e46dc0f5858d025200340978ded0dba55e42d2852311d61ba406a91ed038617ac2f885c309b213944ce80d3068a06ea033c00d11d6322464a84f917821bac09480d5041e0c341b58709195a019c5a045bba86e4762186c67f072e083c398826d861a09b2185c04b001904a6006804b025105264198849282d04a60068149025216ec7f0830a8b77165c2c88c07025a3012185c129181230440a4800d01aa455c17b8b1b26a61bd49748c0b21a20b8474d85f7181904a67f081288437516406941bb81aa541c974412da36e04b410d4129801a05248ab8665025e0bdc8db81bb061616242cb85910a46325409485b9870249d2185c6eb065203549fc82a10d6221cc41b92270c261b241a087131e8e32c43f98cac837700340a4915705ee04bc19491b701aa329c6468b3b0b224baa0a4cfe10292303c6048b990ad600340dd8c070dd603542cb8887104a04bc8db8c051376300c3b892a921321cac5ff83810f22109c5718421181a405460541bb829230442b5800d01aa23ac2db8c03180a1bcc98241499fc205220bac5ad126d) (ReplayFast.packedGroup 6 0x4bc2dc909883570e04a7041198d161e92055c55319e5016602885531891014605591ab01560cbc25980b10722014437a84790e2621ec3f088730e3a0164322811905fe06aa02cc0b1057a1bd438988790e8a211438e83290b1a4bac02c921d0ff2140c2ec44b3815646ac055832f096611e22c6c7ef157e4ba21c8c1f9065e1a440558479218e12ca0d5c1ab15b5046637a871310e61f3438e81dd29fe4baa028c47900a20ca437a871d0232260a028c479065e02ac1c880508ad7044c0c4891480a30144259d4070dea1c4c43988350e3a0ca42b592ea80a31a240284391872202ac1978479280e12ca2b5d2c90e4912ce717858909661bd4389894d10e512ce37a871d1bfa4ba21c8c0ab065e501c0fb8191857a064c34487070f8238bc1a184b307820f1c1c8847b0f4a0644135450189ee213223cc0ab235602ac19794070a021bd447f871d08f24ba2280c1f9065e4324055832f280e50bc73144b385da1f0438382bd06860d0494580d30996026c24040518b4e15ac26c88df269a073c028904688b7132c35d432f815646ac055871d065e12cc22d875689e7081474544b38dea0ca423cc4790aba156417088e909f604bca70917d0702433c369432f81561c7419787570e3a116e3b8858925d50cbe05583290dea0cbca1781f91cc50cbe097909907021dc439591b703f21c9c38990cf10e620ac416892f10a630f4400855d03ee455c2138861181207c422d8c4f0b9612bc3e083c70d75064611b860d0965030619e84bb27d502ae06080ab0322370c06086f50e2621cc38e82ff018202ac0c884f30652169c37a871d25d250bc19784d30b2214042f444f38e3a1bd4097908b0702433c19492eb236e13ca0c8c6f50e2621ec3f0819103f2146c036948f0c49146e09788b683231bd40c892770c51064637a812f014e422c9c181908157030428d86390b1a0ca438e89250155163609791b712ce0ca437a871310e61c7437492eb0b1a1554aac85911985146e4a580c10e3a146c03683270eaf32dc975451b8c721bd4060871d065222743ab81f50746146c97446398dea030438e8941034250bc31c494d8e3a0bfa4a5c1f90dea03044a5894d12820ca405549418e3a49dc4a0494b81821a2c4a68935244a1ff437a894a929b1bd44a6858919ae32dc867812f2849253637a80c112971c740d0459382e2044a02cc0592812252c2c989f0904717ec411494b80b250244f6494182061ab40d048b7925203923f1c2fb0a3902ae37a871310f21d1438e92eb0fc602ac3fe489d8dea1c4c43986e92ab11d5e3ab855d0aaa33123abcc5f0aa6318a2f6ce091c1e19a46fb40ab8b7a162440485e9015632ea197c32f0bd914062de8cfa89e71ab4053800d0aaa164468e41918322349c2ae8c828323155400640c18182064445b84f328be1bd43898879108a21cc38e81f9113a140495d875725d2153c47445018e3a25048058abf0d4250243b544f38206169409781f91bda52ac2918501075213cc19e49438e0a0e3437349419856309ca048a20916f22dc0608191127f517c49ec68709be195435b48b783221a1c91280c0916b52848a195a71c350646a178c330322153c61247fba9ee105a161d44905850646060812f0b4a147429181030dea0642279c193116906461c084f30e3a1ba438990cf10e624bc45b8c3d03220eac0f886d325d1064640f8801183224f4213819121891c3638e85f70c224e6c39e40c1818242ba072c3a90ff61c346e340c180e624fc38e86f5025e0e8c08181f90a3e277caa986e50a024ba419e86450182039249fc6f500e6235e3898873103e20d40978103014e4b2446b493d8e3a20c2164c2c9046e24ee18f956f052d19b6336833c874b2ea40f883a491af30646228c3311ae30f202ec38b00b924d62cf8e2e9263523c570492da91e2c0c1a7492783f24b245934925a5d616244c149238736123a490cb250ab22c7a48ed13926290e3e2d1838e8acf173c2b3490b966615545a9489d91f22272450cb8524e62e323bec6e511410b2e26f877c82830b2c0a0464f8bf6193a173c68905cd10ae198842a8d8f0c844e9407d8de201f20d8c6c70361223e326932682b719340ad40698c0e01a228bc3710a2d1006200849c90fb168c43e466d8bfe19b218cc6e91a3502ce18c80b285d30ba444747fb89fe1fea39cc7210e711b0e38e86c285d71bac17542e38df20b8a056c59d015924260f093f689231b842484231864208c2243c6eb090d143eaa8850e920f2a445b684b7216d240e1958325154d23b619488ec91fb0cac54548f986562aca47ac325161123c61928ba291db0c945cf48e986562ac2472c32906562af2470c329064a2e6a46ac70b0dc62354247438d8dca0e3499748dd86e6015602a83b68c6f1c1431b48d983ee500a005c711001518de26d863691ab0f7432448cf8b2e341a465c2d3270a185245dc59b0b222d5245bc591187922be43d87e1051e0d3a455d2eb16f522a62cb8a9291430afc09381c7091d176e85b85db117d22768058c1e880b0d0c1a084049133153c61442c38586307a44bc5910b3a3342449c5970b3a336a1d2c3a50726049c448c2fb1bd921be374886b25d220dc36486f30dea18445b3451ba33216244b1851b0a4613fc0934865864a0cac4f345cd8b9a126242cc32506562a8a429c3250652)))) (q (q (ReplayFast.packedGroup 6 0x2cd2056c0ab00b21c7402886e9048e146c0fc810311d604bc0bb8967015a20c442d92e90de61c54a838b450802241a056cb210aaa2c6a055c0592356014402c80ab015a05bc2cd8b5882df014402c80ab015a22ec39a85890b7a254c2f486ef09a6433c0068389121502b608188eb025e05dc05385790aaa16445b140ab80b246ac0558051015a4fe43f640ad815a016402890c905d502b6055871d00a202b4974886f0fda1bcc5a2838b16a502b605580510fda02ac02880ad06524eca056c71310e620d41948b1d2a8e2c7a055c0590b4a04bc291838111d61c7402880ab02de0bac43740ab8b4a04bc291838111d61c7443782eb0312064c19740598156014402c80ad0e9102ae02c80510e3a1c44055851b03f20bac95a92bb0ed2039637892e8815709dc055805101c909de02c8051015b501c09780a7215902ae02882db00b2501c13b405980a21d6402c871d01560d5c0288711256a1efc97486f1111e1da2055c35700b2014438e812f03f24ba436591b701562c949d9855d22fa2c6a055c0ab22fa42641c080ad166215745a440ad8e3a1ba41c88a9316e2109c05643918e3a1ba444388050aba29ac59b435780b20144123c1f905d50166028875900b1062619488f480b30144123805901cb4fe40c4405986ae0144123871d00b24ba437986f10dd221b441c812f236e0e441cd877121321cac1c089b701ca228447787a516750e6e37986c900a22a445b38b45040627fa1c8cb27164216544db43578e3a014412392e90de21b2437488310fb621b441c8711072224840c487bf256a1da491484850b5638bc3ff829106ae47bc2ee8b5721662d221c8c051048e1c7402c92e90de21ba44368839025e46dc49380ab21320e044db80e5114223bc08c8b3a848f014416d824705d70ca447e42db86522482123c051025e09dc8db909906520e044698b1d164e23d459190cf24e6146415e84270dde20ec59488d9100a0464123427786524ecc46b90ae845f2c342ac8b1283134d745ac40e58e3a49cc5bd8b4b17121e445b940ab8dd221ac43a871312364e9a02cc71d0dd221b441c855d115622545a4405180b201446e180e480a302ac02887f70206225a055c18901ca02ac028822f0dea1c4c43d87e111ca1ba443a886b04ee1c7ca4786f50e2621ec3f08a6d150601940e188be84ef1c4c43d87e1125a27ca117c05101560164072818911ca08bc8d5893d28c108be37a871310ea1ba408194c110d62bc44578d48831306240728dc300b1062602880ab11ca039402c86f525d22af460d8097275a167c4c18a2b18ae0aac1468d730786381c47b40e580b2014407288930a360642072c0ab00a201640c480e50dea1c4c43d87e1045e0bac57b422f8a361bd4389887b0fc21564570871914ad039602c818900a224cc62483a5025e03920c4c0ab00a22394117818925d61bd4389887b0fc21c8434d8bef038a474450c41898dea0144117871310f61f8405588e525d6062416d827705d7523c53a4277857a1bd4389887b0fc221cc3c1913102d60baa0c4c2bd00b21bd4028871310f61f844398783015644c40b5827705d64f4c66d809703110bae0e2881b23a21e4a13bc10315e108be02880ab157a306c04b8c4911ca016437a92e9275a0e940c4c12f26ee13f405c80a507363ac46ba40598156014402c818911ca08bc13b859b0b2234340818d4084ef4baca0585bd15f61bd438988790f4222c46ad93f314f908be05580510dea01643898873106a08bc2c482770b360baa117c051015608ba0c4c6f500b21c4c43d87e1015601440c48afb1aa207148e88a7c8313239437a871310f61f8443987cd072208bc1d9811303120d421d9c59717dd08be472822e8723239437a871310e620d415087230b1255341c882ff119d0e468ab84fd11950bae37a871310f61f844988a5685b72bdc2ac8ae0845f1bd438982a110e501660288c4d045e016416d8c290a9e46ac61a42db825e501c0538c350aaa3032117c051183602ac37a822f185216641c588e50e2621cc43a883505d508be0288c1b01561bd408193ad0b3a239497440ab83f20e4434890c7015505be348922481570e441268051076602ac19484b30dea1c4c43887c310e61f342c68d0717de0ad408990b5121e0b6c6bd816f045e1ea42a785e68b1b071448a44b3825e501c053930b001902ae1d98051072212cc05581918b36233a055c32903ee1bd4389887301560a846a840ab86521bd4389887b0fc207141ab80ab05221dca055c5591a2a064405544b383ee064c1c885a9025e07c43f143b380a20e4462483a5025e501c05390ae872307e41c880510dea1c4c43983b306521fdc25982a119c112ce1c880510dea1c4c43983b306521fdc975887b0fc220d4259858d126a06c453e91291abd1636367871f19fa42cc6a044b380a20e441d983290fee4bac0d88d510ab2343209ec151027911e60d88628827b140c383813c87671bd438988750dd207e419483b3065e040c4b7802713610ece0fc83290dea1c4c43983b319b633842cb82a087670ca409786f50e2621cc43a86e90b3a009c8db82a11a810e460fc8390874b1564614439180a2306c6268059072223ac614838b28350e4602c8051126630d444c832f8b4a04bc2908ded074a13fc0fb83b280b3014462686f5189215646148059186a) (q (ReplayFast.packedGroup 6 0xb8c05a873085c70c0436541c9809606cc0b6866300760724092866c839301fc38381c884134ec427741c980960b440d9816d0cc60f543ac41b3803600b405b80c50326000497f81f9041219941da855482db01fc18081b305aa014c8ba816d005e0a9a0d9c07f0e1606cc0e6802483671b8c171836082db0b440878125099103060c980010d2249f201dc337060201fc380803b050e06cc180807f00960cb43318efd0182527c16a818d24f61b8c16081c9240e0a8c1e481f902da0ccc33184b287930c04a4f818d05aa0a8c33184e70ee5072693d8efd0cc60a1c1fe81fb03f20cf40e483fb02da0f24199c5ed1bf232a41298b3e83934ec433187e9296a188c225872b11b5030601d832d0366012c03f805305a2117409281c9255a030419941c9860201fc0f889d9005a02a41ed829b0a7a072222ec2d100a604941fe81f9255a03021fec3af07f90cb601d81b3060201fc385832d05aa459c371864106020b5403f91670cca07ec0fc92ad11a90cce9d8863d07c500ee02581b309ce0c04199845d0cc63ae47fd803b146229042ac8a368793198c1e4445d86020ccc16a86df0dca54dc03f830106660b540d9804b08ba07ec0fc871111a911762738665075e1a6a199c04b03660c0419686631d723fec19981f90e2206cc025832d060204ac3318eb91ff60ccc1688125018201fa1e4c4e7092d0cce27383af001a0f2425a907e865b012c0d984e700fe049409582d10666064c00081f906590cce264831b065b19943ab800c807712d401d42f5867a52ec39594aa83670c040d9870100fd06ce19b81b2829b053416a86e50dbe14fa0a6c14d0a810a9e38584db0c910a8e02b845c836706cc0efc2a700fe0a8c388802483670c0403f804b0366536417a82bb02e6051c38783330eba077c96e948d26fe53d20d9c30106c2073403f81b325fe00920d9c361039a06cc03f8193057a0cb4a4f8125029a14ec2e283df07b61af419e86608b8b150495e85c5104e46143ca453b9dd251ac2a041df8e1e0bcc0ef853b021e2754054863b28fd156e2ad83b48f230a9c012477387f200323acc4c100190ea61d48a848d4f4c549f586a68eaf191c8f483f88e93180c2b640a18142373a25bc1f50bf615b21f8cebd1b620fc47328003096e061c760456da48215b401a44b79d9a0fc476743ff91b242621fec66109ce15521fcc3ff07fa0fe471643ff9c320ffc83f44718d121cb423886ba896b12dc25a84bd149512de53b84b714891cd66598c6d0972327a03fc04b00fd1c9e889935f015d0ece0fd82fb0a3d0dbe02b808f06de0eca259c4e709651c8e14092a4855b0ce4156471183260002379d1cd23891b2e24b800c8767123c1d9469b8966003208fc11f0a3d18e636e837e8c0f3d5c95286608be337542ec45ed81aa28c44f58a2f0bcf1bb431540f981f2530a2ecc6770cf2023c12745cb840a1e3a2dcc3c107ee00322ccc43f0b0d165602991150dce14b42ff81fc8b1f255c49c8905117224644a245798c3e0d2a021c043043e17b2021d011008640d21f6d4611a6a345c2a68cb080c7018c1f64165a38205922b1cd1717f625246a5434ba8520ed20ffc34b03fd156e1b686468aab02bc0064519894613ba28ac3e107ed13c6054911b085d0fee25f836f03ea0ed2079c0f325890fb66fa8df107da37ca1fac3af220211ec97e406380c60fec1fa8ffe80c7018c80340939fbe024c7f644c19c2e4b9a259d0671c1a0fec82a44979c1a419c1fa905a889f1b8c1bf43c38dc6181430383b3824e0b521d4ca4d084e29ba03fc07f0602262419b90f507210e961158ae482bb2fd45c5815d1a8501fe03f8cee8737204c1aec4ef25220d82171d1670c910b6e2fc869505c5091e25583e110fa17420ffc24703fe0b6a1abc483065f1fd424b85f083ff01fc4f083a5150a35a418081f9160a0a341ab831b066e1c1c8d58b951aae54dc0ff839b1fd204741ae832e874b0d5c03f91ab1ac2012c68b86ed0b360c041d2949f05aa2fec37286df0dc61c84192886b106e489c6b283d92a650e966ab811d0737012c68b86ed0b360cc45fd82992a96352a1abc04b00fe345c2cd83011a6a152c6ab81d1101a2624674827f065e04741ab8d6103f20ab403d833707210d5e0258d171a6a13d44f0838b0a2a205c41c92b31aca0bf6180898904fe0cdc241833b2b4e0e420ffc1ff040a056c6b242db848e012c16d8cb11a2e44d42a68d57235634d216dc04b06024b6c8df82fd0dbe0b5416d839106ae321c63c854b19350e4618081d110290d5e1ab91b30a9a34a21abd11f1a0d0cbea4f8765239a231a16dc159258909de3ce8224848f3f8462c420189820802005cc9d001631ea078d1b701e107ce2c78ccf0b163362078c929075216a434694ab261e013c2b181f3013a02fc078844f09e105be663854f1971037e2d383470e1226e41a280de815b16742c88ad2815716742c88c1480b31644610405180a20164347805100b22dfc056816f025e02ac8be855d167d02b602c805116562e1c5bf855916ba04bc2cb83290dd202b427d91b70a3e4eac1c0886b25d220dc464416f8ab22d72056cb7f0157154c5b5405980b246ac0558059015a01440b78dc30e6905be05580590e3a014437481f905d605bc97486f327661f4c9368a9082df014402c80ab015a24f4485854f0ab6) (ReplayFast.packedGroup 6 0x2bf2084cd130bf20422426c3af001a196c1c38eeb1f1e062c75248458e3e1c845d0483f9a66344c2a58d5487c7338c5fa8b8b1aa6350c57e809707c520ee4f0891f119a25cc48c89b4905b0ca4ab288808da31c7c39086d103be2f0c29e8bc8860b0e2c182482b8a0e247222ec45d23d906e618c81b8904f1bb448d40039cca3b0c001481b85462d846808cf71a26343c5e8881b2872121e15a87d5090d206e5b08d1715ca07745e848178c2249cc2fa8d649027471c260480d87164d8a402c721123511262248e2690031b6c93340ab86562b045978c1d18722eb40558c430d3a316237fcd6919d62e5c69b8b070dfe353434e8bfc8b671a542d947f9856a43523fbc5c306911fc65bc8b91172a025c2138ea68fdb1c8438e8bfa8aab316c628855518a91f4e6a18bf5148e2e2a3cac22b04611e4e6218c2d0a3b0a646254115a5c20c9c08a41b998a21474616413180421b6c09888290f2219da0bfc1b902fd1e4689b8283069200cc56e47819efe1cc23b4c3ad27751d661b988a68263537433a40cb8262032c093442388361d62046c5d9011a093c21180348ecb15c439843338cfe0ccc13686bb0db6528c93344578686115a3aed53b0e610cce136837906651d5e8a082e7a36e0b9c093416da22e05b21aec35d0652153c47c4749849e1c3c3738033221d1cd641f88808e1f093c01a890d0ce91c2e390855a8e03166c2c88ad88de71ba4975886b25d220dc36486f1279e18441c58b4c8da71b7474e932e8d9732dc418469b885a22c232cc4f7033d18ee32280510c76130c31f85ed0c974874974463f8e3e1c8413191cb17c518ee322871500e633d4a0c806c893f044c24f90b48c731c84304c6590a9e15645ea42638e421c7c0e48aa11742098c5ef45ed8de21bd43b445cd8e3e1c845e4855917bd02b60568c168b8b1c7c3908bd30aa62f7a2ccd2e925d61bc458a40ad815a506437f426d84da1cc22c2c2b50bea4b4a0ebc5bd04de075a2adcbf10ab22f3a139c5bd0b3e0e6c139449f844e05ac24f432b86560ca45604297a71a0a5c066c0cd048a55ba2aacc591b262b022a2c1711a8915061218ba68a7b0e2c97890b28a774d4c0f945358e264ba443986d3118a1daa28ecc5505263072193c32710bd146668b8ae517a22d840ee8c2c89df025c78c44c98652437225acd6324da3142259c28f214111c61948c5888bb11c422e4441a38e1ada0d2c86d034a11021d6c3ad1245128e5fa822b15f9113e2278bc4892f02a488d93fa88e30c8c1938bac88bb2aac1908ac0889f30745a88ad503ba33a2220c64b136e35921d2cd17074a2f421fec6050c7218fa1fdc6dd0db60dfa10ec6e5089d03de07b84ec81e7182410e80f2839707040e543f59a16346425c8cc087c705c43c043c19bfa153c4764387870e0f0468743df8b36164468040598b3601621edc11302e23402064c12f01910cce36d833287ab1a0c33a43c9a5d61efa1e0c3850712338a1c3c3870712330206cc0d908610dbe8528734823f0b5437186e50a3a047c395836f0ce90e6e2cf932a86bb0ca447440c981920b52104c2bd091e0874104434b8dd64c5a0b1c3e3240e03440b143338cfe19d2196d2c9244e359218dc4990fe210cc24040c189321d942e4859880e3182401984990182110403840c18662126489b80c085cf11142c240c188820302171c3e9082d0ae64a48d3e82bb057468742a38e3e1c845f442098dc603cc24741df8e3e1c845f041c98e3e1c845f341b39ad24fe46b1416da7f244646729227071634420a6c977131e271c2a589a6821334045e88cc10b6633da07ccd19172e35344a48bfc81e710ec76240c18c1219f205ac3790a8e1052059c3d70c063aca044c4b923dd01fe37186df0e6212a433e4019860203cc00c404f8152151201dc55b07f1006600c91ab00fd0066180807f0e020cdc01d804f011202d403f801908e20c041b080b3240e009426e80ed090102ce03f803b009e022405980b583264b7400040b3821222c2021c043057102260ef804f8032012c01d830100fe02cc04480b5240e03e406082d50dc60a8c240804f091e0f6c331955b1c4a026c24c40f989460d72060c6630602014c903808901820db48f981f50925030618084810ee607e437940b5807602cc0448019060201fc1ee80f905aa0b04151833d0169022604680890326000497e80c081f301fc00c804b0602014c16884b723e602d61cd80b481670064025803b060214640a680b305aa473416082a309020dd419e80b4816700ec02580190a3205340599207239a014c07c8480829b006c044808f0326000424081f923e503e61b691f307c607e49d840b38032012c01d830100fe1c2c1ef84ef239a014c16880b303e207e43a483c1000902ce1688053239a0f7c277870b0166081c1a584db0992120428185352256059c34180f8816b19943b94019809600ec180807f0366006405a8361029a042617385cc816b012c0d980190f2201fa059c2d10636165437381090c9d006602581b302da0c0403f86630032015c0fd81f7001a02bc10480b28033012c0d9816d0cc600ec180807f03920b54160866d016a0064059c36121fa053200cc04b036605b43318301039200ec16a82c10cda0afc0fe8691016a003403f86e3015e0fd41b083390166073400c814c816b0c0416a86df0cc6))) (q (ReplayFast.packedGroup 6 0x81421380971fda028c74344bd919227d2161c0ab054609a4144864512161bb486e4269950a296c5058a1b04561bb44164185860224740284059860219140c28059054609a49c788e509fe0df4161800d014e0c64455437d8546310c6288b2f18aa30e45d684f90dd60df2161c2c3150e359c58388bd0e82358a161c4bd0586503457e44ff854613fc6288a2d15823074375862b051a316a27fd38f05460f8c161c6eb038a1172134c0590546061432e83010c8a058c18c826907be12d416183df06320a8c8f6872903861f5476588a085872cbc62a8c39175a0b0c1be4269860201640c2865d02c60c643fe86451155058e6f685a50dba13fc29182f90e621a642e08f9d0cf6057c0da874f0c3501660c283010c8a1c5402c863f015a058c053864a82c7191438a863f0bb6014405680f30d061c4c43987cd0cba0aac0b1826925d255542b588188bb7554c97442698e2a1c4c43d87e110f21d1443987cd25d255542b588a90bb60a3c134903e815b191405692e880b31c541808051030a1974322867d123e01640e488e725d1016637486450e2621cc380884500b220c2380c71310f61f8443c87450c8a1e2438092e90e3e1c845504789917e42dc0e184af0f11247e07986830b4e37b405386dd21160be400681630e621a6433d815f036a191a33ec30100a2061432286cf1bda169437083650a46015c6ea867c8d9f1c543fe82638e264ba4439871f0d9e1c840ef8835179242cc5e141858602191448f81850a36098c3a8c75101f3353407c93b71ab11d460d4880305222324151921d0c8a242c376851d10da47b40ca875091932a645808aab120e2bd2401ca7914b6286c61d86ed2ac510865bb8af327e63512131c715243a098a0c2c3010556191449482a3271e108441d80ab0dfe2324004845f09660614376872908ba1f542f88427089d117e0fd81f505f6248c22f83a329c1117e273836f08bd00265428a8113ea286c61d800888bf0a44824442192520c042fe8681124a19d4210818503530a8c6218c2d18722eb462582c30dda06a20c2d38f0546191448586ed0a3a21b4440845d0a2606540c28803228e071422f899f199524a618080510e2a2494493ccb704c71914389887b0fc2098c97449258d0217f433a850f12461fa44d094992549248e30f94e0923f07ec0fa83010c8a370c48f805117ca20ec05586ff1192224425983df0dda21b4394884f0faa113c32d93dd11a7234c5fd491f860224766e189058d0217f4482867492330a34487c205012e3a0a485cd0116c2344c52d8bd1120f05c436349058f224a923f5cc2b0a9e30da338c15f21d2105a2f8c1c51aad128610385f0886b16f445184a106761a4c0bd84350fd61262250c4a10b7a19c44a98117067605ea250c59f0b7a0cec1b140f7882a106c25080f691df23bc57c48fd8d2a17e4100410d960a043467441098212345a47cca6f16f2351c5f48af51a9608141158fe691eb025c67346cd88e61b3403386f70df22dba094caf91a5a2fcc69f8d570252337a477ca791aaa2fcc474c28d001123961518d2d1a7e13e4472453ba6f614ec66b48e5970635545f98d530df20ad40cf45cb94f22e0c2e58d5491bf0ce493c48db83ea44dc95248d79a160e2c66f4377865230b2118cd6315fa128c6a98c5117ea2e2c0e2828f04610bc630182f125de0ddc28648d58fda2e5c69b8d691a32129c15a84f50df617dc77648d38d1e164c6a548cf8fda2f74555854d051e003446792208fef0ca41928bac8b63214c2d84235aa8622c411a87f6896b12d457e48cf89a6070c3c448cd8e0a10b432048cb8d361fca361cd131a2e17e46898d191a2e0ca434a86c29193351c5f48af51a960a3c00444b397a22d846168ae51a320e94259485f97fa2c1c6ac94831ad11f46628885f0fa2224a463c59117d122ee18c87ed007a2f445b08c2d074a20b2443c2a3063231445fa8d5d1a1e2e2c42f8d6126e21be415a921a8f270a8c375886d0e5220e43ea92b30cb5147628e83290f262eb228ec2a3007a1ca428e88869173350c698815d0b5e354a3c9c03d0f2522de5e88bf3115f155c5e048ab854621b439488390faa22ba412cd331a8e26ec6aa449f86321914436883911560c64322886d1072209439487d5093e22dc9138d66916f489c5808d55051e558224fcb8b093e21ba412cbf7244e2fd228ec8250faa225445b88bb0a3a22e245dc8b711720a640b88113170522e6692854b1a7d22de67b8d011376342a243c2a31ace34dc5fe8d191ac62e5c25384f5090d228632d83df0546003445080e707120f6e5e883db16c122be45388aba87a3142253cbfd172e129c6a6400f801a0f7c18c82a310da1ca441c87d5001e229e32d922711432fd45c585931a8522765688ae50a9a2baa44cc2830f0115569c08554870f44343a741a58dd60692142c38705091b4636786d0823f388c08f406780ce2fda44bcbf71a66351c5c88ce70d3a2c0244acbdd17e6152c5e848139a62343c2a58d5287f300341c383f88cb72fdc6a384a717210df615a837c8b630a8c5fa8b8b0b62350a1fcc65b1d4a3e3c0c38fc902b2204c1fc48939ac2358c6ae84a3277921be6288d6117ea2e2c4bf8afc8947128c6b0485f90be2e2a430cce31ac22fd45c58d4315fa1a7469840679a66351c67380671601217e6b08bf503ba) (q (ReplayFast.packedGroup 6 0x2fdc5e282a917591ab66a981c518a11aae1c58cc88bb7176c40b469d812e335234cc4730d5a2182325c205084e025c7434625908250222efc5910b3629422edd2271bb9172e54c8b0115f223f456a4201a6f611cc37f85c50bf21a541838a9915f2080456a45c588e6225a183c28d0d2a1aac42d885d1096210c1839409163115e63a282570d5608ac34a8bf684af1edc4278257277a23d202cc47300b1007e00f82d4810b01443f68085006515c618c80510bb5127e18c865d0ad218ec01e88ab1b5a127a2b4c65d1d724d042b4856b91a206b40204569996e1c546d68534815b1c542e280ac8ac32a645b08b510512179a274c4e917fa2e5c68c82b50dda217a274c4e9158231545d688e918b113a601e82ab052213666ca849a8773152c5c143979a66152c68941ad85560e5a070c2911b2d016607089f480130024543401f80b206b4187801e87632cbc62a8c39175a0ad437c85f526ae489a042c28907620714ab1874117ed00865428a7914fe165c4db401f804201640428301020632dc18c8217003e014408bc7ed117600cc18c805110de234408b83b197e6192c6ab4117838a152c3a08d3280671914560891b15f1007e1808059035a0084019867f0942486400f85750ae21cc489b8116842f1894020ca7914ca152c52d40338cfe3c3433a86db113100860d680590d0e454c02c8085035a158426c84e90d0e0c044688041011e4d0c0198031004219f4677404180b202140d6856109b213a43f6937b0d0e0c04322814d19de19549ec80452a7e09c4020821700f6496435c42178e9e05842578eff0b96161c0e285ad1b16177a020c15f035a260c0fd8059010a15ac2b084d906020d4c0aa81d50ad24a5410b816b1dae389c020873100621afc07d912507620fdc6568b410d8e2f0210bc27103f607d410b858709760cf433e9231036a0dfc2bc83b88cfb12ec3bf467b970635543638bf28ad70214180856b0a3609e4315c0510bca28b44fa803d04d115ae04283010c8a158453c8a2d14361c8448d86ed236e296a2b0c30100a213a62fe92a5135e110c93c80bd0f32529432a84e889b31a1c6d941ad80b202140d684b18962197418082ab0c8a158426c91b7007a15ac6288c2d165e315461c8bad09ea0ad437c8721033d15ae01e862b093d15861808561236e1c54389887310ea197403987cd0dd20aac322862b0f7e01b4304856b0e3518ae3908da5052217ae1448aa88ac346dc31244b186021914258937b236e0c6444a872110d612d441b8551a44e20fa26cca7914fe28b450d8c3b0ef112c632e87150e2621cc25886e906020aac32291b7196e1b2c1dd870b1b4a0a441468a9a89631c5438988730dd246dc65b83bb142e28442a58a12835b0c0402c80850c8a06b402887ed09b2146c259803d0961136618080510fda19149bd8103096612c617c86ed1062210424d8051165e315462d940918b1126e02887ed08ba1b5445e43ef94f229942a88a40835b01642fe868122ee016404283010c8a4d0408181ad07de0be2224cc2d15822eb460e8c5b0dda0a34390862a87df0aac39188d1072f22141488397038a218c1fa84b90797152c664439795f22e0c6aa890f19bd0be64018a2c835b016404283010e2a040c38988750dd232dc03986090e421ac2042c5610602174c2de859f236e02141cb805103ae134426c83ef24660be426f91c7075e0a1433090751dd6420c79f849b035a1e5a17cc59f1305075e2cf83ca810b46dc2cf85bd0602021417c81d708924774006444980a212cc322859b00a21f441c487ed03490d8e3e1952285f319748db837b0b3e16f44a9806505f21b740af8363265e53dc713878b083502160428dc301d3167c2de837b12a6019417c85e90dba0d8c2668449265d021634088a280b30c0402c808501d204c4344820300a212c405383190bb722e445d93710bb6310c5978c5518722eb462586f9061b17d418645db80a24e3c32285db27f21522258c0510c8a0034330953f088217ac5168b2f18aa12c461c45eb897a0f8c14485490bd6192cab181c50dd61f4a325cd5508a6354a2f5cbf716322f74258c3bf0d5d0f8e53c855114c9080e34480fd0cc2135435d94a1230e174413f8bda81fb07a435b80fd24b104c6322813100a22f94055938f07c612f4375812901c2061639487e10e3104c633f826d0db6499c3c8867481d301640f5830100b2021409880510c8a02ac25e80e101d2221c2a485f70512004c1018bc481d30c0402c80850262014405584bd0c8a038414481630cc203a40e1834d0fb620d43e688a681c329bc2c880e0826319fc09884d90bd61aec33084b11d9504c633f826d0db604c46ea9266810b01640c288db010a146c30dccef073b1a1c32a93d9073915262a48bfa8bb729bc53c8a650b5e0772042c18500b2236c04283b38b56260a042c30100a220ec03a808503ea0eca070ca6f150a29945058a1b0d3a2932042c051015612f41c0808501c201442ed40e197d22f145ee8bfb17e603845e045db8512152411590a117062d045a88b6f01c22de22a4c5db172906166e181848587176c5fd41dd94de296c50589491435061602c81850602241405594c1097a0f7c16140679d7212f4144890b0146186c15a85db03ba1524033461b968215345b745db9a96241c6b240a397ee2c645f48bc517f6) (ReplayFast.packedGroup 6 0x206c24383df051e233c0b88f8280cb007c00782bf0dc603cc1ea843d086e44dc759401f8012003c36f801f011e01449bd80650c6202743158319022d027616086e50b4210c40978f6880cb019400f80090261019600f808f00a24dec3f680090c8a08c403286eb034a22048dd844f0716040c28c408f803e1914004800f0dca0b04371828b013a036404780ad0ad20afc17340ad859e12c204ec01f001e0a2c0048645015a4dec27f88e4803f0024007838d003e014434c80ab00b212f4161828900260aa200fc00f071a191400486e505160aac32e801f013a0df425e82d11bda1d24243409d80ce0024007838d0efd019e00786e5025e37b200fc2cd001d002600782c1057e1b7c004801900020e540fd833d0676007c6e186a9041e02fc04e831a803f00240078001059a0cec160833d05a2006415f83950f0a1b94033813b030e277c17c8165003e01ec06041878276002438a804b196e0c8a09dc00901e3003c16682e905a22702033c00f059a0b4448492a4803f080402c4009801e007c16682d103f6370c033805101e2186c0044067aaa2082200fc00f003e0b3409d805100ce061c67791fb0f09061e34382c10dc61b7c6d9894710764cec19e83ad043a48c4398406780a2019c004c4e9001104ee00f8645001e0b04371828b2aa21a0433a833d088a04ec0c387508277003c08fc2d1059a047a042c3b308a5019e37280650b4252fc1d6919880cb014402c82010585007e00782c1071a0b4400f805110760cf4033805f8b4a52aa00fd341001e0b34160838d03020a2c34092250e5a162438d85890e2a007c02f854f0d7e27ba02fc6bf13d9007e38a82ab0c8a1c62007c01f001e021400c805300be01949c58e13061e162446f813b0632081c31e81fd0a1a079488a92670dde2f94156847310264c641b0cd35172a355c68b8d6517f6352c27a830c855b2f94156413b91b60e72032c05f010a007c0298001001e019465b813b1baa07f40f2926706c211cc3f683b0874b13d4664422995ca0e941148cc084f7128c6718d5d17162bf404b827a87630c6443688390aa2204a1b0ccb70e2a0c8e03692af0c1109e698f8d068277014c00c81250595017e00f808500a6003c032827902760c646ea81fd03ca0c8c239803d06c2017c3f682f911024fe4424889286c30c6415188e510d60e5c41b922710250c8e02981fd03ca19746ea871506c2017c31487bf00da1824a17872106460644974436183ca00641b087bd1d8a0dae23394f708c6105209dc27900ca007c0428001001e1aa446f92a506c2085c44282f9024a23bc3368397060e04ea1b0cbe5243a1c54156c06d05b2182213cc0650d5e021400c801f04f218f432e8055052a056403d82ad06c109e6032800f04f2236c10b888505f223bc1cb83070b950be669a8d570a96345a13cc065001e07be65b8715035b1ba4304836b0e25021603281ad003e003c0f782f904f20ec401e8319042e11fc042886e87630c646288bad185a1c841d8447f8cfe04ac250427980a209e465b86450c52182439086f285f306b40328645001e1abc24f41ad80ca07bc00786af003e0be40d6445380a2234217cc12b024a053467782cb83ea19f20d6c2cb035a0be431583b318aa2b0462d8435860e31621d9c03d09661bb424d42f98d1a17f48bb41ad85962344165804d007a0aac32282f9110a06b4148872309b10b2e02885fd0d0245dc38a8645196e01cc155821725d21c846cb80e10bd507be00781ef00ca0b2c2b88130859701940f7800f05960e1e46d861a858701445ca82c318b10b2e0078065076607be007801f023a01940f78319059618ec28e42cb8632487432286d1079214720f7c065001e007c08e812503de0e1c02882ca870f5544079833c83df0194007801f023a07bc165c51d03521bb448541ef80ca003c0c3c715124d0196097801e801f1b2c00780190002081c032859f03de10d2032c6cb0d5e003c31e82070002006400f806509be061c88781d10a5a0b1e39785ee830f52cc16585c1053e11fa032c00f00021abc0e887411311003e00f800f00ca1b4c4a9400f8d96007c095812f1d7218f46ea81fd03ca003c0f5926700a211344438059020a02ac25e82890146152422985c4801f007c09786cb0d5e197400781870b4e0e1a0c3c2c7009a1dfc1be8105030e12f2007c12f0c8a1de4007906500a10e1e76584d302b20e1c2f4477f8c8a1b3a3bcc2c70c8a01341d786cf07f11d2614790328d971abc00f86cb0002014c0fa8019024a07444c4867d0e83205419c833b2762569a365cdc3003e04bc36580670af34be40328e9d04e24cba033c051020a1fb432280ab00b212f448586ed0a9215e437f8687127a4cec0334579851215e443646cb8d02228c34085fd0cea1b2c3c892668d971a0400f86af0e5a1624163804d025e1b2c38dc2a30bce061c224c8c91581061e15185e7055611241448e931ef636540c3845c8bcf296c5268c3b0bce27d2365c01f0d5e1a0409282ab0e5a1624aa8812b025e1d2437786450d961c6638c871310e21f0c38d92e901c2211238dcaa915fe548c54b47198c8a4a9438988730f66089c9e581c925d11b2e365870193da153c4f746cb8d021cb435fd2a50e2621cc3d985890c8a089c3358857108a4ba2357c2d3003d15c6101857080672aac39080328553))))) (q (q (q (ReplayFast.packedGroup 6 0x4ea0c1c7f7040a17e482b88550d2a1f3c253416383ca2fda09bc051150a2a045058447143502b60258009015a38bc2d0868b244a060c0fc8137013b02745fa40ad801e060c0048163009602b2104cd611ac6354c6ae8b8b11fa338a056c1f9015a067c3fb87ed0402040c9c742018dd621ac41b832c83df1fb45fb8bfb122607965fe87352811067e0cf8bf4815b1fdc0fc8a79115a008450d8a7f015a0e042d0812f0a41058e025800903f2197400481f9025e058c06441df840a1b5462a419f9ac2358c6ae82db1715060e007810780960142078c5f7118a041a038c72101b20c6415a8071042e03c40b6838b107e4acc1b1883282db0f2c66f40f19a16246c616407194fe3574356818318a1007e00f8018801f002434280711146003c0fc831901e203640b68813033e07460d28b60833f1a14451821705da060615a8721007a067c1928180833f0ad4390803d1a2633dc2fa8205064a290c86a87c50a4e0b720c0c86d107220fc2fa819f21660e920b6c0090d0a01c4451800f112a03c6007800900e21a1445181f906321efc30492fb10e6201c1dd4071801e002403881f901e20c6415188951026085c0b681a5056a03649b7921d064a060442081a103a2067c1cb41d19aaa34b42fa8205118214a431741a587722dba0d0c19f1a8d060606c881f104a17d429b8b6f16f226ec5c1416d81b24dbc6898d0b16c233dc1868d0081e3003c038921d0e2a03c40b2c721048503c6038800f0c1101c6004807100ff063403c407180e2019c00486850e5a1624832800f01e201fc098809d0fee03649b782a30632121c0b28b91165e0c145a841658fee0a8c15a8139071646042fa813b877a196a09ccc1d0daa2932098c90b185903c603887f7001e0a8c033831900121a14396858920ca2fdc5fa8bd105262f12038c00900e203c203cc01903a20c044c4833906760a6c18185c10bdd01c60c6813100320e4403d807900e2123a098c0190d0a0e44180898900f20b5412e81250bb103c60339065001e04c203fc06700121a14832800f00fe003433083af08820da40f486b701e21302098c3c10d9d03c61528ec706f101fe34284df0d760a743c086db04ba499a033c1f90011003e0258067057e1d5c03382b3001207e43429225001e4e3c15180d90fee019403f809d0dd603045b78b79172213e44dd85f52279030606c938f02ca05c40608187187103060b884f90b5e24da056c0d914160604537409d9a8629fc6ae8b8b120e314203fc7f701b20a8c5fb8be917ba2fd427c819e80cb04ec5f9400f80ce1b940048685244a003c032807f013a02b4856855311c61d6ca7040ad80fe1c8438a86e90e26154c43988ed015a162c418409d81e202740b88553064a061c511409d8aa6297203fc75f0aa60272032c71500ca01fc0c480c080cb1c540328a0280cf00243428db3001207e4342922500ce04c402581378dd60a8c9c78137027605b45b78b79165e13e42d78171027105b606c87f7027605943758171030e31540b68c38830f07143e541818dd62a04532816d8bea08320b2c2b51a8e310c5378205038a0d5209dcc4b1a7e29e40b8867a826f1fdc5fb85f5069504c66a18a7f17ea35745c5817122aa1b1c62840678012003c02587150dd21a149128067031203042a9875f0e262d8c09b887281e3154c4ff40c196e21c7c98240678e2a019c03f855311da027439080ad0b164ba2056c07d1a3d0276476955517a62f6438f91c880ff1c54374807f0e420ad404e80ad188e30c42fa820509f21b6446087470a560b72056c3210e2621cc0b888f2813b01f469c407faaaa2f7c5d1871f0341019e0328553144623b42c640658dd2299c50b8a5f14e64d1438f84f90b09003e00481f90d0a4894007401f86720cec2679184801f003c032801f16f50196032855317ae01f469740659a9e01f45f5401f8aa62d9a007ca610aa629c2004c00f0dca0acc1608009003e006404e806500ce012c056831900fe22e406080d981b22dbc37b8b9081b31be437d8d3281834dbc5f283610bee215439e88211066489c4128bf6815b00642d1830f22a610c432e846929ee119420a407f8e2a003c00f809d00ca002400c806700960302033c6e305160f543de865d06d5019604e8009001e1b9436f94cf057e019403380d9049202b402083190fda4dec239934102da09ea033c09d00ca4dec0048473001e0acc15180670d321bac05685db106620f43dc883f045217d49b8873d0d9a0be2033c09d003e000400c8009001e0afc14591370cba01fc180806680cb027400f800f00ca03c40f741179ff6085a078c00100321d6c8cc40d9813a007c00080190012003c16082bf0dc61b7c372828b0c62036432e94f7088a00d418080790cce015c20c40dd8dbe1a7a060d21d0559019638a800900ca02b6025801e80cf199c1688066813b03c400f408f90ce1892033c2c10dbe1b9406e863d0f5e36da032c7fd00ca098c9a9877a80cb21640ef92e8803f002400786e5003e01940288067011e168c43e94bf0efa18ac18c803d022d023e0078009003e0194033808f271615c2047c0510dca155404785a310fa52fc3be83b30c55023e02882310dd619149c788aa80cf007c0f5800f05820e340c080650012014415f8249003e191437286df299e0aac32e87d106fa23e437584bd00ce) (ReplayFast.packedGroup 6 0x4f5a093c6eb0012000405590c9024e2dbc3478b790b6a2d42093c009000202ac3f686eb10d620dc44085a5056a049c00c835713c2269c37d870c824f0ad437587ed024e1bec53286d51871049e3f686eb0e521f54435883711021694093870d11a5049e3758c59188617dc86a84f918710256516859314dd00ce5fd88c727f100460008011006602541768cb70f7e1824083c6f502c902b63828685202a1d9439640958066004490e809517ca1efc30486f504850256019800100121c1430186850cee0a0418b864907ae1d72042c0ad0e464bd2019c001001200cc00c809525f21fd404240958002432400887fd001200040558be50066004403c83010d8202544e0832500f200a4016850d015643240fc86e90e0a21ac4408837228e22c42d682d10dce17cc309816f139a26b4423899a81bb1bd413140aba1921c143018685116240544518495066900ce11a8050802300040048107001f1c1430186850d66405433b823905021fcc18b864908060f4c8cc8127014e151a000c011001204a4055800f01ba00f401987ed08e600040aec81300be0be2077ca7914ca030453740018022002438280010032003c2fd864d01de1b9c40e910f06020b5206ec01100120374094c3010e0a0cec00c87310b9210ac03d81cd1c3503be0fd864d0f6103760558033001e48745f287bf00da182437a82d881570024008800105f9021647b81d3062900ce0088019001222c4019842b00320c0403d81cd102901c6952864d05024e82019c60301b9004600780090e0a00cc458889923f607042168f57093a0d2413f8011061633bc32893490bae190432193230dc2081c2184011916207041a4827f0e0a22647ab805123f612742d686450b7a05740ee8071002219449ac4011801a004444e828900262f742a68bd080e3158c3474033801e002403880ab0066021431540c18b5e1ce2019c071001e002405586450e0a180c34d88cb0c9202b432683d308060f5c18c80c10446085c0198bfd18b620146ac403386320aac019828d01de1c846cc8bd113222f12077c31900660a3401e864510da12d48f7883907ea18541c581388183180c3828eb3226e08f4a8a802f0a1902ae32280510c0602ac1118cb70c720f22056c0830cc902ae67a8217243a1ba4036860900e60a34a9c4071801e0024382895300e101fe02887ed13ea296c516859b04d101c6155807100a245ec0bf80b301120f7c3f684b30dda01fc36a8ac080ff1fb4146926d00fd02265838bfd1ad2316c6a6822b02e20a247b7407f975a316403f8c4280e31c14301869b119601c4324864d0105003e004800f116247ec0e0808900320ce432884cf0d7a0d6414f916707860f5c9774089801222c40e0834901a2022408185d08113002400788b103820d24068842d23f61c142d2812f0c0237b4320865101dd003e025800e80bf17dc1a5400f8206003a02cd1410bf60eb4271400f80be003c05687ed08e600249c7812f00b2030411886eb110246ec2538181001a029c09480ab089e0a4404441818fda11cc375886d0f4220e4019828d0c2a52148f740c180b204bc15587ed08e6146c05586ff05220304844872b085103069c7808f89ce0dbca334059825e016428d80a707c6003202fc0090b4a023c00487050b4a017c0978ded0a461cc437088cd085a1994201864880bf002438284830bf622c4466842d0c9a19241f0812f00bd02ce15589f5150a286c61d8a6f00ff08ac0b88f6e801f0024382807f001d02b60838009015a1c14007c603001e02cc00c8731067603042e880dd87ae12a431392ee8183037427140b380121c1405988991ead02ce00487050c061a6c32488cb001e19941e9840307ae466475981e1226d02b62d2807f00a2023e00c800106ad01fe38286031162170c007807f119a0d2403886510506181a03fd5670b4a120c197801880e322c42e1870512a6180c466869b06921994324828307a602ca007c681135e0b7c214911280130024038818d003e003a02eca4d14de29fc542805d14b5019e2fb85f914f5003e056818300fe074400480ad030601fc0338895001e06b418c80d90fda030415a81810d22454c9b78813110a17dc047883e83030c6406c8181041106b618c803d01b21fb468b8d6117f634d45ca8d650bea0c9427a87f881230e9c04894088213344c68c86950211060e056800900fe060c2c49101196d060e03f8715015a06b2074d2fb26aa5022060c0ad042e01fe004807f00e302b4007800900a203a40c181d10012003c05680e9030601443fb807105da04c403280c10a962f72038c0510fee07e403888948307014406c87ed219224d4098936f0dda04dc16181f9013a060c58c8b5116f205c49f09546830717dc37680d90fee058c0f282b5030621543e7865a83cb0e2c2fb8bf717ba2fa410292b323ce20cc2948d8283071bb42fc85370f8a548a0b1cbc519ce30744838cd4826f01443f68a851502282c50d8a2d14de17e415a81710db21f5408940e9801e01443fb80ad001203a401e813703f2067c028803d0fda1fdc100413b97a21bb40f7413781b21fb45428a811416286c5328a5b0bf20ad427a86ed21a903a6056800f001243240748051020a03643f687f702624dbc3768137058604ec2fc816316de2c645cb8b510b662de20b1c7f702c60ad40c1413b8fee)) (q (ReplayFast.packedGroup 6 0x403f81f90522023e155937b0fda1fdc447808e80ff1fdc00088eb020a07e43f690dd0dda12ca03ec05f006601f40fc812680fb000447581f900fd017e007803300021c1c8d5888f254a089c0fc81272a1a13ec9e192b5116e0a448504033801e000438380510c0646ac34d86492622056c95289af003e00cc02f81f92a1a13ec9e1405f80be02c495a405f85224bec43d87e1137d00ce028869b02b646ac0198a1d0aba2892019d1ab111e4a941138033140615744fc40338dea1c4c43987cd216a285c2ae8a0e803f0f74a6f400f8002003c3fb801f1ace2e5c5fe8a8718b6081437c82b5235622f41aa401f801e1fdc0198001003e46ac0fc809500be31445d68c55165e1bac39085f50df20ad486a82010986501c62184f71859017e000800f006646ac04a81f90fee01f43f6805f033e1bac98c8110812b00f42df938e80bf29e45428a7f0b2e017a03ec0010066007c8d5800f0fee130c0fc938f00ca0a8c04e86eb0e52021c3ea80790522558a00fc03303f2003c00f8c1d0b3a31545d687210fee000462881b90626039a00fc00f0066000400f81f905221fdc03e8b9116322d445c587210b3a1bac8f7829309722d844758b8280fb0a448d5954b26f61fdc03282a3013a058c25c8760803f003c0198001141629340fc859d14361c8454087f714fe1bac44082932376296c2df8094801f00cc00086e900a2003c00f807d2356130c0fc94070156314c5968bab189e310461586f1268a17d428040ab8ffe1bd4389887310e21f343e1855b2a461514089407d801e000485d91ab0e6e01f497580e5171d01f60e485bf0e15003e02880010012003c03e84c3108a554ca0389210dea4ba447885591bf901f60078009000201f407c80ab0e421dba055cc1701ba062405540f9982e16fc42280ab10a6062437a93530a8102ae374886b10ea4bec9a28b28801f007c004805100660004148800f098607e432e9407243a02ac194811e81571c7c3908da516223bf4055400f801200040078cb70652047caa585cc80fb07e4019400f803e0a4400486e90066000438384fb0b7e533c0fc807d0cba03e40c49539001e2c4207cc6e925f621d435880ab8e3e1c846c8820517c5007e004801f13ee28945068597020d007e004805100020ca405584c3280e487400f8721015902ae00080f92a9600243a1803303f202aa07cc0090e860ca437480010b7e007c39092eb10d64e2450340dd8dea4ba42a088e110a64ca46fe40ab8dd202ac5108a29141a287c4228a27064a0a4a055c6e90652037450389fd140228144fd871f052500ce0008033235601440558b07172e2ff45438c5b117a35a414487948157000401991ab00a2049c0558c55086a2b02055c001006646ac02881270766501c0198051000246ac09382ab076616fc032883b08be13fa019c645001203e40198d67172e2ff45438c5b117a2792019c0f90012191400081270066130c9c78065054611241468129175a310c0b880ab185a1bb400a85d523dd04a600480f9000200cc261938f02520004a03803381f2002409382ab0c8a4dec0198bad18aa312c5608b2f183a1c84102828d097247bc3758d8d0e463142019c00901f200049bd80332a9604a6032813105460714376845c8067002407c80010b7e00cc27f8064824f0aac53c8a1b187628b42cb81c50eee0d6c6c240f98002552c0048645000218fc07c85890ee2487207cc0f90066047e374886b10ea17b4389407d83e605dc03e955481f34ba4364834b0f8d02b697584848157501c000403389f617f408f9314803f555450a800f8e3e1662004d1ab00030024000800f116238bc0e0801106924bfc00f40118d1602f414e82830ca609ac23b86ba801f004401980ab001e0c9444a400f802200cc055800f000200240fc80ad0fda00f40ae40c18d5633da055c103001d021e50d8bf312262ff45fa8bad038a1d4a007c0330022003c44a8325001200040088033001e225404381f90632204c9b780ab018217dc151938f0e0a03e439885ad0e7103e66928b79056a5002060cd351a9603046ab40ef9a4a34fc2a58d0081571a1480a88b109520cec2e8408780020044019800f112a4dbc151938f01f207e418c81a90daa03ba007c011024e003a03cc0951415003e00880090002003c0198079009607e405586eb05464e3c39488810faa451c25387630dd64e3c0948139271e04440b78171218a044c043416f8daa29ba088c6d5150902ae6a98b8b1a86012c0b8818718a101e600880090002003c0fc8033271e05d2019c00910120004008803302221fdc03c8009015607fc0fc8705064a2f445f481ed17e9044601980110012000486480ab03f20c640c0816f030607fc0888079a19225cc03c4111a1924dbc0fc8319020a26dc1c581111a01060e08287ed11aa04a44358729106e1f541ed88d32a8e04e20c0c10502eb2fec9fc8bf482df0004864803303f20c6400881050b62274403c4033802200cc093c04b0fed00ce00480010022432405581f90b4a05bc0c081650e0a00cc0938d4d172e34dc398817109f205d2093c001219200240b78165024d04a60b28129165d06060b2817f0906112c6b08bf51a86338c4e88171084e36047cf85b106ae19920b7c4fd04de250a0b2c59d0b223352094c2b50dd604e461c8c5918861bec2fb817109f2) (q (ReplayFast.packedGroup 6 0x44c402892b90fce0cac9b7802500621134032816100d6104c2f785ad001601f45838d6918b633ac6a68289133101f60288025275e01f414882ff04ed0196226805103860c740328b071ad2316c5cb8d6705120814049406580a24ebc032807d98aa01e662c8b2f00be0242032c29123da218c3768d9d1ae21154660405f983a31642138c42808b00ac019816124660c7c11f83430e5e0c0c2f7403380f6104c0e585ef0b824a9411f80d2805719c42a389ae804b29bc38f85e6803f44546e4401996a208146734011863252a48f688d0801f2d8468c8d130066345a005cd011a32344c6608aed1a2d00265438a4d14f229bc5328883150900060008009001e552c005400f8f824bfc0128301017611d2005c009000246ac00580510fee003c45884010b5a173c1a480c3017a09fc01580192692003400f80110aae22ea008c0112201007e0228d0a8033002400784010016014445885ad000246ac2e78349018602f413f802b0fee077418c8be50b5638bc45d8045003e00642b08b2e8033252400c404597060ae45f9402b8f82501c3b8872b0f4a5272007c009000246ac005805117ca0194007940702620114161802b073a0274376938f0fee017c03c8b790532144c4db4079856a1bb41dd88810f8a46ec03c84f702e210940898c5480f3548c6a3405f8dda007a015c00b00a200040079407026246ac032802b03f2155c00640458dda01445408a0b14de1be427b8136805701440988065271e1fdc5f2862b0586112401593c90dda4e3c958402b8dda06145d6400f801200048d5800b00a201949c787f717ca1c1c0bf87c1089600ac09885ab0dda38bc44c862b0586017c007809d222e176a007c05108920b0c3fb86870caa54fc022800f045601e45c88b51250a2de203cc163012e3984740817100f9017e22486ed271e22bc95893c680574b3c000812f21320e048d5800b00a200ac04e8051271e1fdc3c9402b8c321da2005c00900021c1c3c0800b05063d5a005c00900021c1c33f8781001609fc14192a503d21aec26a8660803f1fdc5d6891b17e5006648d8c42801f01445d68aab14360a24051400b8e0e09b43c080111c5d002600080090032002c00783d925760ce400f802b0d82085495e9310803f00040048019001e0f6400583010f82126426b807b039a45d420b87e507420a9a007c00100120064005878d031a46acaa583011d720cec19c847d001e197418c921d02fe017c3908079003e021c5c88b8b17062de419282990a264a22043c65d064a021c6aa8d4702e225242ea8fa4810f0c9415a87210cba1be404382051ed605c46a181a10a224a22043ca7f0cb229ba03ec2051a8d007e00f8d1280f348743908325023d017e02f818d17ee286c58c8bf3040a40342ea85dd201e3eac0e6856680bf017c117855917d9017e5088bcd04a62c32007c00b001200040c683010672006419d847d2a960e7c0fa800f03f6124c2ff93e906ea10cc381805580f6105a00fcb6114b64b54680400f8012002c000818d0bfa07e407981fb091e1a9a005c0090002002c007801f00320f648d587c10602199c70285ab0e5a015400d802d0d821c441db920b082e1b9416a826502b2546a02ac01907b21f041808667093201ec0e69175082e1f9402b82a6809729fc52683a91111007e0258008801f0004004818d0016197402591ab00321c1c180915b0cce126403d81cd083e0f4402a81688017002400c8001235607d444782190096002caa594950b5605fc7f9800f003e017c6b38d691a9a2c1c5cb8bfd040a05c47b2405f803e017c5c88b95060e2a6202fc01f08e604ec02f84730fda4dec03c85cb060e0a341158d1304ae1bb443640799a2e33a458286ed09724f3202fcd571aaa337c69f8033884e024200fc7ed1502282c50d8a8514b629bc1d489f50df217e437684f70259003e00480010032223c02591ab0016552c2d58ff3001e1cdc41787ff0d464baa007c001001246ac025800b2a9616ac0078ff3003e1dec48180e9064a022a00fcbe5196e047a007c001001246ac025800b0bca32dc2d58ff310ca02b2005c681027e1cb2004c001001e00cc85d800900fa01443f6805f18b500260048033217600040058b9717fa316c8d58d59030e05ac0b8827d1a99002e000800f0012025495d80332356002a004c033001e00040048c5b00a2007c03e4009806642ec0078001001201f402887ed00bf358c375891b23563562004c0332176003c000801f00a21fb45cb8bfd0012356448d81870dda05ac0b88d1929da353200fc5fb0e0e1a6c4d7801f0c9100ce007800100661fdc02f807d0fda01e462c8c510dd646ac9c0931880f3023c019805f0002003c03e87ed0fee00240439407063200f439487d50daa282c03c838f0225023e000800f00be01f401987f7011e31646288c1d0b3a26dc1c0838b2ad630b2047c05f00660004007807d0fda1fdc8d5937b010e023c18c86d526f61fdc39487d52a9601e2047c001001e00cc02f91ab00fa552c3fb808f0dd61ab43e9408f8fee1fb427d937b10d604442d88837035649ca03ec6030d364c4202fc00f000201f402f92bb012a0b5a02fc009006601f402f800f000207e4516808f00ff0a34560407d8066017c007800100fa01fc004809503f20eca04ac5fb23120b44960407f80fa0a44019805f001e) (ReplayFast.packedGroup 6 0x25404b809d079e027c03d8404813f107c2708404813b0a547ce815f081217ba04bc2bd0836105403d84cd0809025604a83e707ca02fc0678031013e05f442640958ffa003414293af063241d436a892a80bb2a1402e8a870d2a2a02041c2bd03f21e2c9cb9577075e0db4041931d293e064c119826104ba097c04a840f02be01ec0e586970bdd025620e90e90141020e1d48f59150101be15e81f9047626f4342956f02fa0d04018878b00de00341f280750f36378494180ae80eb376c37e80ae80df02d433c40258002002c0fc81f103ee064c44882fb004a06ac004c05102ca4ebc004807903460822012c19303e207dc44882bd047626f434292b906820094022c88d1bc20582012c26b0033376c2bd8160801700040058019025e00942d5806e804b006400082bd127600940f08296804f137c57385ee804b000415e8019127604ac092800b032619fc120823f049e020c01a8675230e528422c9143121a139416340198016000475c9341008a009c037872b00ea4cec00c85ab004a307462a8b2f1582017c04b82051d0d00660058001032606ec00c40758002002c0378027008a4d0475c8095013a16ac012831d183a31545978ac11872310c6258097040a16bc3c78e8903aa4422037c2bd13064864047913103c2018e066806e8033009c022800126823ae400582bd00ea461ca5080952262112c037817d127a44cc1f390f50682122400c8c6d16822b446568c950c9632c200cc063015a02ac00c40ad9602081454c40ab8fe20814689854d1a650256000807529423ae433f809d1d0a03d427281cf0d6e36d418e8095127a26bc88983f10f1e2d041028cac80eb0af4041912f2ade023c1a0848901450096013832b008a000400582bd032606ec012828701560c7c047816b254a4ebc0b2806521ba1f6c36287b3103e01d412d80970d3a33248eb8cde815700040c9800b037600948c394a10ba207849d4867f01fa20a46da83650a3d00960008193001606ec013832b008a0af4012831f2ade023c0b5817d014600c49528379275e059403287db0f66207c41886c500ea0a246d38d9d04aa19a40864075960a2bd48628ad480cb523c1a881c515f100960008193001606ec15e81e1004a44c412280cd00de02f4068868700ea5272012c001032619fc0f4823f0d760d0c0124027808a000400580510e2a486433f809d004e16ac041828729423a1407a84e50d6e36d4032893f012b18f4171866080cb1c4c43c887b0f421f84032402780020144005809d047e19fc0c981bb01fa0d0c01380950d7652846da85d10e621b74a704095899e42ba013c00b00a219fc0008715008a1c4c43c887b0f421f8401386bb050e01961a7822105d608143b540278cfe03f404e8343047e009a022c0012682002c15e8193008a0cac4fa8a6f149a28b45328a81012e019453c81bb14b6025418f956f011e05f449e803122660f945208385077e3a8a051c6870d75025652d89f51502299411382590f6a20dc2a68a41127a489c53f406589f207142d788b302d60c7c113825928460d42022c0010016014438a921900ca16ac041809500890276952808e812b0a1c389887b0fc21a841a74093a5720582041c67f03d21aec4bd84d109be115c30340658cfe064c0dd80fd06860d0401386bb2942174439888290dba268428f40278326009626786610a1e187c28f400b80020af4155800b127604bc026822705020094013807d05a6019203ecc1d18aa316c59789191581019619581651a7a36546cb8729219a1e8c58090a71531003e680800f1981009e195816513ea296c5378a4d18761bb438f84ee804b0af449d8227025e009416987fd0e2a0aac01387150dd21c4c439887910ea1e840328abf08421c7c41840658dd2038435840258e2a089c012400b8556000415e9341001601f40fa8065019a44c4028817d02ca4ebc018844d010601e4048cd3d0656021e6d190dc80f3014462a807918b5020e15583a913ea293461d890080fb002c00093411d720aac0c9808302ca021c047822700f9023e15e831f2ade01ba043c2ab13ea293461d80971d31020e15587150106021c29d85350e3e36940d88aef14d230f2041c2ab0ffa020c29a871f1b4a06c457782891879022e6c88da5043e35aa043c5a51bda1b742918341043650aa041c2ab0ffa011433585350e020a3c6d240658106019434080da8107019400586810bfa188c000949f057a064c28782f507461b9c04184e7254a1bbc113831d0e5a52f42c481570c8e0b8406a888b25d20fbc0158cb280cb1a042fe806506ca19d2032c001293e002c2fe81f5057a0194373407d80fa307462a8b2f1582025c279407d80fa2c1c5cb8d67051208147f7407d86560a446d28fef1b4643340ef8a9880cb1a042fe86230e5e4a944d7831d097e438c08d81550bdd009e3f586e90e2621cc43a87b306ba4f2c55a8027155d009601280459446153c51040258e2619ac43987b310ae1c02005c001057a197430b81f500161b9c0128033819a42f489840258002064c15e865d03f607d430b800b0dce51eca4f82fb0c3e1874331802501b500ae148834f0fb61f7c3d9874510ae157a00ac5af00290096015803302c1002e32e861d0dba248c06d8001293e197436e89230ffa07d430f861d0cc64d0475c82ab057a064c3968045019a)))) (q (q (ReplayFast.packedGroup 6 0x12407e823f0686198426587fb090100560008009001e07ac15e819303f207d400a938d019a0e7495c83410996028c8a190f502c100569c5868901fa1954677400f8002002415e8193001e07e4348865d218e005402893af271e012c010831f2ade4ae41a08217220200fc677805f239e11b402a8071010e405c82690450cd211c201fc69108f601141354021863201449c7865d044e09740378021042e00fc02acc5518b6015462c403fa71e00fc03885131dbd01c614883290365017e23e8005082900fe81c829111090086028938f275e0e0401f805f00410156597805518a101be3618c2c80bf20fc4428813034a015634a80f080970024007800103ee07c40c980338b521f8a00ac0010012003c34890c703f2197415e8193047626f4ab7925102d60d0485e85f30066005402f821700961a441c080550f3a1f6c038826b00de0a1c62a90a7165d01c6348846b0cf101be4e1826a80bf0004004800f04760af4ab789bd217a3c7a02ac835103e18446a98d3123ae350a00ac6910066197478f80150702012e677847d082900cea7b8678802b1c543898873106a1844314400f800200240078015011e197431e81e11baa009402b804920ca0a546774015801e0aac0008009057a370c0fa921d009601449c693af065605ac00a8033042e34f404340339b860cac0fa82bd271a05ac00a93af00664874155861700aa1b9c3978d3d21ba1bb46d08d0119ee16bc6854055950a2a1c540869500a9005661c8c43185a0054625405580be27d2025c0090bfa012caad866300aa000202fca87145a04d453c40558bfa0af402f86e700aa0d0c85e405583260af418f823f068611f44d7843729ee0154202405f8bfa064c36e9251047e017c037814108fa26bc21b94f700aa034a037d2b90bfa556c19e817d087606bc1fd840b02c1017e2fe9251047e527c0c9805f0686055c23e87fb135d017e36e82bd0326046c4be833c809700246e1800f073e33ba007c0010012064c28d808f03c237541d581c680130004004800f057a1c1402582c91276016e1408193024a04ac01a84db0071012e0008009001e1c1415e819303f207c40fb804b1c5e22c41a081190686009c2d582fb11b2147a025c0010012003c74d805103f207dc0f891750e0a064c025805f00ba01bc67782f91026190c89583d307ae00d432086e1028217440b280ef27f2016c83d909f11ae16bc060406f8e0a017415e819309060d0c1a080d3039e01bc181807b0f5901be0068285085e3f247758075032a3a9202fc1f703e2064c17d851f03e207dc0c982fb057a18dc0a0889103f21c1446c86430e7622c2025c0010012003c74d8051057a07e40fb81650e0a064c332804b26de017402f82f9102603bc9fc92c90bee20cc8a3884900b61c5c337406382924b2202fc48306860d040698303039e01ec0b084172a0a447202ec2bd03261e2cabb837108c1012e15e81f90cca3a6c0fb81f102ca4ebc38281930c6e224417d873f02821b9ca70872b0be60e041a088b10b5a174405f82af0ca6089c01f804b0c220d2c41988490cde016e194805e8097338c6988d631a8621fc6a9403f88e244646b0403981521922007c0090e0a0004007840111620d0404781b7225d003e0009175057a002c103863d011e07846ea80250fe6003c3324025857a018c9c6400f8e0a180c37381a70a1a151c3eb872b2029002e00091750e0a0af42fd81f50dce00cc3f980710109002600082bd0326002c0fb8009127604bc09282c9047600d4028800f1c5e1a2c2d581f9004a00e4330803f001900e649d823309be072c013880f0bde034c0ac83cf082d009e345872f079900969cb83af11ba0db426f872f0d7617bc25683f2801f0024097800b00020af449d823b00a24dbc0b282c903ee064c0928035046604740fc805d001e202c012820905f20b940b640258cba04bc15e893b03260d0c18e802507f20c0c20a841f079e01ec0694025868604bc15e8193075e23741b683030e5e10740ac85ee8013000400581f7032607c40048e2f004e16ac17d80390a3e064c34581f9004a4f643d586b8804b009415e819329f6031c3d5938710d100e600081f103ee064c71785ab05f6009415e81f9293e1984a7083930822103401a814100720d7c049886880731a2c35d4021945a0ca401040278002002c004802500a21a2c0fc81930376009c01c800d075e00fe220828520ea00fc83d947d21ea1c9a01fd451077e351c9ce8d6480731a2c0c98c3f27b21eaa013c001032600240dd800b004a01449b780d91c5e162434581f1057a07e4a4f81f70cc2137c0e5806f009602542058027079e020a013c0252256137c1f5936f0632174c34586a5049a00d47ce83e9004e040435d848b03860554143954f04ba21a466e816b0072307462c8c43185a20346284039a75e0ca41a687db0fba1f643c1879f033a066c1128221007e016c06b88770072076c090874b0e9a1d54399876d1022048c262838320f241f42959450812b137c34581930ce217bc2e080838f561aea025ca8500ce296c5378a4d14fe14f41c5804b03164d8a037c78b02fa21a435d4025847620041774009801607e401287fd00de16ac96f8051275e002446880411bba08242fa807986520d2a037c02500020af400581f90cba3ae4a4f81f700de0144041805d00f2) (q (ReplayFast.packedGroup 6 0x16542fe810a801f42f495c8542800b46ac001c0010662001400b82ed00050026542871d007d000e00b80091c5e000c010800f000200141a182bd03261e9c008829d054a21a43d585730aea010487a81328023005c00080090d160084022801119dd00260008003293e00240078021008a064c00b81f7000a07c428482bd006604942c1403380a2085c01e88d1041235f417c4003804201140008193002e000c019811919dd00ce0008341002e000c3458e2f05a600840fb81f1000a0d0c15e819300660c7c0bc92330ae615d401a801904d60d7c3d5816121ea010626787868067002400b80030d1638bc000825d002219842eb40258d5a31446b083290095000e1698009001e008402280010326005c0fb800503e2142415e80250e0a160c02e81790236055402882d3057a0c7c12f800310d200ca001cc1d185a31441c580028067014410b803d00e200cc38e832900a900ce2f88ec8804b00841698009001e01440228217007a000415e865d11a201c41a08025111a3784a2b8868804b0144468803d0632369436a8884804300040c9801703ee00140f88509057a16f42cf839b0afe00cc01a4017801e014400480050002008400b8057004700f418c832b0082008c01240578b460d0c0c985bd068212342f4404b8e3a47b200bc02100120004002834326ee13f434f82071baa1c140a5872f1b664e2c2b794d30cba1194234846f29ee371c16982b7002d0086004800f00a2011400080050042012c10b405586324374468404b863201040828022808301046a94047a7f20be2020c32b18a216046b0402386564fe41508c590fb60192010c343057a228c34983410912075a008c34303261aec1a084ce801f00240028001057a003c4de868502f207dc011400f800a079c0048001000a0af48ba863d2682004433f82ab008a55dc0238055065633bc02087050c061fcc97780210f760f5c20582271baa101407f80530386003c10b4041996e0aac32e88d10096010202ac0110cfe011c02282ab268200048ba8009057a015438286030fe64bbc3dd866507ae102c20280ff03860d743df891500e501560048047008a1c5465b84790a69012e69e8da50121011e00080110cfe0d0400080050686064c0eb830306f501160818004802300041a18009040e052c8ba81930046014c024801106820114015914302c1011638287a508a100ae0f486bb099e1982008c001000a002410380230092228c6d98cb722ea0af4022832b042e0044113802b0c060082015c2ab06321974468808b1a7a4372008c0050002228c0048db3040e008c0298045042e0cac15580490c7a55dc1a1814b02c2070c007c011110a003c0158d771b32144c6164045801200144518db3196e0d7431481b10791008e00095410bb10086382857d118500260028001057a064c0fc81fb004244c40bc833d0012168c34684390732008a004c001057a064c002827103f607e4010913102f212ec373833d008a0024395861d0d0e1884025872f0afe4c8c07b8cee8013011400082bd032600140fd81f9004244c40bc923306860024165834100aa011c45a86ba808f195c023405580020d044c181f903260b4c02a94a12286569c0b040558146175c32b8992804b2a1452d8a2d14f21c74413400983f20084028800500020af4898819302f20cf4022804b004a0aac0fd81f5104602948ba807d1a7a4dec13884bb065633bc1ca862300ca1cb43ed85750f660dfc08684070e3a0024418404b8b4204bca554045804207e40008193000a0af48988179067a09c42de859f0afe00ce21f88fb08090096542871d0bcd008600281e700020af40c9800504e217f437392a5047e07ec0fa86811b6609cc4118343004202344d7831d088604940c9949f297a055c6778655099e1d3a010c00103f607d4002819304e61a0415e8db3104600848ba81f903f60294195856a804307ec0fa80050d020084092808c80430004002949f03f20aac1a081fb014a064c0fa8681057a09c42fe86e71b6609cc1a1802102f252f40aa8157135e110c06980ff095e01b4039940d19e900860fd81f50d020232007cd3d00fd002e30187f3223a4bba004c6ed07ea367a002c0050002002400582bd1276003c12e81eb27161a2467784d50d750056092812b0069002e000800b001e001416482bd12761c1402d400b8016000415e80051276089c0048193001e1a44164823b218e0144065883f110a0be434a8044801f002c00082bd000a24ec00781e10049003eaa4800080170004002800903f20af449d81e1052e0b4c029819312fa124a002c0090002064c8ba80050e0a002c0f5840111624e2c1a083430ba212ac9a484cb017e192400692090c0a4d941fb400b800a0004004800b1d36014434890c703ee07c40fc81930066234474d938f042e01c418c938f275e1322005c705000245d415e800b011e081c31e81e1004a1a0c30186e7062e029c28640058002002415e8193001e07ac344938b0e5a005401081f701d60144025831f2ade0d040be90bd0996085c018801f0e5e1adc35d8661050e47343e48055000a0be44098417259201ac7794055a47a119c256404b8002008412e82330012003c34481930686116a022c2f900c6204a01fca8500ce28b403c8a7e80430024000800f002a1a240c9808f03c2202c6ea802500ae) (ReplayFast.packedGroup 6 0xd60a682b08067006c275400b80021c240108011002a0cdc18882bb006600c4095920d1baa002c01a803d0fde0644a7f88ff0e4a505403640358c8a00d401bc047102500d618c888500da01cc31c926c8017180c928800a8067000438480210022005418882bb246e05341384015825e1a7c02c80b88023008400083370e120aec01a88a503e207e40fb812f024a14cc00880150426001c313824b0066108c0fc83732aee00dc34892c2806718b427840158002229409281f703e20bdc19b870905764d443f98345292a053c01986912586136c2db80148067000438482bb05ee0d144528125025e07dc0fc81f1066e237421180a909e20d9c20f803b25063fea008c001006a229409781f9004207c4299812505760cdc38486650072084c003862713aa18cc3ac8033243a2f9418c8217110a004420b84af23de0a4403988d08067000417b8337006622c42f181bd02cd00e60008035114a04bc0fb81f100421c2415d803f029a00e201fc03503e2000438482bb05ee2294097812500424d44178949517ca053c1a281f90a6607dc19b90c9007202dc0128961055e1b9c2f9803f007700ec456403f808600441a589cc8077227c2a7889a8073049426d8039002900d600082bb00421c2401a8211007e00c409781250256483401d85330052443c05483fc807f00d400380010042084c19b82ab05760d1c38486330dce082c01288a502564834326861d19de120c863872d1162034c02685e30bc203fa01ac02100021c24018812f025600ec01a910e80770aec91b924e806b008400082bb0e1202a497a863c8067000438482bb0c66199437380250b750086000948d22e2000417b83370e120aec0a182f3068a00c4097812b029e008432e803303e2125c21183732aee131c34892d08067000438482bb05ee0bcc0a7812b025e0cdc155863d249e3fec8878311042d0086000870905760bdc1798031029e04ac0978143066e07e415580210af207d424b8033022d0076340801c806707d400087090576185c331861f0a16105c05b80c509da168caaf402180020cdc17b81f905561c2415d82f30062053c095812f068e050c0bd834503ea49e4014849700423fec3f4841b0982177c05985e5143a27ac51f8a3b0dd20c9a010c0310256000417b870902860aec0fa8497025e00a40fc834524f20bcc0a7834702f60cdc30b86630c3a1b9c20b801d004a0c0c23e802080632294000402f8976142a010d21d17ca0aac322802f042e008417c81a901120a4437688ef022a1a548f784b919cd00be90e8be50c8a1ba4394821700da038c03940298c321d6200ed5510e1d002613680092431002e00e800a804b00a4016850c8047137c20b40218212345a00ec8b1092a230a00cc4d5082d005e04c820280230f043fb400f8a2a0032004c7651e19001631e81fd2aee183402483330cba0a5400b400381764ee2000c0030e0e000415e81930022001428185c7001204f429f80a90f4d00260fb81f10e0e0af40c9825100c200d2002c0110006000415e819300120c7cab7893b25720d040be801d000a1f0434583c701a609ac04d8018800b000415e80030e0e0044004956f063e42f437385f312760cc4a4f817d006200740178341122e07e495c824d000a14940c98309001e0144415938f275e14bc332800d00460ed418c802506960ddc1c4900520423cfc77581d904ea08b43d4877517263f240af81d50065003e000800906620af449d831f002255bc0018707217a1b9c1a092b9000a064c74d800f0a8605842b3888d01da1e6a004c011000a000c3838001057a064c140823b046e08cc010833103ee04bc092801500a2043c90e858327d6244405483730bfe14fc2b3803b04be0974130872d0b56120426e92010cba3fec004403b82a2013a010c001002208cc11b823b000a000c38382bd032607e40fb825f066201449c793af00420d0c3e08e2f251600ec1b984c70a0e0514415920b00460ed201dd0990b56132c2404021802200040fb82bd046e000c0c98021284215b401a86e1028a0c7408d4033a52200ea011c1f9280e0ffa010c001057a00440fc823b0662014412e825f03ee527c11b8281000a000c3838193105600d4004850527d617cc0108157009d0086282865d1b9e36ec01086ad13960554027402183320d2a008c0030e0e000415e819300220c7c019850302f2165400082bd00061c1c01985030dce004418f8179066200840288005236e008c0c981fb097500ce0008331057a00441a0956f063e000c38381931276023c95c90bd03f61a9c25b86170c3200cc007c17d00624ae4383800f03c601ec2b340338c9e197c2a1402180020044001954b057a064c019808e802300041a088510002000c010834303261c1c1a087c101a600441408005057a09040a9867f01021cc400a8033040e07f42638077007e180c005853125dd00fe38387310cfe00ac330835f078a058429c84168043000c3838001057a0c7401085030b8e161c37386732539008689782810006000415e81930482054c00a80330042180c988402180020af400181530482064c1a080210ace0cc400287070066081c0fe84c700ee005c32e841f083606d40df8160802f198c00b40338bfa1a9a00bc00d002e1302010c18f0005005e133877280230af40c9949f00a607840878dd50dce))) (q (ReplayFast.packedGroup 4 0x105c31a86b525b9004e000870905760bdc1a2929905e6053c09785ab0026108c00c86608027145c1b9801e8023000438482bb2192237421180230cc100262b2802b24f61762002c0010e1200440048337000a0c4434f83190c8a085c009803d006d00260008337001600140088709068a0c4493c80170011004e039806d0c5218241449563002609e2002c0110016000419b87090576081c31e801d004214343739115003e080c00240218416000200ec63d040e000415d82f70e12037c136801f01921432008c001068a0bdc38482bb03f64a640fa814300220074105814d005d0076008800100161a1c105872d070e16aa008c0010e120aec17b800b068a4a6417981430d0e00c4097814f114600a4008865529c50046005868700621cb42c488a300020cdc15d870903f60bdc1a29299028607d400e90c7267601345f2812f00520bcc0a7849724f219141a383ed00420044143933d07ee00945688c6d17821b5c64a40259d2e517a010c617097613042c74011aaf21a1c373802512f6034a005c00105ee0cdc15d8021001605cca1091ab002215dc1a9800729d10046010800b000205cc0a3821105ee00440cb81fc8023000415d8021001605cc19b91ab05ee48dc003849106a653a2005c02100020044188800b114a07c40fb812f024a) (q (ReplayFast.packedGroup 3 0xd1c0058345000a100400488a5025e04ac0068e2f116216ac00185d12692091c90484a50b7100363458e2f1162120c864802721ce183c46e802d016e19443b3800e8013002c002840100020d1417b83470e1218f40048631002a0044328800d26ca0f8416281fd003604ac02480d302d203ec1fb401188020bdc15d80690c160b52004c00b000a100431e88b100020d1c00485d1018a12ac16284ea8013002c00284010c7a000415d82070e12002428693910066493a004c2f701910016000800b068a0aec17b83470e1200144528e2f0d1604bc092812b03f24a640f882f3092e053c004801100260bb446e84230cc2) (ReplayFast.packedGroup 2 0x1fc2000419f800105ee0cdc15d800b000605cc0a38005288e5084004857706a6001c0b3400982e610040a382f7032e4832002c001291a000e000800b068a0aec1a38709000a100400488a5025e049409581f1001a00d400082bb0e12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37575 : (runProg 6 (evenMask 217) (s37575,get4 s37575 0) p37575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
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
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h14 h28 h44 h52 h54 h64 h76 h82 h84 h90 h94 h95 h108 h119 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u78 := (R u14 Z652 14)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37575 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,Z7606,(R u1 Z3 1)⟩,⟨Z922,(R Z5094 u84 84),Z922,Z922⟩,⟨Z1845,Z5588,Z1845,Z1845⟩,⟨(R u121 Z2542 121),Z6834,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3873,(R Z7811 u119 119),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5185 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1972,Z5673,Z1972,Z1972⟩,⟨(R u126 Z2803 126),Z6959,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z387,Z4372,Z387,Z387⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5305,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u121 Z2119 121),Z5766,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3047 121),Z7183,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4566,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1712,Z5491,Z1712,Z1712⟩,⟨(R Z2344 u125 125),Z6269,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3451,Z7348,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3737,(R Z7665 u52 52),(R u65 Z23 65)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z5117 u84 84),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z1871,Z5609,Z1871,Z1871⟩,⟨(R u82 Z2605 82),(R Z6867 u52 52),(R u82 Z2605 82),(R u82 Z2605 82)⟩⟩,⟨⟨Z296,(R Z4162 u84 84),(R (R Z7842 u52 52) u119 119),Z296⟩,⟨Z1222,Z5227,Z1222,Z1222⟩,⟨(R u71 Z2007 71),Z5693,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2850 u63 63),(R (R Z6999 u28 28) u52 52),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u14 Z458 14),Z4422,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R u62 Z1504 62),Z5434,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2187 u122 122),Z5792,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7237 u119 119),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z705,Z4608,Z705,Z705⟩,⟨Z1751,Z5513,Z1751,Z1751⟩,⟨(R u126 Z2380 126),Z6521,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3512,(R Z7387 u119 119),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3786,(R Z7717 u119 119),(R u1 Z42 1)⟩,⟨Z1067,(R Z5136 u84 84),Z1067,Z1067⟩,⟨Z1909,Z5629,Z1909,Z1909⟩,⟨(R Z2661 u119 119),Z6894,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R u71 Z324 71),Z4220,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5245,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2053,Z5715,Z2053,Z2053⟩,⟨(R u57 Z2933 57),Z7060,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u76 Z520 76),Z4481,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u127 (R u95 Z1594 95) 127),Z5452,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R Z2237 u108 108),Z5824,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3328,(R Z7271 u119 119),Z3328,Z3328⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z4660,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1776,Z5530,Z1776,Z1776⟩,⟨(R u127 Z2435 127),Z6733,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3550,Z7461,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3830,(R Z7756 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u82 Z1109 82),(R Z5159 u84 84),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1951,Z5655,Z1951,Z1951⟩,⟨(R Z2716 u84 84),Z6920,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z340 7),Z4334,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u95 Z1372 95),Z5273,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2074,Z5739,Z2074,Z2074⟩,⟨(R u121 Z2961 121),(R Z7130 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4516,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5471,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2295,Z5858,Z2295,Z2295⟩,⟨Z3382,Z7304,Z3382,Z3382⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z4716,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1813,Z5560,Z1813,Z1813⟩,⟨Z2482,Z6772,Z2482,Z2482⟩,⟨Z3619,(R Z7568 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3689,(R Z7616 u52 52),(R u1 Z7 1)⟩,⟨Z938,(R Z5098 u84 84),Z938,Z938⟩,⟨Z1851,Z5592,Z1851,Z1851⟩,⟨(R u121 Z2550 121),(R Z6842 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3877,Z7820,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1193,Z5208,Z1193,Z1193⟩,⟨Z1976,Z5678,Z1976,Z1976⟩,⟨(R u126 Z2812 126),Z6968,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4382,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,Z5418,Z1447,Z1447⟩,⟨(R u121 Z2126 121),Z5771,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7194,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u14 Z656 14),Z4576,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1726,Z5496,Z1726,Z1726⟩,⟨Z2348,Z6327,Z2348,Z2348⟩,⟨Z3456,(R (R Z7360 u28 28) u52 52),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3754,Z7675,(R u65 Z28 65)⟩,⟨Z1028,(R Z5122 u84 84),Z1028,Z1028⟩,⟨Z1888,Z5613,Z1888,Z1888⟩,⟨Z2630,(R Z6873 u119 119),Z2630,Z2630⟩⟩,⟨⟨(R u7 Z305 7),(R Z4180 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1229 u84 84),Z5232,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2018 71),Z5698,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7017,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u90 Z476 90),Z4440,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u62 (R u14 Z1516 14) 62),Z5438,(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨(R u44 Z2194 44),Z5798,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R (R u62 (R Z3194 u54 54) 62) u64 64),Z7243,(R (R u62 (R Z3194 u54 54) 62) u64 64),(R (R u62 (R Z3194 u54 54) 62) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4624,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,Z5517,Z1755,Z1755⟩,⟨(R u126 Z2391 126),(R Z6545 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3521,Z7417,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3801,(R Z7725 u52 52),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1074,(R Z5144 u84 84),Z1074,Z1074⟩,⟨Z1920,Z5634,Z1920,Z1920⟩,⟨(R Z2665 u119 119),(R Z6899 u52 52),(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u71 Z328 71),Z4235,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1279 121),Z5250,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2058,Z5723,Z2058,Z2058⟩,⟨(R u57 Z2939 57),Z7071,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z535,Z4487,Z535,Z535⟩,⟨(R u95 Z1600 95),Z5457,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨Z2241,Z5832,Z2241,Z2241⟩,⟨Z3341,Z7278,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z790 76),Z4675,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1789,Z5543,Z1789,Z1789⟩,⟨(R u127 Z2441 127),Z6742,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3579,(R Z7466 u52 52),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3837,(R (R Z7762 u28 28) u119 119),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u82 Z1121 82),(R Z5166 u84 84),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1956,Z5659,Z1956,Z1956⟩,⟨Z2735,Z6926,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z344 7),Z4342,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u95 Z1379 95),Z5278,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2078,Z5748,Z2078,Z2078⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7146,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4530,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R u1 Z1672 1),Z5476,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2318,Z5869,Z2318,Z2318⟩,⟨Z3388,Z7326,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z851 65),(R Z5060 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1817,Z5564,Z1817,Z1817⟩,⟨(R (R Z2501 u108 108) u128 128),Z6786,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3641,(R Z7578 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R Z7633 u28 28),(R u1 Z15 1)⟩,⟨Z958,(R Z5105 u84 84),Z958,Z958⟩,⟨Z1860,Z5596,Z1860,Z1860⟩,⟨(R (R Z2581 u52 52) u54 54),Z6856,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨Z247,Z3914,(R Z7825 u52 52),Z247⟩,⟨Z1200,Z5213,Z1200,Z1200⟩,⟨(R u7 Z1986 7),Z5683,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2818 126),Z6976,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4396,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1469 u31 31),Z5423,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u44 Z2138 44),Z5779,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3071,Z7199,Z3071,Z3071⟩⟩,⟨⟨(R u14 Z660 14),Z4590,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1739,Z5501,Z1739,Z1739⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6443 u52 52),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3498,(R Z7376 u119 119),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R Z7692 u28 28),(R u65 Z32 65)⟩,⟨Z1049,(R Z5128 u84 84),Z1049,Z1049⟩,⟨Z1897,Z5618,Z1897,Z1897⟩,⟨Z2642,Z6884,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z315 7),Z4196,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1234 u84 84),Z5237,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2031,Z5703,Z2031,Z2031⟩,⟨Z2917,(R Z7025 u52 52),Z2917,Z2917⟩⟩,⟨⟨(R u90 Z486 90),Z4451,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u127 (R u95 Z1583 95) 127),Z5443,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2226,Z5805,Z2226,Z2226⟩,⟨(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R Z7251 u28 28),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z736 71),Z4636,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1760,Z5522,Z1760,Z1760⟩,⟨(R Z2422 u63 63),Z6715,(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3527,Z7436,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3808,(R Z7742 u28 28),(R u65 Z68 65)⟩,⟨Z1079,(R Z5149 u84 84),Z1079,Z1079⟩,⟨Z1924,Z5641,Z1924,Z1924⟩,⟨Z2698,Z6906,Z2698,Z2698⟩⟩,⟨⟨(R u71 Z332 71),Z4316,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5256,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2064,Z5728,Z2064,Z2064⟩,⟨(R u57 Z2943 57),Z7076,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z575 76),Z4494,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5462,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u44 Z2247 44),Z5839,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3355,(R Z7291 u119 119),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z803 76),Z4688,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1793,Z5549,Z1793,Z1793⟩,⟨Z2449,(R Z6747 u119 119),Z2449,Z2449⟩,⟨Z3594,(R Z7473 u119 119),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3858,Z7798,(R Z163 u12 12)⟩,⟨(R u7 Z1135 7),(R Z5172 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1961,Z5664,Z1961,Z1961⟩,⟨Z2755,Z6935,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z364 71),Z4350,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u95 Z1386 95),Z5288,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2082,Z5755,Z2082,Z2082⟩,⟨(R u57 Z3020 57),Z7155,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u14 Z609 14),Z4546,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u65 Z1694 65),Z5481,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2323,Z6057,Z2323,Z2323⟩,⟨Z3422,(R Z7333 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z5066 u84 84),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1822,Z5569,Z1822,Z1822⟩,⟨(R (R Z2506 u108 108) u128 128),Z6810,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3647,(R Z7587 u119 119),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3713,(R Z7646 u28 28),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),(R Z5111 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1867,Z5602,Z1867,Z1867⟩,⟨(R u82 Z2596 82),(R Z6861 u52 52),(R u82 Z2596 82),(R u82 Z2596 82)⟩⟩,⟨⟨Z270,(R Z4150 u84 84),Z7834,Z270⟩,⟨Z1207,Z5220,Z1207,Z1207⟩,⟨(R u7 Z1993 7),Z5688,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2831,(R Z6990 u52 52),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z431 65),Z4408,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u95 Z1484 95),Z5429,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2180,Z5786,Z2180,Z2180⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z7220,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u14 Z669 14),Z4596,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1744,Z5509,Z1744,Z1744⟩,⟨(R u62 Z2365 62),Z6503,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3505,(R Z7382 u119 119),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3780,(R Z7710 u52 52),(R u1 Z36 1)⟩,⟨Z1056,(R Z5132 u84 84),Z1056,Z1056⟩,⟨Z1902,Z5623,Z1902,Z1902⟩,⟨Z2649,Z6889,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z319 71),Z4208,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1254 57),Z5241,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2044,Z5711,Z2044,Z2044⟩,⟨(R (R Z2926 u119 119) u128 128),Z7046,(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩⟩,⟨⟨(R Z515 u12 12),Z4472,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u127 (R u95 Z1588 95) 127),Z5447,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨Z2233,Z5818,Z2233,Z2233⟩,⟨Z3321,Z7265,Z3321,Z3321⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4652,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1764,Z5526,Z1764,Z1764⟩,⟨Z2428,Z6726,Z2428,Z2428⟩,⟨Z3534,(R Z7443 u119 119),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z88,Z3825,(R Z7749 u28 28),Z88⟩,⟨(R (R Z1101 u18 18) u54 54),(R Z5154 u84 84),(R (R Z1101 u18 18) u54 54),(R (R Z1101 u18 18) u54 54)⟩,⟨Z1937,Z5648,Z1937,Z1937⟩,⟨Z2709,Z6912,Z2709,Z2709⟩⟩,⟨⟨(R u7 Z336 7),Z4326,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5269,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2070,Z5733,Z2070,Z2070⟩,⟨(R u57 Z2948 57),Z7112,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u76 Z583 76),Z4502,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u95 Z1637 95),Z5467,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u44 Z2254 44),Z5850,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3373,Z7299,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z823 1),Z4700,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1799,Z5554,Z1799,Z1799⟩,⟨Z2463,Z6758,Z2463,Z2463⟩,⟨Z3614,(R Z7478 u119 119),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3862,Z7803,(R u76 Z182 76)⟩,⟨(R u7 Z1148 7),(R Z5176 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1966,Z5668,Z1966,Z1966⟩,⟨(R (R Z2769 u119 119) u125 125),Z6940,(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z4358,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u90 Z1424 90),Z5296,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u57 Z2095 57),Z5761,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),(R Z7161 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z644,Z4558,Z644,Z644⟩,⟨(R u65 Z1701 65),Z5486,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2334,Z6191,Z2334,Z2334⟩,⟨Z3428,(R Z7341 u52 52),Z3428,Z3428⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z5090 u84 84),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u44 Z1829 44),Z5581,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u57 Z2518 57),Z6822,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3665,(R Z7592 u28 28),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,Z7607,(R u1 Z4 1)⟩,⟨Z924,(R Z5095 u84 84),Z924,Z924⟩,⟨Z1847,Z5589,Z1847,Z1847⟩,⟨(R u121 Z2544 121),(R Z6837 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3874,(R Z7815 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5187 u84 84),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z1973,Z5674,Z1973,Z1973⟩,⟨(R u126 Z2806 126),Z6960,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4374,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1433 90),Z5307,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u121 Z2121 121),Z5768,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3048 121),(R Z7186 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z651,Z4568,Z651,Z651⟩,⟨Z1717,Z5492,Z1717,Z1717⟩,⟨(R Z2345 u125 125),Z6271,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3452,(R Z7351 u52 52),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3738,Z7668,(R u65 Z25 65)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z5118 u84 84),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨Z1873,Z5610,Z1873,Z1873⟩,⟨(R Z2607 u122 122),Z6869,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4171 u84 84),(R Z7847 u119 119),(R Z297 u78 78)⟩,⟨Z1223,Z5229,Z1223,Z1223⟩,⟨(R u71 Z2010 71),Z5694,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2851 u63 63),Z7009,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4428,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u62 Z1509 62),Z5435,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2188 u108 108) u122 122),Z5793,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u62 Z3182 62),(R Z7238 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z707 7),Z4610,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1752,Z5514,Z1752,Z1752⟩,⟨(R u126 Z2382 126),(R Z6525 u52 52),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3515,Z7389,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3787,Z7718,(R u1 Z44 1)⟩,⟨Z1070,(R Z5138 u84 84),Z1070,Z1070⟩,⟨Z1911,Z5630,Z1911,Z1911⟩,⟨(R Z2662 u119 119),Z6895,(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨(R u71 Z325 71),Z4224,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1274 121),Z5247,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2054,Z5717,Z2054,Z2054⟩,⟨(R u57 Z2935 57),Z7061,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u76 Z522 76),Z4483,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u127 (R u95 Z1595 95) 127),Z5454,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R Z2238 u108 108),Z5826,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3333,Z7272,Z3333,Z3333⟩⟩,⟨⟨Z758,Z4662,Z758,Z758⟩,⟨Z1782,Z5534,Z1782,Z1782⟩,⟨(R u127 Z2437 127),Z6735,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3572,Z7462,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3832,(R (R Z7757 u28 28) u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u82 Z1114 82),(R Z5162 u84 84),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1952,Z5656,Z1952,Z1952⟩,⟨(R Z2717 u84 84),(R Z6922 u28 28),(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u7 Z341 7),Z4336,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u95 Z1373 95),Z5274,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2075,Z5741,Z2075,Z2075⟩,⟨(R u121 Z2962 121),(R Z7131 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4524,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1659,Z5473,Z1659,Z1659⟩,⟨Z2310,Z5860,Z2310,Z2310⟩,⟨Z3384,(R Z7306 u119 119),Z3384,Z3384⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z4722,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1814,Z5561,Z1814,Z1814⟩,⟨Z2484,Z6773,Z2484,Z2484⟩,⟨Z3620,Z7570,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3690,(R Z7621 u52 52),(R u1 Z12 1)⟩,⟨Z940,(R Z5100 u84 84),Z940,Z940⟩,⟨Z1854,Z5593,Z1854,Z1854⟩,⟨(R u121 Z2551 121),(R Z6843 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3878,(R Z7821 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1194,Z5209,Z1194,Z1194⟩,⟨Z1977,Z5680,Z1977,Z1977⟩,⟨(R u126 Z2813 126),(R Z6969 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4384,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1453,Z5419,Z1453,Z1453⟩,⟨(R u121 Z2128 121),Z5772,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3058 121),Z7195,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u14 Z657 14),Z4578,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1729,Z5497,Z1729,Z1729⟩,⟨(R u62 Z2351 62),(R Z6341 u52 52),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3458,Z7370,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R Z7677 u119 119),(R u65 Z29 65)⟩,⟨Z1032,(R Z5123 u84 84),Z1032,Z1032⟩,⟨Z1893,Z5614,Z1893,Z1893⟩,⟨Z2632,Z6875,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z306 7),(R Z4182 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1230 u84 84),Z5233,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u71 Z2021 71),Z5699,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7020 u52 52),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4442,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u62 (R u14 Z1520 14) 62),Z5439,(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R u44 Z2196 44),Z5799,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u126 Z3207 126),Z7245,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4626,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1756,Z5518,Z1756,Z1756⟩,⟨(R Z2396 u78 78),(R Z6547 u28 28),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3522,(R Z7421 u52 52),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3803,(R Z7726 u119 119),(R u65 Z65 65)⟩,⟨Z1075,(R Z5145 u84 84),Z1075,Z1075⟩,⟨Z1921,Z5636,Z1921,Z1921⟩,⟨Z2693,(R Z6900 u119 119),Z2693,Z2693⟩⟩,⟨⟨(R u71 Z329 71),Z4246,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1280 121),Z5251,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2059,Z5725,Z2059,Z2059⟩,⟨(R u57 Z2940 57),(R Z7072 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z545,Z4488,Z545,Z545⟩,⟨Z1606,Z5458,Z1606,Z1606⟩,⟨(R u44 Z2243 44),Z5833,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3351,(R Z7282 u119 119),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z791 76),Z4676,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1790,Z5544,Z1790,Z1790⟩,⟨(R u127 Z2443 127),Z6743,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3589,(R Z7467 u119 119),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3839,(R (R Z7766 u28 28) u52 52),Z141⟩,⟨(R Z1126 u94 94),(R Z5167 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1957,Z5660,Z1957,Z1957⟩,⟨(R Z2740 u54 54),Z6927,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u71 Z361 71),Z4344,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1381,Z5283,Z1381,Z1381⟩,⟨Z2079,Z5750,Z2079,Z2079⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7150 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z599,Z4532,Z599,Z599⟩,⟨(R u1 Z1675 1),Z5477,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2319,(R Z6023 u52 52),Z2319,Z2319⟩,⟨Z3390,(R Z7330 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z853 65),(R Z5061 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,Z5566,Z1818,Z1818⟩,⟨(R (R Z2503 u108 108) u128 128),Z6787,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3642,Z7581,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3707,Z7636,(R u1 Z16 1)⟩,⟨Z961,(R Z5106 u84 84),Z961,Z961⟩,⟨Z1863,Z5598,Z1863,Z1863⟩,⟨(R (R (R Z2582 u18 18) u52 52) u54 54),Z6857,(R (R (R Z2582 u18 18) u52 52) u54 54),(R (R (R Z2582 u18 18) u52 52) u54 54)⟩⟩,⟨⟨(R u14 Z261 14),Z3955,(R Z7826 u119 119),(R u14 Z261 14)⟩,⟨Z1203,Z5215,Z1203,Z1203⟩,⟨(R u7 Z1987 7),Z5684,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2821,(R Z6982 u28 28),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z427 65),Z4400,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1470 u31 31),Z5424,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u44 Z2151 44),Z5781,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7200 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u14 Z661 14),Z4592,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1740,Z5503,Z1740,Z1740⟩,⟨(R u62 Z2360 62),(R Z6455 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3500,Z7377,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3775,(R (R Z7695 u28 28) u52 52),(R u65 Z33 65)⟩,⟨Z1051,(R Z5129 u84 84),Z1051,Z1051⟩,⟨Z1898,Z5619,Z1898,Z1898⟩,⟨Z2643,Z6885,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z316 7),Z4200,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1235,Z5238,Z1235,Z1235⟩,⟨Z2036,Z5705,Z2036,Z2036⟩,⟨Z2920,(R Z7026 u119 119),Z2920,Z2920⟩⟩,⟨⟨Z493,Z4456,Z493,Z493⟩,⟨(R u95 Z1584 95),Z5444,(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨Z2228,Z5809,Z2228,Z2228⟩,⟨Z3317,(R Z7252 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4642,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1761,Z5523,Z1761,Z1761⟩,⟨Z2423,Z6716,Z2423,Z2423⟩,⟨Z3528,Z7437,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3809,(R Z7743 u28 28),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1084,(R Z5150 u84 84),Z1084,Z1084⟩,⟨Z1925,Z5644,Z1925,Z1925⟩,⟨Z2700,Z6909,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z333 71),Z4320,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5260,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2067,Z5729,Z2067,Z2067⟩,⟨(R u57 Z2944 57),Z7100,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u76 Z577 76),Z4495,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1630 u31 31) u64 64),Z5464,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R u44 Z2248 44),Z5841,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3357,Z7294,Z3357,Z3357⟩⟩,⟨⟨Z804,Z4695,Z804,Z804⟩,⟨Z1794,Z5551,Z1794,Z1794⟩,⟨Z2454,Z6751,Z2454,Z2454⟩,⟨Z3595,Z7474,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z164,Z3859,Z7800,Z164⟩,⟨(R u7 Z1139 7),(R Z5173 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1962,Z5665,Z1962,Z1962⟩,⟨Z2764,(R Z6936 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z365 71),Z4352,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1391,Z5289,Z1391,Z1391⟩,⟨Z2083,Z5757,Z2083,Z2083⟩,⟨(R u57 Z3021 57),(R Z7156 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z615,Z4548,Z615,Z615⟩,⟨(R u65 Z1695 65),Z5482,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2325,Z6059,Z2325,Z2325⟩,⟨Z3424,Z7336,Z3424,Z3424⟩⟩,⟨⟨(R u82 Z897 82),(R Z5069 u84 84),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u44 Z1823 44),Z5570,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2507,Z6811,Z2507,Z2507⟩,⟨Z3649,(R Z7589 u28 28),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3725,(R Z7647 u28 28),(R u65 Z20 65)⟩,⟨(R Z968 u84 84),(R Z5113 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1868 u108 108),Z5604,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2598,Z6863,Z2598,Z2598⟩⟩,⟨⟨Z289,(R Z4152 u84 84),(R Z7835 u52 52),Z289⟩,⟨Z1210,Z5222,Z1210,Z1210⟩,⟨(R u7 Z1995 7),Z5689,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2838,(R Z6993 u28 28),Z2838,Z2838⟩⟩,⟨⟨Z436,Z4412,Z436,Z436⟩,⟨(R u95 Z1485 95),Z5431,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R (R Z2183 u108 108) u122 122),Z5789,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7227,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u14 Z675 14),Z4600,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1746,Z5510,Z1746,Z1746⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6507,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3506,Z7383,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3782,Z7713,(R u1 Z37 1)⟩,⟨Z1058,(R Z5133 u84 84),Z1058,Z1058⟩,⟨Z1903,Z5625,Z1903,Z1903⟩,⟨Z2655,Z6890,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z320 71),Z4214,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5242,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2046,Z5712,Z2046,Z2046⟩,⟨(R (R Z2928 u119 119) u128 128),Z7047,(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩⟩,⟨⟨(R Z517 u12 12),Z4474,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u127 (R u95 Z1589 95) 127),Z5448,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨Z2234,Z5819,Z2234,Z2234⟩,⟨Z3323,Z7266,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z746 71),Z4654,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,Z5527,Z1765,Z1765⟩,⟨Z2429,(R Z6729 u52 52),Z2429,Z2429⟩,⟨Z3545,(R Z7447 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3827,(R (R Z7752 u28 28) u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1102 u18 18) u54 54),(R Z5155 u84 84),(R (R Z1102 u18 18) u54 54),(R (R Z1102 u18 18) u54 54)⟩,⟨(R Z1945 u54 54),Z5650,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2713,(R Z6915 u52 52),Z2713,Z2713⟩⟩,⟨⟨(R u7 Z337 7),Z4328,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5270,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2071,Z5734,Z2071,Z2071⟩,⟨(R u121 Z2955 121),Z7121,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z584 76),Z4506,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u95 Z1638 95),Z5468,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u44 Z2256 44),Z5853,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3375,Z7300,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z825 1),Z4702,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1802,Z5556,Z1802,Z1802⟩,⟨Z2469,Z6759,Z2469,Z2469⟩,⟨Z3615,Z7480,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3864,(R Z7806 u52 52),(R u76 Z185 76)⟩,⟨(R u71 Z1158 71),(R Z5178 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1968,Z5669,Z1968,Z1968⟩,⟨(R Z2770 u125 125),Z6941,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z369 71),Z4360,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u76 Z1426 76),Z5299,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2112 121),Z5762,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3034 57),(R Z7162 u119 119),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z646 u78 78),Z4560,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1703 65),Z5488,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2336,(R Z6195 u28 28),Z2336,Z2336⟩,⟨Z3430,(R Z7343 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z5091 u84 84),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1831,Z5582,Z1831,Z1831⟩,⟨(R u121 Z2535 121),Z6823,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3668,(R (R Z7595 u28 28) u52 52),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,(R Z7610 u52 52),(R u1 Z5 1)⟩,⟨Z926,(R Z5096 u84 84),Z926,Z926⟩,⟨Z1848,Z5590,Z1848,Z1848⟩,⟨(R u121 Z2547 121),(R Z6840 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3875,(R (R Z7817 u52 52) u119 119),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5188 u84 84),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z1974,Z5675,Z1974,Z1974⟩,⟨(R u126 Z2807 126),(R Z6961 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4376,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5308,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u121 Z2123 121),Z5769,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7187 u119 119),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u14 Z653 14),Z4570,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1723,Z5494,Z1723,Z1723⟩,⟨(R Z2346 u125 125),Z6305,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3454,(R Z7356 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3739,(R Z7672 u119 119),(R u65 Z26 65)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z5120 u84 84),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z1876,Z5611,Z1876,Z1876⟩,⟨Z2613,Z6871,Z2613,Z2613⟩⟩,⟨⟨(R Z298 u78 78),(R Z4172 u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1224,Z5230,Z1224,Z1224⟩,⟨(R u71 Z2012 71),Z5695,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2878,(R Z7014 u52 52),Z2878,Z2878⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4430,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u62 (R u14 Z1510 14) 62),Z5436,(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨Z2189,Z5794,Z2189,Z2189⟩,⟨(R u62 Z3183 62),Z7240,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u7 Z710 7),Z4614,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1753,Z5515,Z1753,Z1753⟩,⟨(R u126 Z2386 126),(R Z6527 u52 52),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3517,(R Z7390 u52 52),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3789,(R Z7721 u52 52),(R u65 Z62 65)⟩,⟨Z1072,(R Z5141 u84 84),Z1072,Z1072⟩,⟨Z1914,Z5632,Z1914,Z1914⟩,⟨Z2663,Z6896,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z326 71),Z4226,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),Z5248,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2055,Z5718,Z2055,Z2055⟩,⟨(R u57 Z2936 57),Z7062,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u76 Z523 76),Z4484,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u127 (R u95 Z1597 95) 127),Z5455,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R Z2239 u108 108),Z5829,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3335,Z7273,Z3335,Z3335⟩⟩,⟨⟨(R u14 Z774 14),Z4666,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1787,Z5540,Z1787,Z1787⟩,⟨Z2438,Z6740,Z2438,Z2438⟩,⟨Z3574,Z7463,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3833,(R (R Z7758 u28 28) u119 119),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u82 Z1115 82),(R Z5163 u84 84),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1953,Z5657,Z1953,Z1953⟩,⟨(R Z2718 u84 84),Z6924,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u7 Z342 7),Z4338,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1375,Z5275,Z1375,Z1375⟩,⟨Z2076,Z5743,Z2076,Z2076⟩,⟨(R u121 Z2963 121),(R Z7132 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4526,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u1 Z1663 1),Z5474,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2313,Z5864,Z2313,Z2313⟩,⟨Z3385,Z7320,Z3385,Z3385⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z4724,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1815,Z5562,Z1815,Z1815⟩,⟨Z2489,Z6774,Z2489,Z2489⟩,⟨Z3632,Z7572,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3691,(R Z7625 u52 52),(R u1 Z13 1)⟩,⟨Z942,(R Z5102 u84 84),Z942,Z942⟩,⟨Z1856,Z5594,Z1856,Z1856⟩,⟨Z2556,(R (R Z6846 u28 28) u52 52),Z2556,Z2556⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3879,(R Z7822 u119 119),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1195,Z5210,Z1195,Z1195⟩,⟨(R u7 Z1981 7),Z5681,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2815 126),(R Z6972 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4392,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1455,Z5421,Z1455,Z1455⟩,⟨Z2131,Z5775,Z2131,Z2131⟩,⟨(R u121 Z3059 121),Z7196,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u14 Z658 14),Z4582,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1734,Z5499,Z1734,Z1734⟩,⟨(R u62 Z2354 62),Z6405,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3471,Z7372,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3757,(R Z7690 u28 28),(R u65 Z30 65)⟩,⟨Z1044,(R Z5125 u84 84),Z1044,Z1044⟩,⟨Z1894,Z5615,Z1894,Z1894⟩,⟨(R Z2635 u52 52),(R Z6876 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4184 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1231 u84 84),Z5235,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2024 u119 119),Z5700,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7021 u119 119),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),Z4446,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u95 Z1581 95),Z5440,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u44 Z2198 44),Z5800,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7247 u119 119),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4628,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1758,Z5519,Z1758,Z1758⟩,⟨Z2401,(R (R Z6563 u28 28) u52 52),Z2401,Z2401⟩,⟨Z3524,(R Z7424 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3805,(R (R Z7732 u52 52) u119 119),(R u65 Z66 65)⟩,⟨Z1076,(R Z5146 u84 84),Z1076,Z1076⟩,⟨Z1922,Z5639,Z1922,Z1922⟩,⟨Z2695,Z6901,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z330 71),Z4248,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5252,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2061,Z5726,Z2061,Z2061⟩,⟨(R u57 Z2941 57),Z7074,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z573 76),Z4490,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1627 u28 28) u31 31),Z5459,(R (R Z1627 u28 28) u31 31),(R (R Z1627 u28 28) u31 31)⟩,⟨(R u44 Z2244 44),Z5835,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3352,Z7284,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z801 76),Z4680,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1791,Z5546,Z1791,Z1791⟩,⟨(R u127 Z2444 127),Z6745,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3591,Z7468,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z160,Z3841,(R (R (R Z7768 u28 28) u52 52) u119 119),Z160⟩,⟨Z1129,(R Z5168 u84 84),Z1129,Z1129⟩,⟨Z1959,Z5661,Z1959,Z1959⟩,⟨(R Z2741 u54 54),(R Z6931 u119 119),(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u71 Z362 71),Z4346,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u95 Z1384 95),Z5285,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2080,Z5753,Z2080,Z2080⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7152,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u14 Z602 14),Z4535,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u65 Z1689 65),Z5478,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2320,Z6029,Z2320,Z2320⟩,⟨Z3413,(R Z7331 u119 119),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z854 65),(R Z5063 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,Z5567,Z1819,Z1819⟩,⟨(R Z2504 u128 128),Z6788,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3644,Z7582,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3708,Z7637,(R u1 Z17 1)⟩,⟨(R Z964 u84 84),(R Z5107 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1865 u108 108),Z5600,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R (R Z2586 u18 18) u52 52) u54 54),Z6858,(R (R (R Z2586 u18 18) u52 52) u54 54),(R (R (R Z2586 u18 18) u52 52) u54 54)⟩⟩,⟨⟨(R u14 Z264 14),(R Z4136 u84 84),(R Z7830 u52 52),(R u14 Z264 14)⟩,⟨Z1205,Z5218,Z1205,Z1205⟩,⟨(R u7 Z1990 7),Z5685,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2826,Z6985,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z428 65),Z4403,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1471 u31 31),Z5426,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2161,Z5783,Z2161,Z2161⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),(R Z7201 u119 119),(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u14 Z663 14),Z4594,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1741,Z5504,Z1741,Z1741⟩,⟨(R u62 Z2362 62),(R Z6493 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3501,Z7378,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3776,(R (R Z7696 u28 28) u119 119),(R u65 Z34 65)⟩,⟨Z1053,(R Z5130 u84 84),Z1053,Z1053⟩,⟨Z1899,Z5621,Z1899,Z1899⟩,⟨Z2647,Z6886,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z317 7),Z4204,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),Z5239,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2041,Z5709,Z2041,Z2041⟩,⟨Z2923,Z7028,Z2923,Z2923⟩⟩,⟨⟨Z512,Z4462,Z512,Z512⟩,⟨(R u95 Z1585 95),Z5445,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨Z2230,Z5812,Z2230,Z2230⟩,⟨Z3318,(R (R Z7255 u28 28) u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z740 71),Z4644,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1762,Z5524,Z1762,Z1762⟩,⟨(R Z2426 u63 63),Z6724,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3530,Z7438,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R (R Z7746 u28 28) u52 52),(R u65 Z70 65)⟩,⟨(R (R Z1098 u18 18) u54 54),(R Z5151 u84 84),(R (R Z1098 u18 18) u54 54),(R (R Z1098 u18 18) u54 54)⟩,⟨Z1928,Z5645,Z1928,Z1928⟩,⟨Z2704,Z6910,Z2704,Z2704⟩⟩,⟨⟨Z334,Z4322,Z334,Z334⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5266,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2068,Z5730,Z2068,Z2068⟩,⟨(R u57 Z2946 57),Z7101,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z578 76),Z4498,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5465,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u44 Z2250 44),Z5845,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3359,Z7296,Z3359,Z3359⟩⟩,⟨⟨(R Z808 u78 78),Z4696,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1796,Z5552,Z1796,Z1796⟩,⟨(R u44 Z2459 44),Z6756,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3596,Z7476,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3860,(R Z7801 u52 52),(R Z166 u12 12)⟩,⟨(R u7 Z1141 7),(R Z5174 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1963,Z5666,Z1963,Z1963⟩,⟨(R (R Z2766 u119 119) u125 125),Z6938,(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4354,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1421 90),Z5290,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u57 Z2086 57),Z5758,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),(R Z7157 u119 119),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z625,Z4554,Z625,Z625⟩,⟨(R u65 Z1698 65),Z5484,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2330,(R Z6095 u52 52),Z2330,Z2330⟩,⟨Z3425,Z7337,Z3425,Z3425⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z5071 u84 84),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1825,Z5575,Z1825,Z1825⟩,⟨(R u57 Z2509 57),Z6813,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3651,(R Z7590 u28 28),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R (R Z7650 u28 28) u52 52),(R u65 Z21 65)⟩,⟨Z969,(R Z5115 u84 84),Z969,Z969⟩,⟨(R Z1869 u108 108),Z5606,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u82 Z2599 82),Z6864,(R u82 Z2599 82),(R u82 Z2599 82)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4154 u84 84),(R Z7836 u119 119),(R Z294 u78 78)⟩,⟨Z1212,Z5223,Z1212,Z1212⟩,⟨(R u7 Z1996 7),Z5690,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2848,(R Z6995 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z440,Z4414,Z440,Z440⟩,⟨(R u95 Z1487 95),Z5432,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R (R Z2185 u108 108) u122 122),Z5790,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7228 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u14 Z676 14),Z4602,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1749,Z5511,Z1749,Z1749⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6509,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3509,Z7385,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3783,Z7715,(R u1 Z39 1)⟩,⟨Z1062,(R Z5134 u84 84),Z1062,Z1062⟩,⟨Z1905,Z5626,Z1905,Z1905⟩,⟨Z2659,(R Z6891 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z321 71),Z4216,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5243,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2047,Z5713,Z2047,Z2047⟩,⟨(R (R Z2929 u119 119) u128 128),Z7055,(R (R Z2929 u119 119) u128 128),(R (R Z2929 u119 119) u128 128)⟩⟩,⟨⟨(R Z518 u12 12),Z4476,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u95 Z1591 95),Z5449,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨Z2235,Z5820,Z2235,Z2235⟩,⟨Z3325,Z7267,Z3325,Z3325⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4655,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1771,Z5528,Z1771,Z1771⟩,⟨(R u127 Z2430 127),Z6731,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3546,(R Z7448 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3828,(R (R Z7753 u28 28) u119 119),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 Z1103 82),(R Z5157 u84 84),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z1948 u54 54),Z5653,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2714 u84 84),(R Z6916 u119 119),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u7 Z338 7),Z4330,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1365 u28 28),Z5271,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2072,Z5735,Z2072,Z2072⟩,⟨(R u121 Z2956 121),Z7122,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z586 76),Z4508,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u95 Z1640 95),Z5469,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u44 Z2259 44),Z5855,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3378,Z7301,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z827 1),Z4703,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1805,Z5557,Z1805,Z1805⟩,⟨(R u44 Z2472 44),(R Z6762 u52 52),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3616,(R Z7482 u119 119),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3866,Z7809,(R Z190 u84 84)⟩,⟨(R u71 Z1161 71),(R Z5179 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1969,Z5670,Z1969,Z1969⟩,⟨(R (R Z2771 u119 119) u125 125),Z6943,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4362,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1427,Z5301,Z1427,Z1427⟩,⟨(R u121 Z2115 121),Z5764,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7176,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z647 u78 78),Z4562,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1704 65),Z5489,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2339,Z6245,Z2339,Z2339⟩,⟨Z3443,Z7346,Z3443,Z3443⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R Z5092 u84 84),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u44 Z1833 44),Z5584,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u121 Z2538 121),Z6832,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3670,(R (R Z7596 u28 28) u119 119),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3679,Z7613,(R u1 Z6 1)⟩,⟨Z935,(R Z5097 u84 84),Z935,Z935⟩,⟨Z1850,Z5591,Z1850,Z1850⟩,⟨(R u121 Z2548 121),(R Z6841 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3876,Z7818,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,(R Z5190 u84 84),Z1182,Z1182⟩,⟨Z1975,Z5676,Z1975,Z1975⟩,⟨(R u126 Z2809 126),Z6965,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4380,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u76 Z1439 76),Z5310,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2125 121),Z5770,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7191,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u14 Z654 14),Z4571,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1724,Z5495,Z1724,Z1724⟩,⟨(R Z2347 u125 125),Z6325,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3455,(R Z7357 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3750,Z7673,(R u65 Z27 65)⟩,⟨Z1023,(R Z5121 u84 84),Z1023,Z1023⟩,⟨Z1879,Z5612,Z1879,Z1879⟩,⟨Z2625,(R Z6872 u52 52),Z2625,Z2625⟩⟩,⟨⟨(R u7 Z304 7),(R Z4176 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1228,Z5231,Z1228,Z1228⟩,⟨(R u71 Z2016 71),Z5696,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2888,Z7016,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z470 76),Z4434,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u62 Z1515 62),Z5437,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u44 Z2193 44),Z5796,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u62 Z3193 62),Z7242,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z714 7),Z4616,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1754,Z5516,Z1754,Z1754⟩,⟨(R u126 Z2388 126),(R Z6529 u119 119),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3519,(R Z7391 u119 119),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3792,(R Z7722 u119 119),(R u65 Z63 65)⟩,⟨Z1073,(R Z5142 u84 84),Z1073,Z1073⟩,⟨Z1919,Z5633,Z1919,Z1919⟩,⟨(R Z2664 u119 119),Z6898,(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨(R u71 Z327 71),Z4228,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1277 121),Z5249,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2057,Z5719,Z2057,Z2057⟩,⟨(R u57 Z2938 57),Z7069,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u76 Z529 76),Z4486,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u127 (R u95 Z1598 95) 127),Z5456,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R Z2240 u108 108),Z5830,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3339,(R Z7276 u52 52),Z3339,Z3339⟩⟩,⟨⟨(R Z783 u12 12),Z4668,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1788,Z5542,Z1788,Z1788⟩,⟨(R u127 Z2439 127),Z6741,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3575,Z7465,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3835,(R (R Z7761 u28 28) u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1118,(R Z5165 u84 84),Z1118,Z1118⟩,⟨Z1955,Z5658,Z1955,Z1955⟩,⟨Z2719,Z6925,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z343 7),Z4340,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u95 Z1378 95),Z5277,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2077,Z5745,Z2077,Z2077⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7145,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4528,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R u1 Z1666 1),Z5475,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2316,Z5866,Z2316,Z2316⟩,⟨Z3386,Z7325,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z849 65),(R Z5059 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1816,Z5563,Z1816,Z1816⟩,⟨Z2495,Z6780,Z2495,Z2495⟩,⟨Z3635,(R Z7576 u52 52),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3694,(R Z7630 u52 52),(R u1 Z14 1)⟩,⟨Z943,(R Z5103 u84 84),Z943,Z943⟩,⟨Z1857,Z5595,Z1857,Z1857⟩,⟨Z2560,(R (R Z6847 u28 28) u119 119),Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3881,Z7824,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1197,Z5212,Z1197,Z1197⟩,⟨(R u7 Z1984 7),Z5682,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2816 126),Z6975,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4394,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1464,Z5422,Z1464,Z1464⟩,⟨Z2136,Z5777,Z2136,Z2136⟩,⟨(R u121 Z3060 121),Z7197,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u14 Z659 14),Z4584,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1735,Z5500,Z1735,Z1735⟩,⟨(R u62 Z2356 62),Z6407,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3472,(R Z7375 u52 52),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R Z7691 u28 28),(R u65 Z31 65)⟩,⟨Z1046,(R Z5127 u84 84),Z1046,Z1046⟩,⟨Z1895,Z5617,Z1895,Z1895⟩,⟨(R Z2637 u52 52),(R Z6881 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z314 7),Z4194,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1233 u84 84),Z5236,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2030,Z5702,Z2030,Z2030⟩,⟨Z2916,Z7022,Z2916,Z2916⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4448,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u95 Z1582 95),Z5441,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2207,Z5802,Z2207,Z2207⟩,⟨(R u127 (R u95 Z3256 95) 127),(R Z7250 u28 28),(R u127 (R u95 Z3256 95) 127),(R u127 (R u95 Z3256 95) 127)⟩⟩,⟨⟨(R u71 Z733 71),Z4631,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1759,Z5521,Z1759,Z1759⟩,⟨Z2402,Z6713,Z2402,Z2402⟩,⟨Z3525,Z7428,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3806,(R Z7741 u28 28),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1078,(R Z5148 u84 84),Z1078,Z1078⟩,⟨Z1923,Z5640,Z1923,Z1923⟩,⟨Z2697,Z6902,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z331 71),Z4314,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 Z1317 90),Z5253,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2062,Z5727,Z2062,Z2062⟩,⟨(R u57 Z2942 57),Z7075,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z574 76),Z4492,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5460,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u44 Z2245 44),Z5838,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3353,(R Z7286 u119 119),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z802 76),Z4686,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1792,Z5548,Z1792,Z1792⟩,⟨(R u127 Z2446 127),(R Z6746 u52 52),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3593,Z7469,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3854,Z7797,(R Z162 u12 12)⟩,⟨(R u7 Z1132 7),(R Z5170 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1960,Z5663,Z1960,Z1960⟩,⟨(R Z2744 u54 54),Z6933,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u71 Z363 71),Z4348,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u95 Z1385 95),Z5286,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2081,Z5754,Z2081,Z2081⟩,⟨Z3018,Z7153,Z3018,Z3018⟩⟩,⟨⟨(R u14 Z605 14),Z4540,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u65 Z1692 65),Z5479,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2321,Z6031,Z2321,Z2321⟩,⟨Z3420,Z7332,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z856 65),(R Z5064 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u44 Z1820 44),Z5568,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z6791 u52 52),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3645,(R Z7586 u52 52),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3712,(R Z7641 u52 52),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),(R Z5108 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1866 u108 108),Z5601,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u82 Z2590 82),Z6860,(R u82 Z2590 82),(R u82 Z2590 82)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4142 u84 84),(R Z7831 u119 119),(R u14 Z267 14)⟩,⟨Z1206,Z5219,Z1206,Z1206⟩,⟨(R u7 Z1992 7),Z5687,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2829,Z6986,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z430 65),Z4404,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1472,Z5427,Z1472,Z1472⟩,⟨Z2171,Z5784,Z2171,Z2171⟩,⟨(R (R Z3119 u122 122) u128 128),Z7216,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u14 Z665 14),Z4595,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1743,Z5506,Z1743,Z1743⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6495 u28 28),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3503,(R Z7381 u52 52),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3778,Z7705,Z35⟩,⟨Z1054,(R Z5131 u84 84),Z1054,Z1054⟩,⟨Z1900,Z5622,Z1900,Z1900⟩,⟨Z2648,Z6888,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z318 71),Z4206,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1253 57),Z5240,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2042,Z5710,Z2042,Z2042⟩,⟨(R (R Z2925 u119 119) u128 128),(R Z7030 u119 119),(R (R Z2925 u119 119) u128 128),(R (R Z2925 u119 119) u128 128)⟩⟩,⟨⟨(R Z514 u12 12),Z4469,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u127 (R u95 Z1586 95) 127),Z5446,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨Z2232,Z5814,Z2232,Z2232⟩,⟨Z3319,(R (R Z7256 u28 28) u119 119),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z742 71),Z4650,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1763,Z5525,Z1763,Z1763⟩,⟨(R Z2427 u63 63),Z6725,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3531,(R Z7442 u52 52),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3824,(R Z7748 u28 28),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1100 u54 54),(R Z5153 u84 84),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z1931,Z5647,Z1931,Z1931⟩,⟨Z2706,Z6911,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z335 7),Z4324,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,Z5268,Z1341,Z1341⟩,⟨Z2069,Z5732,Z2069,Z2069⟩,⟨(R u57 Z2947 57),(R Z7105 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z580 76),Z4500,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5466,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u44 Z2253 44),Z5848,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3372,(R Z7297 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z811,Z4699,Z811,Z811⟩,⟨Z1797,Z5553,Z1797,Z1797⟩,⟨(R u44 Z2461 44),Z6757,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3613,(R Z7477 u52 52),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3861,(R Z7802 u119 119),(R u76 Z178 76)⟩,⟨(R u7 Z1145 7),(R Z5175 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1965,Z5667,Z1965,Z1965⟩,⟨(R (R Z2767 u119 119) u125 125),Z6939,(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z4356,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5294,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u57 Z2089 57),Z5759,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),Z7158,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z637,Z4556,Z637,Z637⟩,⟨(R u65 Z1700 65),Z5485,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2332,Z6127,Z2332,Z2332⟩,⟨Z3427,Z7338,Z3427,Z3427⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z5089 u84 84),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u44 Z1827 44),Z5579,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u57 Z2512 57),(R Z6819 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3663,(R Z7591 u28 28),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,Z7660,(R u65 Z22 65)⟩,⟨Z976,(R Z5116 u84 84),Z976,Z976⟩,⟨(R Z1870 u108 108),Z5608,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u82 Z2602 82),Z6866,(R u82 Z2602 82),(R u82 Z2602 82)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4156 u84 84),(R Z7840 u52 52),(R Z295 u78 78)⟩,⟨Z1217,Z5225,Z1217,Z1217⟩,⟨(R u7 Z1997 7),Z5691,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2849 u63 63),(R Z6996 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u14 Z447 14),Z4416,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5433,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5791,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7232,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u14 Z677 14),Z4603,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1750,Z5512,Z1750,Z1750⟩,⟨(R u126 Z2377 126),Z6513,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3510,(R Z7386 u52 52),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3784,(R Z7716 u52 52),(R u1 Z40 1)⟩,⟨Z1064,(R Z5135 u84 84),Z1064,Z1064⟩,⟨Z1908,Z5628,Z1908,Z1908⟩,⟨(R Z2660 u119 119),Z6893,(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R u71 Z322 71),Z4218,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5244,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2052,Z5714,Z2052,Z2052⟩,⟨(R Z2930 u128 128),(R Z7058 u28 28),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z519,Z4478,Z519,Z519⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5450,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R Z2236 u108 108),Z5821,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3326,(R Z7270 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z749 71),Z4658,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1773,Z5529,Z1773,Z1773⟩,⟨(R u127 Z2433 127),Z6732,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3547,(R (R Z7451 u28 28) u52 52),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3829,(R Z7754 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z1108 82),(R Z5158 u84 84),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z1949 u54 54),Z5654,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R Z2715 u84 84),Z6919,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u7 Z339 7),Z4332,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1369,Z5272,Z1369,Z1369⟩,⟨Z2073,Z5736,Z2073,Z2073⟩,⟨(R u121 Z2957 121),(R Z7126 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z589 76),Z4514,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1649,Z5470,Z1649,Z1649⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5857,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3380,Z7302,Z3380,Z3380⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z4704,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1808,Z5559,Z1808,Z1808⟩,⟨(R Z2478 u64 64),Z6764,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3617,Z7567,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z194,Z3868,(R Z7810 u52 52),Z194⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5181 u84 84),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z1971,Z5672,Z1971,Z1971⟩,⟨(R u126 Z2800 126),(R Z6945 u119 119),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z386,Z4364,Z386,Z386⟩,⟨(R u76 Z1430 76),Z5304,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u121 Z2117 121),Z5765,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3046 121),Z7182,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z649 u78 78),Z4564,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1706,Z5490,Z1706,Z1706⟩,⟨(R Z2342 u125 125),(R Z6255 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3446,Z7347,Z3446,Z3446⟩⟩,⟨⟨Z917,(R Z5093 u84 84),Z917,Z917⟩,⟨(R u44 Z1836 44),Z5587,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u121 Z2541 121),Z6833,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3671,Z7605,Z3671,Z3671⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37575 ok37575)
