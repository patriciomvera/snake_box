import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s39383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 57349) (lf 57349)) (node (lf 11476967587) (lf 9150503880653881835548) (lf 11476967587) (lf 11476967587)) (node (lf 117111478853827) (lf 9371954912317672259668) (lf 117111478853827) (lf 117111478853827)) (node (lf 6510338081) (lf 7453250299084138692628) (lf 6510338081) (lf 6510338081))) (node (node (lf 352267) (lf 900819990360948790) (lf 352267) (lf 352267)) (node (lf 3221569548) (lf 8855355989767643299894) (lf 3221569548) (lf 3221569548)) (node (lf 110514207752328) (lf 9372063010803357253738) (lf 110514207752328) (lf 110514207752328)) (node (lf 66528037642341) (lf 828753601236353050) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14027071633) (lf 918844280247222279) (lf 14027071633) (lf 14027071633)) (node (lf 65425170161687) (lf 9150566947541339553850) (lf 65425170161687) (lf 65425170161687)) (node (lf 14966972615) (lf 8191102041038283653128) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762365821102) (lf 909828290805055524) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 8043618172539877081226) (lf 1117015861950873696) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405495) (lf 8412670170690432434248) (lf 106115691405495) (lf 106115691405495)) (node (lf 16577519767) (lf 828750301761896460) (lf 16577519767) (lf 16577519767)) (node (lf 140203773386943) (lf 909823888732012592) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1204359) (lf 3342673) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 8855446047466539712540) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 8412724223781565628506) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369789635) (lf 1071938082557460500) (lf 15369789635) (lf 15369789635))) (node (node (lf 918813498284261508) (lf 1053942377691824182) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819243183) (lf 9371927874227233570870) (lf 12819243183) (lf 12819243183)) (node (lf 120410416455883) (lf 5903624711100845686792) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411962059) (lf 8781505947684724785178) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 172051) (lf 1080973871060746312) (lf 172051) (lf 172051)) (node (lf 135802505322647) (lf 8043681241621995257920) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709085573325) (lf 891813890416492552) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507124760752) (lf 882806693175001126) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10805813389) (lf 1144040758518464614) (lf 10805813389) (lf 10805813389)) (node (lf 9371810785588751548574) (lf 8855446071655795523656) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 991305) (lf 7453250294686092181516) (lf 991305) (lf 991305)) (node (lf 3293449) (lf 999913478834339920) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3309935) (lf 2483134469) (lf 2483134469)) (node (lf 11208532105) (lf 9372062967922403770396) (lf 11208532105) (lf 11208532105)) (node (lf 15503794375) (lf 9372026973210245202010) (lf 15503794375) (lf 15503794375)) (node (lf 15369781444) (lf 7453232285785140805654) (lf 15369781444) (lf 15369781444))) (node (node (lf 1302673) (lf 1026922978950807610) (lf 1302673) (lf 1302673)) (node (lf 12953460911) (lf 8855491097756464660534) (lf 12953460911) (lf 12953460911)) (node (lf 44535388872717) (lf 6051225685288554807304) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856897071) (lf 855785095008075808) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1237015) (lf 1008922874092453972) (lf 1237015) (lf 1237015)) (node (lf 34088820293674) (lf 9150539929242110165056) (lf 34088820293674) (lf 34088820293674)) (node (lf 8265082710607389065360) (lf 8781541966586139164680) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023543) (lf 855785095679164458) (lf 2023543) (lf 2023543))) (node (node (lf 14966595743) (lf 8264961085922410414108) (lf 14966595743) (lf 14966595743)) (node (lf 12953526449) (lf 9372026963314640552008) (lf 12953526449) (lf 12953526449)) (node (lf 122060489179290) (lf 891789699013197836) (lf 122060489179290) (lf 122060489179290)) (lf 3162395))) (node (node (node (lf 188423) (lf 1026906486276390940) (lf 188423) (lf 188423)) (node (lf 7181000739) (lf 9150449851752004452406) (lf 7181000739) (lf 7181000739)) (node (lf 57729796874309) (lf 8855473108646722584676) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805726941383) (lf 7674755344256643710998) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288473613) (lf 981890281211904064) (lf 3288473613) (lf 3288473613)) (node (lf 12550856883) (lf 8486403096093294919738) (lf 12550856883) (lf 12550856883)) (node (lf 5436465223) (lf 8781370829800298774536) (lf 5436465223) (lf 5436465223)) (node (lf 132507192090799) (lf 828753601907441700) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 172041) (lf 1026940568519524359) (lf 172041) (lf 172041)) (node (lf 1532061) (lf 9150620994035402981440) (lf 1532061) (lf 1532061)) (node (lf 1744981) (lf 7453151215494289850380) (lf 1744981) (lf 1744981)) (node (lf 2023607) (lf 7674755355251759988778) (lf 2023607) (lf 2023607))) (node (node (lf 123705863954589) (lf 8486367050803601473564) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235375299) (lf 8855473095452583051340) (lf 15235375299) (lf 15235375299)) (node (lf 123710025195679) (lf 828750302298767380) (lf 123710025195679) (lf 123710025195679)) (lf 3162411)))) (node (node (node (node (lf 548869) (lf 3227975) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 8486457122796149047324) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182403) (lf 9150611997831264501844) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025113761) (lf 855785094202769428) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1400971) (lf 954863185889493046) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 8412670160794827784246) (lf 3288719403) (lf 3288719403)) (node (lf 50033081294923) (lf 5682227753418909384712) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196226605860044900) (lf 7231889373497756303386) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1812127763) (lf 954873081494143048) (lf 1812127763) (lf 1812127763)) (node (lf 531454995955236886) (lf 9371954898024021098554) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 53331750412365) (lf 7010528434717234380808) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913489) (lf 7453340379872779288612) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 15944730714125) (lf 1035953267949748324) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200686117047) (lf 9150539933640156676168) (lf 140200686117047) (lf 140200686117047)) (node (lf 135254024700054) (lf 7010501415318493364236) (lf 135254024700054) (lf 135254024700054)) (node (lf 140203706269886) (lf 909831590682116158) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1335435) (lf 3211615) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 8634103132980131954716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 9150593986731289870426) (lf 1630279) (lf 1630279)) (node (lf 15504007331) (lf 6125039690877872898070) (lf 15504007331) (lf 15504007331))) (node (node (lf 253969) (lf 1116992772475125814) (lf 253969) (lf 253969)) (node (lf 16040452267) (lf 8855446061760190873654) (lf 16040452267) (lf 16040452267)) (node (lf 129207314784459) (lf 5903633718300100444168) (lf 129207314784459) (lf 129207314784459)) (node (lf 130857656139978) (lf 6272631663363885400096) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 172037) (lf 1144024265575612488) (lf 172037) (lf 172037)) (node (lf 9076653869361651925142) (lf 8855337980866691924032) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132506252353743) (lf 101164197412872) (lf 132506252353743) (lf 132506252353743)) (node (lf 974899) (lf 999900283486847014) (lf 974899) (lf 974899))) (node (node (lf 2214846491) (lf 1144042956669141003) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 8634103157169387765832) (lf 1581121) (lf 1581121)) (node (lf 52232909840411) (lf 7453277316283856453644) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 882809987549134910) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 12416589989) (lf 8264979114614571089974) (lf 12416589989) (lf 12416589989)) (node (lf 1646665) (lf 8855464099248444571744) (lf 1646665) (lf 1646665)) (node (lf 15369535652) (lf 7453250300183650320406) (lf 15369535652) (lf 15369535652))) (node (node (lf 1433739) (lf 1080966172666970123) (lf 1433739) (lf 1433739)) (node (lf 16174817457) (lf 9372062982216054931510) (lf 16174817457) (lf 16174817457)) (node (lf 43985633050636) (lf 828747002958528520) (lf 43985633050636) (lf 43985633050636)) (node (lf 61030076833839) (lf 7305793446681575456800) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10671546515) (lf 1035944471588290644) (lf 10671546515) (lf 10671546515)) (node (lf 12819325107) (lf 8486484164185122619456) (lf 12819325107) (lf 12819325107)) (node (lf 8855446076609772716176) (lf 936823496263729160) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8523800679) (lf 999900283755282474) (lf 8523800679) (lf 8523800679))) (node (node (lf 12819095703) (lf 8855256896282189807644) (lf 12819095703) (lf 12819095703)) (node (lf 869299194036617376) (lf 8634031101774372962380) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332690034767) (lf 5903633724897170210836) (lf 53332690034767) (lf 53332690034767)) (lf 3293467))) (node (node (node (lf 1237127) (lf 1080949681804935196) (lf 1237127) (lf 1237127)) (node (lf 129205167055019) (lf 8265042165009354391606) (lf 129205167055019) (lf 129205167055019)) (node (lf 57729259970569) (lf 9150639028225121796196) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108016365720846534) (lf 6051252716781923729434) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 5435957257) (lf 1035933476472012864) (lf 5435957257) (lf 5435957257)) (node (lf 12550824083) (lf 9371846811632964010042) (lf 12550824083) (lf 12550824083)) (node (lf 6375989323) (lf 828752500516749320) (lf 6375989323) (lf 6375989323)) (node (lf 140203907735759) (lf 7010528450110397169700) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 85231410240267290920763402) (lf 1053962166686400523) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 9372062987713613070400) (lf 35738356244535) (lf 35738356244535)) (node (lf 117112149942421) (lf 8781316788803793485836) (lf 117112149942421) (lf 117112149942421)) (node (lf 2040054) (lf 855785096081817648) (lf 2040054) (lf 2040054))) (node (node (lf 123708011454609) (lf 8043681221830785957916) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042021443) (lf 9372026965513663807564) (lf 55531042021443) (lf 55531042021443)) (node (lf 140202833862863) (lf 6493992585651732906004) (lf 140202833862863) (lf 140202833862863)) (lf 3309867)))) (node (node (node (node (lf 286739) (lf 3195211) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 9371900838335818137628) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377215173) (lf 9150621005030519259220) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709957996704) (lf 999900282278887444) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1946263557) (lf 1008906381149601846) (lf 1946263557) (lf 1946263557)) (node (lf 3154468903) (lf 9150539923744552026166) (lf 3154468903) (lf 3154468903)) (node (lf 58829979623499) (lf 6272523563778688778248) (lf 58829979623499) (lf 58829979623499)) (node (lf 13282196226605860028488) (lf 765696606027989018) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 14161191059) (lf 1008916277022687304) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 8855473085556978401338) (lf 105015777091751) (lf 105015777091751)) (node (lf 62128917192781) (lf 8781415865796572561416) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129789796432) (lf 7231889380094826070054) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 15944663597068) (lf 1117018061242564708) (lf 15944663597068) (lf 15944663597068)) (node (lf 105015911309471) (lf 8486484168583169130568) (lf 105015911309471) (lf 105015911309471)) (node (lf 8120967253) (lf 828753600296828940) (lf 8120967253) (lf 8120967253)) (node (lf 3227907) (lf 909835988728627270) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597603) (lf 3342687) (lf 1597603) (lf 1597603)) (node (lf 12282355879) (lf 8634112140179386712092) (lf 12282355879) (lf 12282355879)) (node (lf 98531217785703672605851654) (lf 8855464095949909688410) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 7453205264187376533526) (lf 1876069) (lf 1876069))) (node (node (lf 385035) (lf 900822189115768890) (lf 385035) (lf 385035)) (node (lf 1450033) (lf 8634103147273783115830) (lf 1450033) (lf 1450033)) (node (lf 8634004080183119200394) (lf 6493929528659879837704) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1071985919098699946) (lf 7453232291282698944544) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 117108525670547) (lf 1080976068271767559) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526455) (lf 8855355995265201438784) (lf 12953526455) (lf 12953526455)) (node (lf 132506252353741) (lf 8781505937789120135176) (lf 132506252353741) (lf 132506252353741)) (node (lf 64877763379250) (lf 7453376409769309945894) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 4228112411) (lf 1144050653854679160) (lf 4228112411) (lf 4228112411)) (node (lf 35738289045536) (lf 8634112164368642523208) (lf 35738289045536) (lf 35738289045536)) (node (lf 51683154018330) (lf 891813890684928012) (lf 51683154018330) (lf 51683154018330)) (node (lf 3244303) (lf 909834883848290372) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221568645) (lf 837755296490422283) (lf 13221568645) (lf 13221568645)) (node (lf 828759099600830600) (lf 8855274924974350483510) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 40136939708425) (lf 9150621011627589025888) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029942616103) (lf 8781442895090918227990) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695879) (lf 1116994971498381370) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 8486367067296275890234) (lf 1466419) (lf 1466419)) (node (lf 114912724033677) (lf 6125039683181291503624) (lf 114912724033677) (lf 114912724033677)) (node (lf 110621361578709332567834670) (lf 891800694129475616) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 2214780949) (lf 1053958870366240852) (lf 2214780949) (lf 2214780949)) (node (lf 12550824091) (lf 8634085138372831739968) (lf 12550824091) (lf 12550824091)) (node (lf 14698586323) (lf 6051198665889813790732) (lf 14698586323) (lf 14698586323)) (node (lf 16712130791) (lf 7453340383171314171946) (lf 16712130791) (lf 16712130791))) (node (node (lf 35736342749213) (lf 8264979100320919928860) (lf 35736342749213) (lf 35736342749213)) (node (lf 5033746499) (lf 9150566957436944203852) (lf 5033746499) (lf 5033746499)) (node (lf 69825364451407) (lf 6051225691885624573972) (lf 69825364451407) (lf 69825364451407)) (lf 3277089))) (node (node (node (lf 9740205138888510980100) (lf 1144000076588236828) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1053944579064422538) (lf 8855337975369133785142) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 7047028745) (lf 9372063007504822370404) (lf 7047028745) (lf 7047028745)) (node (lf 1108016365720617126) (lf 7453205266386399789082) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9731940489) (lf 1080969471201902603) (lf 9731940489) (lf 9731940489)) (node (lf 409620) (lf 8486457139288823463994) (lf 409620) (lf 409620)) (node (lf 7449862223) (lf 8781388844198808289288) (lf 7449862223) (lf 7449862223)) (node (lf 131407411994799) (lf 8781415881189735350308) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 120407194837147) (lf 1144034161180262490) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823350956087) (lf 8412634141893413404744) (lf 69823350956087) (lf 69823350956087)) (node (lf 117112082825364) (lf 6493929530858903093260) (lf 117112082825364) (lf 117112082825364)) (node (lf 2089087) (lf 7231979457584931782704) (lf 2089087) (lf 2089087))) (node (node (lf 8265006124671624773776) (lf 8633977032190565351452) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 55531042086981) (lf 8855419056655101018196) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967070879) (lf 7453223277486374420500) (lf 14967070879) (lf 14967070879)) (lf 3309873)))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 1138821) (lf 1138821)) (node (lf 827429) (lf 9150566931048665137180) (lf 827429) (lf 827429)) (node (lf 125907840311429) (lf 9371999948313946046548) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181475939) (lf 7453376399873705295892) (lf 7181475939) (lf 7181475939))) (node (node (lf 112710479126669) (lf 1026920777309929483) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468967) (lf 8486484158687564480566) (lf 7449468967) (lf 7449468967)) (node (lf 99740291179273090748661770) (lf 7453115184498247565320) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 60480320979018) (lf 909828290133966874) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 12013756563) (lf 1035937874518523976) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841255) (lf 9150666026733141884986) (lf 105015642841255) (lf 105015642841255)) (node (lf 101553901283135817486237712) (lf 7453277314084833198088) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507191877809) (lf 828759099599880230) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805813403) (lf 1080990363735162982) (lf 10805813403) (lf 10805813403)) (node (lf 140200551833775) (lf 9371927884122838220872) (lf 140200551833775) (lf 140200551833775)) (node (lf 991317) (lf 8781397853597086302220) (lf 991317) (lf 991317)) (node (lf 3326211) (lf 936859785516154954) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3342697) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 8855491083462813499420) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512067) (lf 9371981937213971415130) (lf 13490512067) (lf 13490512067)) (node (lf 57181383442468) (lf 6493992586751244533782) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 647215) (lf 981886979388424203) (lf 647215) (lf 647215)) (node (lf 7583834161) (lf 8634112154473037873206) (lf 7583834161) (lf 7583834161)) (node (lf 1679437) (lf 7453160220494521352200) (lf 1679437) (lf 1679437)) (node (lf 62129856929871) (lf 7453277327278972731424) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 116558702747794) (lf 1117004867103031372) (lf 116558702747794) (lf 116558702747794)) (node (lf 136352328261814) (lf 8412670166292385923136) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709085524113) (lf 7453376393276635529224) (lf 123709085524113) (lf 123709085524113)) (node (lf 1859795) (lf 7231916403891613597738) (lf 1859795) (lf 1859795))) (node (node (lf 6375858207) (lf 7379517370382741323804) (lf 6375858207) (lf 6375858207)) (node (lf 12953575585) (lf 8855491107652069310536) (lf 12953575585) (lf 12953575585)) (node (lf 122610245066907) (lf 1071957875780075532) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227927) (lf 999907975907491910) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074183301) (lf 954848891969896476) (lf 11074183301) (lf 11074183301)) (node (lf 101166882275464) (lf 7822284278442500816950) (lf 101166882275464) (lf 101166882275464)) (node (lf 7047028807) (lf 9150666047623862812768) (lf 7047028807) (lf 7047028807)) (node (lf 4353927053985891008550) (lf 7453340372176197894166) (lf 4353927053985891008550) (lf 4353927053985891008550))) (node (node (lf 7600842271574581133446) (lf 900825487919087680) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 417811) (lf 7822320309438543102010) (lf 417811) (lf 417811)) (node (lf 112713499443340) (lf 7231844327605877866504) (lf 112713499443340) (lf 112713499443340)) (node (lf 110621361574202983892762670) (lf 8781559994178788212768) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 270359) (lf 1117009265149542484) (lf 270359) (lf 270359)) (node (lf 105015911211163) (lf 8634103152771341254720) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728707) (lf 828743704692031500) (lf 1728707) (lf 1728707)) (node (lf 2089207) (lf 882798992432857130) (lf 2089207) (lf 2089207))) (node (node (lf 35736342732817) (lf 7379562406379015110684) (lf 35736342732817) (lf 35736342732817)) (node (lf 15235326147) (lf 8634103159368411021388) (lf 15235326147) (lf 15235326147)) (node (lf 12913288357382577569822) (lf 7453178241490100633620) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3227943))) (node (node (node (lf 900799099506311300) (lf 864791193341919286) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288686605) (lf 8043699250522946633782) (lf 3288686605) (lf 3288686605)) (node (lf 114912455598217) (lf 9150666050922397696102) (lf 114912455598217) (lf 114912455598217)) (node (lf 57731273498697) (lf 828752501724708890) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10805715081) (lf 1116998270033264704) (lf 10805715081) (lf 10805715081)) (node (lf 34638307680295) (lf 8265123232001670463546) (lf 34638307680295) (lf 34638307680295)) (node (lf 16040730831) (lf 7010510420318724866056) (lf 16040730831) (lf 16040730831)) (node (lf 140203773452463) (lf 792723701350400036) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 120409073868947) (lf 1035951066443415559) (lf 120409073868947) (lf 120409073868947)) (node (lf 96111964126363120197550110) (lf 9150503904843137646664) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14161600663) (lf 6272586616372495335436) (lf 14161600663) (lf 14161600663)) (node (lf 69826907979838) (lf 7453376415266868084784) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 2617548835) (lf 8265060165114212745244) (lf 2617548835) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 8486511196778003169364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114587295) (lf 828753600833699860) (lf 17114587295) (lf 17114587295)) (lf 3277119))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 8043735265026314502172) (lf 12013838499) (lf 12013838499)) (node (lf 125907571876035) (lf 8486529211176512684116) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332689952801) (lf 8781415872393642328084) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 614411) (lf 918834388870463542) (lf 614411) (lf 614411)) (node (lf 2818867212) (lf 9150503894947532996662) (lf 2818867212) (lf 2818867212)) (node (lf 114362699792520) (lf 9372063014101892137072) (lf 114362699792520) (lf 114362699792520)) (node (lf 62129454227529) (lf 7453232287984164061210) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14027202705) (lf 918844280247222283) (lf 14027202705) (lf 14027202705)) (node (lf 279253416822489110) (lf 8412724206189379584058) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 16040714439) (lf 8781397851398063046664) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762097385646) (lf 936849888569327652) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1286173) (lf 1117015862219309152) (lf 1286173) (lf 1286173)) (node (lf 140200686117051) (lf 8486457146985404858440) (lf 140200686117051) (lf 140200686117051)) (node (lf 135254830104774) (lf 7453205258689818394636) (lf 135254830104774) (lf 135254830104774)) (node (lf 140204243271902) (lf 8781560002974881234992) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 1335431) (lf 3178841) (lf 1335431) (lf 1335431)) (node (lf 10846928735012479320070) (lf 9150593952646429409308) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412670170696942895236) (lf 8486511200076538052698) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789603) (lf 6272586621870053474326) (lf 15369789603) (lf 15369789603))) (node (node (lf 918820095555379338) (lf 1080963973643681803) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16040468655) (lf 8412724203990356328502) (lf 16040468655) (lf 16040468655)) (node (lf 129206509478091) (lf 828743704423596040) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411962027) (lf 882790196339834906) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1946329107) (lf 1117002666804314119) (lf 1946329107) (lf 1946329107)) (node (lf 135801968320663) (lf 8265042170506912530496) (lf 135801968320663) (lf 135801968320663)) (node (lf 132505178595533) (lf 909828288926007304) (lf 132505178595533) (lf 132505178595533)) (node (lf 16174940336) (lf 891813892429758502) (lf 16174940336) (lf 16174940336))) (node (node (lf 10537312397) (lf 1080992562489983082) (lf 10537312397) (lf 10537312397)) (node (lf 9371810785588751483038) (lf 9150593976835685220424) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1549304248956256328) (lf 765688909446594572) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 3326217) (lf 114361558171728) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3342703) (lf 4630618117) (lf 4630618117)) (node (lf 12416589991) (lf 7379535399074901999670) (lf 12416589991) (lf 12416589991)) (node (lf 15503777987) (lf 9372063002007264231514) (lf 15503777987) (lf 15503777987)) (node (lf 15369781412) (lf 6494019608349008805910) (lf 15369781412) (lf 15369781412))) (node (node (lf 1433745) (lf 1035930175722176523) (lf 1433745) (lf 1433745)) (node (lf 16174686383) (lf 9150639002936354357302) (lf 16174686383) (lf 16174686383)) (node (lf 43985633099844) (lf 6125012661583527231496) (lf 43985633099844) (lf 43985633099844)) (node (lf 69826572574799) (lf 909828290536620064) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3691175955) (lf 1026937269984591879) (lf 3691175955) (lf 3691175955)) (node (lf 34088820293658) (lf 9371900858127027437632) (lf 34088820293658) (lf 34088820293658)) (node (lf 8855378520966094717072) (lf 7674755336560062316552) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8523817079) (lf 891813892698193962) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671579287) (lf 8412535038512355262492) (lf 10671579287) (lf 10671579287)) (node (lf 12953526433) (lf 9372062992111659581512) (lf 12953526433) (lf 12953526433)) (node (lf 120410617757850) (lf 8781541968785162420236) (lf 120410617757850) (lf 120410617757850)) (lf 3195163))) (node (node (node (lf 319495) (lf 1035913683047514123) (lf 319495) (lf 319495)) (node (lf 7181131819) (lf 7527172402059630149686) (lf 7181131819) (lf 7181131819)) (node (lf 44535120437257) (lf 9150621013826612281444) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805726941351) (lf 8191264178321450680342) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5435957261) (lf 1008911878707740736) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 8633977048683239768122) (lf 12282388643) (lf 12282388643)) (node (lf 6376005711) (lf 6125057697579801018376) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735783) (lf 7453232293481722200100) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 270345) (lf 1026940568519524363) (lf 270345) (lf 270345)) (node (lf 1581213) (lf 9371981922920320254016) (lf 1581213) (lf 1581213)) (node (lf 5704933397) (lf 7674512144379207122956) (lf 5704933397) (lf 5704933397)) (node (lf 2039929) (lf 8191264189316566958122) (lf 2039929) (lf 2039929))) (node (node (lf 123708011454623) (lf 9150449837458353291292) (lf 123708011454623) (lf 123708011454623)) (node (lf 1613893) (lf 9150621000632472748108) (lf 1613893) (lf 1613893)) (node (lf 15101321423) (lf 7453205263087864905748) (lf 15101321423) (lf 15101321423)) (lf 3195179)))) (node (node (node (node (lf 155659) (lf 3260743) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 8634031075386093895708) (lf 15235080355) (lf 15235080355)) (node (lf 117111747322053) (lf 9371972926716181774420) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101313232) (lf 891813891221798932) (lf 15101313232) (lf 15101313232))) (node (node (lf 1663115) (lf 981884780365135883) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 8486457137089800208438) (lf 3288719399) (lf 3288719399)) (node (lf 58829174317131) (lf 5903588682303826657288) (lf 58829174317131) (lf 58829174317131)) (node (lf 13282160193960349040712) (lf 7305676349792728727578) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10134659219) (lf 981894679258415176) (lf 10134659219) (lf 10134659219)) (node (lf 531458844581478422) (lf 8486529196882861523002) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 62127843434573) (lf 7305676339897124077576) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913457) (lf 7453367401470543560740) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 18143888187405) (lf 1080989263955099748) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117039) (lf 9371900862525073948744) (lf 140200686117039) (lf 140200686117039)) (node (lf 135254830006422) (lf 7453223273088327909388) (lf 135254830006422) (lf 135254830006422)) (node (lf 1148553160883421374) (lf 104465953521726) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1597579) (lf 3244383) (lf 1597579) (lf 1597579)) (node (lf 11745419427) (lf 8855464061865049227292) (lf 11745419427) (lf 11745419427)) (node (lf 56629748359235) (lf 9371954915616207143002) (lf 56629748359235) (lf 56629748359235)) (node (lf 15772442819) (lf 6272613643467817746454) (lf 15772442819) (lf 15772442819))) (node (node (lf 385041) (lf 1144014369366392843) (lf 385041) (lf 385041)) (node (lf 12819226791) (lf 9150593966940080570422) (lf 12819226791) (lf 12819226791)) (node (lf 129207314800843) (lf 6051207670890045292552) (lf 129207314800843) (lf 129207314800843)) (node (lf 130857656139946) (lf 7231862355198526914592) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 696341) (lf 1144024264971190283) (lf 696341) (lf 696341)) (node (lf 9076626847213796245654) (lf 9150485886046581620800) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709085556937) (lf 1071957875511640072) (lf 123709085556937) (lf 123709085556937)) (node (lf 811091) (lf 101166210678822) (lf 811091) (lf 811091))) (node (node (lf 4228128799) (lf 1117024658043895920) (lf 4228128799) (lf 4228128799)) (node (lf 35738356162593) (lf 8855464086054305038408) (lf 35738356162593) (lf 35738356162593)) (node (lf 50033349713947) (lf 792710507210866700) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326221) (lf 7674755366246876266558) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9463472261) (lf 100064886702087) (lf 9463472261) (lf 9463472261)) (node (lf 11879620745) (lf 8412553067204515938358) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453701) (lf 9150612004428334268512) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 828759098526138390) (lf 1892455) (lf 1892455))) (node (node (lf 1695883) (lf 1080966174479351866) (lf 1695883) (lf 1695883)) (node (lf 16174686353) (lf 7379562422871689527354) (lf 16174686353) (lf 16174686353)) (node (lf 114912724082885) (lf 7305604282303086018568) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438324303) (lf 7453367399271520305184) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12282159251) (lf 1035944469373550603) (lf 12282159251) (lf 12282159251)) (node (lf 12819325099) (lf 9150566950839874437184) (lf 12819325099) (lf 12819325099)) (node (lf 1728595) (lf 5534689831825006821388) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 101166479114282) (lf 8523800631) (lf 8523800631))) (node (node (lf 14966579351) (lf 9150404801462079504412) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 8855392030659290234956) (lf 1597507) (lf 1597507)) (node (lf 69825498701915) (lf 6272568606372032331796) (lf 69825498701915) (lf 69825498701915)) (lf 3326235))) (node (node (node (lf 1368199) (lf 1116978478555529244) (lf 1368199) (lf 1368199)) (node (lf 129205167022243) (lf 8412616117599299239990) (lf 129205167022243) (lf 129205167022243)) (node (lf 7047094345) (lf 9371999957110039068772) (lf 7047094345) (lf 7047094345)) (node (lf 1108016365720846502) (lf 6272613645666841002010) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 3288604689) (lf 1035933476740448320) (lf 3288604689) (lf 3288604689)) (node (lf 837769598262853778) (lf 9150503897146556252218) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7449731147) (lf 7305649318299359805448) (lf 7449731147) (lf 7449731147)) (node (lf 140203907735727) (lf 7305676355290286866468) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 85232590831888008332066826) (lf 1053962168901124186) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244527) (lf 7822338331533634011208) (lf 35738356244527) (lf 35738356244527)) (node (lf 14295908548) (lf 5682272791614206427148) (lf 14295908548) (lf 14295908548)) (node (lf 16712122552) (lf 909828291610361904) (lf 16712122552) (lf 16712122552))) (node (node (lf 864779649745649808) (lf 8265042150715703230492) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 46734412161093) (lf 9372062994310682837068) (lf 46734412161093) (lf 46734412161093)) (node (lf 140202833862815) (lf 828752501322055700) (lf 140202833862815) (lf 140202833862815)) (lf 3178801)))) (node (node (node (node (lf 548899) (lf 3244363) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 8265123215508996046876) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 9371981933915436531796) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101198496) (lf 101165002719252) (lf 15101198496) (lf 15101198496))) (node (node (lf 5167620109) (lf 1008906378532012043) (lf 5167620109) (lf 5167620109)) (node (lf 4228243499) (lf 9371900852629469298742) (lf 4228243499) (lf 4228243499)) (node (lf 58829979639883) (lf 6493884492663606050824) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 8781415875692177211418) (lf 1925227) (lf 1925227))) (node (node (lf 10403111059) (lf 1026930675263766600) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 9150620990736868098106) (lf 105015777091735) (lf 105015777091735)) (node (lf 53331750395921) (lf 828759097586614280) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129789796400) (lf 7305676356389798494246) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 17594132365324) (lf 1144039658134208523) (lf 17594132365324) (lf 17594132365324)) (node (lf 140200551866551) (lf 8634058121173113978952) (lf 140200551866551) (lf 140200551866551)) (node (lf 794709) (lf 7305658327697637818380) (lf 794709) (lf 794709)) (node (lf 3252619) (lf 936857586492899398) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 8855473069064303984668) (lf 15503581351) (lf 15503581351)) (node (lf 12027736542807803314182) (lf 9150612001129799385178) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 57731139264549) (lf 720658410730946582) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 647179) (lf 900822189384204346) (lf 647179) (lf 647179)) (node (lf 4362477615) (lf 8855464076158700388406) (lf 4362477615) (lf 4362477615)) (node (lf 8634058124478226456714) (lf 828744803935240200) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1957999) (lf 7231889376796291186720) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670533) (lf 1080976068271767563) (lf 117108525670533) (lf 117108525670533)) (node (lf 136902151184567) (lf 9150503900445091135552) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709085556881) (lf 7305793433487435923464) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023651) (lf 8781559997477323096102) (lf 2023651) (lf 2023651))) (node (node (lf 6375596059) (lf 1144050654123114616) (lf 6375596059) (lf 6375596059)) (node (lf 4362469408) (lf 8855473093253559795784) (lf 4362469408) (lf 4362469408)) (node (lf 50033282596890) (lf 909828289194442764) (lf 50033282596890) (lf 50033282596890)) (node (lf 3260687) (lf 999906876395864132) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10000375941) (lf 864776899690758172) (lf 10000375941) (lf 10000375941)) (node (lf 101166882275492) (lf 9150422830154240180278) (lf 101166882275492) (lf 101166882275492)) (node (lf 5436416071) (lf 9371981940512506298464) (lf 5436416071) (lf 5436416071)) (node (lf 57731273252903) (lf 855785094336987158) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1433759) (lf 1144016568389681163) (lf 1433759) (lf 1433759)) (node (lf 450611) (lf 8633941019886220738618) (lf 450611) (lf 450611)) (node (lf 114362968260804) (lf 6272613635771236352008) (lf 114362968260804) (lf 114362968260804)) (node (lf 110620845065368920025317422) (lf 7674755349754201849888) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1543675913) (lf 1080980467862077524) (lf 1543675913) (lf 1543675913)) (node (lf 12550758555) (lf 9150593972437638709312) (lf 12550758555) (lf 12550758555)) (node (lf 14295916739) (lf 6124985642184786214924) (lf 14295916739) (lf 14295916739)) (node (lf 2040055) (lf 8781505956480817807402) (lf 2040055) (lf 2040055))) (node (node (lf 2214830097) (lf 8633913981795782049820) (lf 2214830097) (lf 2214830097)) (node (lf 13356277955) (lf 8412724216084984234060) (lf 13356277955) (lf 13356277955)) (node (lf 12913153249393756454942) (lf 6272586620770541846548) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3326241))) (node (node (node (lf 9731907717) (lf 837769590141796363) (lf 9731907717) (lf 9731907717)) (node (lf 1053944578863022218) (lf 9150485880549023481910) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912455614661) (lf 8855491124144743727206) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870067985174806694) (lf 720660609754202138) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805715085) (lf 1080969473014235200) (lf 10805715085) (lf 10805715085)) (node (lf 3355738132) (lf 8855392020763685584954) (lf 3355738132) (lf 3355738132)) (node (lf 14027448523) (lf 6272640657369000624136) (lf 14027448523) (lf 14027448523)) (node (lf 140203773485263) (lf 828759099465662500) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 120407060603027) (lf 1144034161448697946) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956079) (lf 8486421118188385828936) (lf 69823350956079) (lf 69823350956079)) (node (lf 14295793812) (lf 7453160222693544607756) (lf 14295793812) (lf 14295793812)) (node (lf 69826438225983) (lf 7453340386469849055280) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1008911880453079184) (lf 8855337961075482624028) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 46734412128261) (lf 9150566961834990714964) (lf 46734412128261) (lf 46734412128261)) (node (lf 140202699612367) (lf 7674584206371291693076) (lf 140202699612367) (lf 140202699612367)) (lf 3326257)))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (node (lf 15369281699) (lf 8412724189696705167388) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182341) (lf 9150666041026793046100) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181492323) (lf 7674755343157132083220) (lf 7181492323) (lf 7181492323))) (node (node (lf 112710479093893) (lf 1026920779927552054) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449600047) (lf 8634058111277509328950) (lf 7449600047) (lf 7449600047)) (node (lf 99740291233317385855918090) (lf 8190984947447971807240) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 60480320978986) (lf 936849887898239002) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 14161240211) (lf 1035937874786959432) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 9372026955618059157562) (lf 105015642841239) (lf 105015642841239)) (node (lf 101553901350691461298454544) (lf 8191147077034557440008) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175186128) (lf 7453277330577507614758) (lf 16175186128) (lf 16175186128))) (node (node (lf 10537361557) (lf 1117019160485757030) (lf 10537361557) (lf 10537361557)) (node (lf 140200551833759) (lf 8412724213885960978504) (lf 140200551833759) (lf 140200551833759)) (node (lf 8120967241) (lf 828755799320117260) (lf 8120967241) (lf 8120967241)) (node (lf 3178761) (lf 999910180299456586) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3244399) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 9150638988642703196188) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007083520195) (lf 8855491117547673960538) (lf 127007083520195) (lf 127007083520195)) (node (lf 55531914428452) (lf 7010501420816051503126) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 81605370723245044590002182) (lf 981886982677020730) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7583703057) (lf 8855473083357955145782) (lf 7583703057) (lf 7583703057)) (node (lf 44535388921925) (lf 8191029983444245594120) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929839) (lf 7674638256163890004000) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 116558232961156) (lf 981901276328181844) (lf 116558232961156) (lf 116558232961156)) (node (lf 1531963) (lf 8486457142587358347328) (lf 1531963) (lf 1531963)) (node (lf 132505178546321) (lf 7674737322161552801800) (lf 132505178546321) (lf 132505178546321)) (node (lf 1859763) (lf 7453277332776530870314) (lf 1859763) (lf 1859763))) (node (node (lf 10805829787) (lf 7527091322972686172188) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389105) (lf 9150639012831959007304) (lf 106115691389105) (lf 106115691389105)) (node (lf 122610245001371) (lf 7231979437793722482700) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277079) (lf 936859780147445834) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221666949) (lf 954848892238331932) (lf 13221666949) (lf 13221666949)) (node (lf 101166882259080) (lf 8265006136212335362102) (lf 101166882259080) (lf 101166882259080)) (node (lf 4899528713) (lf 9372026976508780085344) (lf 4899528713) (lf 4899528713)) (node (lf 131407143526599) (lf 7453367393773962166294) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187857) (lf 918839886428602432) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 8043681238323460374586) (lf 3959873587) (lf 3959873587)) (node (lf 114362968211596) (lf 7305631303900850290696) (lf 114362968211596) (lf 114362968211596)) (node (lf 132507192090855) (lf 936836690403262496) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 188425) (lf 1144030862645379156) (lf 188425) (lf 188425)) (node (lf 102816351084699) (lf 8855464081656258527296) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728659) (lf 7010429357724455305228) (lf 1728659) (lf 1728659)) (node (lf 17114783927) (lf 7453376411968333201450) (lf 17114783927) (lf 17114783927))) (node (node (lf 53330676293661) (lf 7822284264148849655836) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624729795) (lf 8855464088253328293964) (lf 13624729795) (lf 13624729795)) (node (lf 15101321435) (lf 8781343814799604269076) (lf 15101321435) (lf 15101321435)) (lf 3260711))) (node (node (node (lf 1138699) (lf 900819985864507399) (lf 1138699) (lf 1138699)) (node (lf 2885984269) (lf 8265060179407863906358) (lf 2885984269) (lf 2885984269)) (node (lf 114362699792580) (lf 9372026979807314968678) (lf 114362699792580) (lf 114362699792580)) (node (lf 66528037642343) (lf 7453223280784909303834) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11879456905) (lf 1144019867529101376) (lf 11879456905) (lf 11879456905)) (node (lf 34638307680279) (lf 8412697184591615311930) (lf 34638307680279) (lf 34638307680279)) (node (lf 13893198023) (lf 7231871349203642138632) (lf 13893198023) (lf 13893198023)) (node (lf 9372026984762366017742) (lf 8781442902787499622436) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 6862900449933387776138) (lf 1035951068658057312) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96114251527134608856825886) (lf 9371864833728054919240) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 16577716423) (lf 828747003226963980) (lf 16577716423) (lf 16577716423)) (node (lf 69826371108926) (lf 8781541988576371720240) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 2885984291) (lf 8412634117704157593628) (lf 2885984291) (lf 2885984291)) (node (lf 97926681115941660810297348) (lf 8634085149367948017748) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9371954918371161129118) (lf 7453232284685629177876) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3309887))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 8265096193911231774748) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289283) (lf 8634103163766457532500) (lf 117111747289283) (lf 117111747289283)) (node (lf 6510223393) (lf 828759098391920660) (lf 6510223393) (lf 6510223393))) (node (node (lf 1155211) (lf 954863182198259719) (lf 1155211) (lf 1155211)) (node (lf 3221520396) (lf 8043735279319965663286) (lf 3221520396) (lf 3221520396)) (node (lf 114362699776136) (lf 5460866824533992112136) (lf 114362699776136) (lf 114362699776136)) (node (lf 66527500738633) (lf 828755800259641370) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1204243) (lf 918844284475113544) (lf 1204243) (lf 1204243)) (node (lf 531458844581576742) (lf 8486511182484352008250) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 16040845519) (lf 6494019600652427411464) (lf 16040845519) (lf 16040845519)) (node (lf 9372022478413690945710) (lf 101166076461092) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 18143888236565) (lf 1144037459715145824) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691372719) (lf 8634031099575349706824) (lf 106115691372719) (lf 106115691372719)) (node (lf 122059885166742) (lf 720652913172807692) (lf 122059885166742) (lf 122059885166742)) (node (lf 140204243271870) (lf 1071953475720249392) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1597575) (lf 3277145) (lf 1597575) (lf 1597575)) (node (lf 10847144907794593103878) (lf 9371954881531346681884) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670172895966150788) (lf 8634085152666482901082) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772475619) (lf 7453178242589612261398) (lf 15772475619) (lf 15772475619))) (node (node (lf 918820095354028164) (lf 1080963975456096310) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11745452199) (lf 8486511180285328752694) (lf 11745452199) (lf 11745452199)) (node (lf 120410282221763) (lf 7453151213295266594824) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411765419) (lf 7453376403172240179226) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 237589) (lf 1117002667811340360) (lf 237589) (lf 237589)) (node (lf 7010591510958326464662) (lf 8412616123096857378880) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709085573321) (lf 936849886690279432) (lf 123709085573321) (lf 123709085573321)) (node (lf 974947) (lf 909828290939273254) (lf 974947) (lf 974947))) (node (node (lf 720662262378037388) (lf 1080992562758418538) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9371810785588483047582) (lf 9371954905720602493000) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1794139) (lf 8781415867995595816972) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 1071971072872398928) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (node (lf 11879637129) (lf 7822257256844736544822) (lf 11879637129) (lf 11879637129)) (node (lf 15503843527) (lf 8486529217773582450784) (lf 15503843527) (lf 15503843527)) (node (lf 125909249589412) (lf 7010528442413815775254) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1695889) (lf 1035930178205564986) (lf 1695889) (lf 1695889)) (node (lf 132504104607919) (lf 9150666024534118629430) (lf 132504104607919) (lf 132504104607919)) (node (lf 43985633099788) (lf 6272586614173472079880) (lf 43985633099788) (lf 43985633099788)) (node (lf 69826572574767) (lf 101165808025632) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10256632915856606773254) (lf 1026937269984591883) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34088820228122) (lf 8265123235300205346880) (lf 34088820228122) (lf 34088820228122)) (node (lf 8855446076609906966672) (lf 8191264170624869285896) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8121147495) (lf 909828291207708714) (lf 8121147495) (lf 8121147495))) (node (node (lf 12819095707) (lf 8486322014807327686684) (lf 12819095707) (lf 12819095707)) (node (lf 12953460897) (lf 8412670172889455689804) (lf 12953460897) (lf 12953460897)) (node (lf 999919527894007962) (lf 909804097522712588) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244315))) (node (node (node (lf 581639) (lf 1035913685531148316) (lf 581639) (lf 581639)) (node (lf 90068884532267569981440010) (lf 7822320307239519846454) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7047028805) (lf 9371981942711529554020) (lf 7047028805) (lf 7047028805)) (node (lf 131407143297191) (lf 909809595080851478) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214731785) (lf 1026926274868150283) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 8855337977568157040698) (lf 12282388627) (lf 12282388627)) (node (lf 7449747535) (lf 6272631650169745866760) (lf 7449747535) (lf 7449747535)) (node (lf 132507192058063) (lf 6494019616045590200356) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1269787) (lf 1026940571136852058) (lf 1269787) (lf 1269787)) (node (lf 12886425756) (lf 9150639008433912496192) (lf 12886425756) (lf 12886425756)) (node (lf 5704818709) (lf 8191020978444014092300) (lf 5704818709) (lf 5704818709)) (node (lf 8121147497) (lf 909820590197129258) (lf 8121147497) (lf 8121147497))) (node (node (lf 123705863938193) (lf 9371810766343270563868) (lf 123705863938193) (lf 123705863938193)) (node (lf 46734412128323) (lf 9150639015030982262860) (lf 46734412128323) (lf 46734412128323)) (node (lf 17114603743) (lf 8781370836397368541204) (lf 17114603743) (lf 17114603743)) (lf 3244331)))) (node (node (node (node (lf 286731) (lf 3293511) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 8855392004271011168284) (lf 12013887651) (lf 12013887651)) (node (lf 125907840344261) (lf 8634112170965712289876) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101313184) (lf 909828289731313684) (lf 15101313184) (lf 15101313184))) (node (node (lf 1155085) (lf 981884783653765174) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 8634031089679745056822) (lf 4228259887) (lf 4228259887)) (node (lf 50032947060803) (lf 6051162634893771505672) (lf 50032947060803) (lf 50032947060803)) (node (lf 13282196222757368004680) (lf 7453250302382673575962) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10403094675) (lf 1008916274136809479) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091763) (lf 8855464078357723643962) (lf 105015777091763) (lf 105015777091763)) (node (lf 53331750395977) (lf 7453250292487068925960) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856716849) (lf 8191264186018032074788) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 17594132414484) (lf 1080989262411497483) (lf 17594132414484) (lf 17594132414484)) (node (lf 140200686117023) (lf 8265123239698251857992) (lf 140200686117023) (lf 140200686117023)) (node (lf 1108007568218308758) (lf 738667311682322444) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3187075) (lf 936856486981271620) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3277151) (lf 1335443) (lf 1335443)) (node (lf 12282290339) (lf 9150611967044938924060) (lf 12282290339) (lf 12282290339)) (node (lf 56630151012419) (lf 8486529214475047567450) (lf 56630151012419) (lf 56630151012419)) (node (lf 15772442787) (lf 6493974572352735019030) (lf 15772442787) (lf 15772442787))) (node (node (lf 647185) (lf 864793387331960843) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 9371954895824997842998) (lf 16040452263) (lf 16040452263)) (node (lf 129207314768067) (lf 6124994647185017716744) (lf 129207314768067) (lf 129207314768067)) (node (lf 130857655943338) (lf 7453223284083444187168) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1946329093) (lf 1144024265844047944) (lf 1946329093) (lf 1946329093)) (node (lf 9076653869361651826838) (lf 9371846814931498893376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132505178579145) (lf 7305766411889671651336) (lf 132505178579145) (lf 132505178579145)) (node (lf 811059) (lf 1071957877524906022) (lf 811059) (lf 811059))) (node (node (lf 6375612447) (lf 1117024658312331376) (lf 6375612447) (lf 6375612447)) (node (lf 4362584112) (lf 9150611991234194735176) (lf 4362584112) (lf 4362584112)) (node (lf 51683154083914) (lf 8781442889593360089100) (lf 51683154083914) (lf 51683154083914)) (node (lf 3162383) (lf 8781560010671462629438) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000343173) (lf 131950724382727) (lf 10000343173) (lf 10000343173)) (node (lf 12416491657) (lf 8486340043499488362550) (lf 12416491657) (lf 12416491657)) (node (lf 4899528773) (lf 9371972933313251541088) (lf 4899528773) (lf 4899528773)) (node (lf 65428391796839) (lf 7231916392896497319958) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 1302663) (lf 1116994970222804999) (lf 1302663) (lf 1302663)) (node (lf 132504104607889) (lf 7822284280641524072506) (lf 132504104607889) (lf 132504104607889)) (node (lf 114912724082829) (lf 7453178234893030866952) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438291535) (lf 882793494874718240) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12282224791) (lf 1035944471856726100) (lf 12282224791) (lf 12282224791)) (node (lf 12819325083) (lf 8412724209487914467392) (lf 12819325083) (lf 12819325083)) (node (lf 6107603027) (lf 5682263784414951669772) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 1071957877793341482) (lf 7986798647) (lf 7986798647))) (node (node (lf 14966841503) (lf 9371765730346996776988) (lf 14966841503) (lf 14966841503)) (node (lf 4765294659) (lf 9150539935839179931724) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701903) (lf 828744804740546580) (lf 69825498701903) (lf 69825498701903)) (lf 3178785))) (node (node (node (lf 1630343) (lf 1116978477548142603) (lf 1630343) (lf 1630343)) (node (lf 837765199679471754) (lf 8486403093894271664182) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436416009) (lf 9150666049822886068324) (lf 5436416009) (lf 5436416009)) (node (lf 1071983720075411622) (lf 6493974574551758274586) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5436088337) (lf 1053947875249963072) (lf 5436088337) (lf 5436088337)) (node (lf 3422855189) (lf 8265096210403906191418) (lf 3422855189) (lf 3422855189)) (node (lf 6375989319) (lf 7453223270889304653832) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485287) (lf 7453250307880231714852) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 85232590957989897477251082) (lf 1080983766665396314) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356244511) (lf 8043699260418551283784) (lf 35738356244511) (lf 35738356244511)) (node (lf 14295908500) (lf 6051207673089068548108) (lf 14295908500) (lf 14295908500)) (node (lf 16712122552) (lf 101166881767472) (lf 16712122552) (lf 16712122552))) (node (node (lf 1008894837821505680) (lf 8412616103305648078876) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 55530505183301) (lf 8412697198885266473044) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967070927) (lf 7231862348601457147924) (lf 14967070927) (lf 14967070927)) (lf 3211569)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303139) (lf 8412697168098940895260) (lf 303139) (lf 303139)) (node (lf 125907571875973) (lf 8855491114249139077204) (lf 125907571875973) (lf 125907571875973)) (node (lf 1859683) (lf 1071957876316946452) (lf 1859683) (lf 1859683))) (node (node (lf 81000833945388945089052676) (lf 1008906381418037302) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 8265123229802647207990) (lf 7449468971) (lf 7449468971)) (node (lf 58829979607107) (lf 828739306377019400) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076604459) (lf 7453277323980437848090) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013723795) (lf 1026930672914726923) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 9371981919621785370682) (lf 101717107859607) (lf 101717107859607)) (node (lf 62128917192777) (lf 7231916385199915925512) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129789599792) (lf 7453250308979743342630) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 88521223397525) (lf 1053968765970890854) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200551866543) (lf 8855419050058031251528) (lf 140200551866543) (lf 140200551866543)) (node (lf 8120868937) (lf 7453232280287582666764) (lf 8120868937) (lf 8120868937)) (node (lf 3260675) (lf 108864000032838) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3228009) (lf 1089541) (lf 1089541)) (node (lf 15503646887) (lf 9150620974244193681436) (lf 15503646887) (lf 15503646887)) (node (lf 12027736546106405347334) (lf 9371972930014716657754) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 57731139018789) (lf 8781370837496880168982) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 385055) (lf 954865381221548043) (lf 385055) (lf 385055)) (node (lf 62126769446959) (lf 9150611981338590085174) (lf 62126769446959) (lf 62126769446959)) (node (lf 8634058123378647646346) (lf 7231799291609604079624) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856929895) (lf 7453250305681208459296) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 85771907383428) (lf 1080976070084001868) (lf 85771907383428) (lf 85771907383428)) (node (lf 16711622839) (lf 8043735284817523802176) (lf 16711622839) (lf 16711622839)) (node (lf 132505178579089) (lf 7453367386077380771848) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023635) (lf 828759099868315690) (lf 2023635) (lf 2023635))) (node (node (lf 4228112407) (lf 6863008536317934354460) (lf 4228112407) (lf 4228112407)) (node (lf 12953575609) (lf 9150620998433449492552) (lf 12953575609) (lf 12953575609)) (node (lf 423388398255423514) (lf 936849886958714892) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3293455) (lf 8781560015069509140550) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074117765) (lf 900805696709787676) (lf 11074117765) (lf 11074117765)) (node (lf 96768164659336) (lf 9371783759039157452854) (lf 96768164659336) (lf 96768164659336)) (node (lf 57729796874311) (lf 9150639026026098540640) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029808136231) (lf 909828289865531414) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695903) (lf 1144016569262653498) (lf 1695903) (lf 1695903)) (node (lf 483379) (lf 9150449853951027707962) (lf 483379) (lf 483379)) (node (lf 936861435992506508) (lf 6493974564656153624584) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 110621361578709332567638062) (lf 8191264183819008819232) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 188437) (lf 1080980468130512980) (lf 188437) (lf 188437)) (node (lf 105015911276715) (lf 9371954901322555981888) (lf 105015911276715) (lf 105015911276715)) (node (lf 14295916691) (lf 6272559594774731063308) (lf 14295916691) (lf 14295916691)) (node (lf 16712130743) (lf 7305793452179133595690) (lf 16712130743) (lf 16712130743))) (node (node (lf 4362346525) (lf 9150422815860589019164) (lf 4362346525) (lf 4362346525)) (node (lf 13624713411) (lf 9150593979034708475980) (lf 13624713411) (lf 13624713411)) (node (lf 105785658228184424664121374) (lf 6493947549655459119124) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3162407))) (node (node (node (lf 13490004101) (lf 837769595577647158) (lf 13490004101) (lf 13490004101)) (node (lf 8633913991695749628042) (lf 9371846809433940754486) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 110514274869385) (lf 9150639029324633423974) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129454243941) (lf 6272631660065350516762) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11879456909) (lf 1116998269764829248) (lf 11879456909) (lf 11879456909)) (node (lf 294932) (lf 9150539925943575281722) (lf 294932) (lf 294932)) (node (lf 14027448519) (lf 6494001586253917896712) (lf 14027448519) (lf 14027448519)) (node (lf 140203773485231) (lf 7010555471708161441828) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 120409073885339) (lf 1026943867054456843) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823350956063) (lf 8633995070778330677320) (lf 69823350956063) (lf 69823350956063)) (node (lf 14967005383) (lf 5903651734897633214476) (lf 14967005383) (lf 14967005383)) (node (lf 69826908110942) (lf 8781505959779352690736) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 1008911880453062800) (lf 9150485866255372320796) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 55531042021381) (lf 9371927890719907987540) (lf 55531042021381) (lf 55531042021381)) (node (lf 140202699612319) (lf 8191093040436098662420) (lf 140202699612319) (lf 140202699612319)) (lf 3211583)))) (node (node (node (node (lf 1335429) (lf 3260753) (lf 1335429) (lf 1335429)) (node (lf 15369281669) (lf 8486511165991677591580) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172896167502018) (lf 9372026969911710318676) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504023779) (lf 8191264177221939052564) (lf 15504023779) (lf 15504023779))) (node (node (lf 702640716170477700) (lf 1035927979182309430) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11879702699) (lf 8855419040162426601526) (lf 11879702699) (lf 11879702699)) (node (lf 99740291233317385788735498) (lf 8781280757807751200776) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 60480320782378) (lf 101165405372442) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 7748434236364146507923) (lf 1053952273296474184) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 9372062984415078187066) (lf 100617327796375) (lf 100617327796375)) (node (lf 101553901350691461164236816) (lf 8781442887394336833544) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175186096) (lf 8781442903887011250214) (lf 16175186096) (lf 16175186096))) (node (node (lf 88521223348365) (lf 1117019159478976523) (lf 88521223348365) (lf 88521223348365)) (node (lf 7084410014100092207262) (lf 8486511190180933402696) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 794697) (lf 7010528436916257636364) (lf 794697) (lf 794697)) (node (lf 3211529) (lf 111063023288394) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3260783) (lf 4630585349) (lf 4630585349)) (node (lf 11879637157) (lf 9150666010240467468316) (lf 11879637157) (lf 11879637157)) (node (lf 13893181639) (lf 9150639022727563657306) (lf 13893181639) (lf 13893181639)) (node (lf 57181383196708) (lf 7453223278585886048278) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 1187979) (lf 1008908580441292858) (lf 1187979) (lf 1187979)) (node (lf 62126769446929) (lf 9150620988537844842550) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535388921869) (lf 675614717875765256) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826572574823) (lf 792721502327144480) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 954848892909928580) (lf 1008922871206674439) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576050203) (lf 8634031095177303195712) (lf 34638576050203) (lf 34638576050203)) (node (lf 132506252353681) (lf 8191246156226359771144) (lf 132506252353681) (lf 132506252353681)) (node (lf 1728691) (lf 792726999885283370) (lf 1728691) (lf 1728691))) (node (node (lf 10805829783) (lf 7822239228152575868956) (lf 10805829783) (lf 10805829783)) (node (lf 106115691389089) (lf 9371999941716876279880) (lf 106115691389089) (lf 106115691389089)) (node (lf 122060489244874) (lf 7453340366678639755276) (lf 122060489244874) (lf 122060489244874)) (node (lf 3293463) (lf 8781650089261079969866) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221798021) (lf 981870490002604060) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 8412580088802280210486) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 9372063005305799114848) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143526567) (lf 7453376400973216923670) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1140957193) (lf 954868683179196480) (lf 1140957193) (lf 1140957193)) (node (lf 3959840803) (lf 8265042167208377647162) (lf 3959840803) (lf 3959840803)) (node (lf 1695823) (lf 7453205256490795139080) (lf 1695823) (lf 1695823)) (node (lf 140203907735787) (lf 8781587015776552484896) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2214764553) (lf 1144030862041055243) (lf 2214764553) (lf 2214764553)) (node (lf 855786745484361882) (lf 9150611986836148224064) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14698569923) (lf 7231790286609372577804) (lf 14698569923) (lf 14698569923)) (node (lf 2023655) (lf 7674737340853250474026) (lf 2023655) (lf 2023655))) (node (node (lf 6510092321) (lf 8265006121918684200988) (lf 6510092321) (lf 6510092321)) (node (lf 15235342531) (lf 9150611993433217990732) (lf 15235342531) (lf 15235342531)) (node (lf 123710025195727) (lf 6051252713483388846100) (lf 123710025195727) (lf 123710025195727)) (lf 3309863))) (node (node (node (lf 106507) (lf 900819990092513334) (lf 106507) (lf 106507)) (node (lf 3288637453) (lf 8412634131997808754742) (lf 3288637453) (lf 3288637453)) (node (lf 936859236700815496) (lf 9372063008604333998182) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129454243913) (lf 738675008263716890) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14026940553) (lf 1144019866924613643) (lf 14026940553) (lf 14026940553)) (node (lf 34638307581975) (lf 8486484160886587736122) (lf 34638307581975) (lf 34638307581975)) (node (lf 14966972619) (lf 7305658325498614562824) (lf 14966972619) (lf 14966972619)) (node (lf 9372026984762366017710) (lf 855785095276511268) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8043492070650799079562) (lf 1053965467436007520) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 96114251527134608588390430) (lf 8043735289215570313288) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14966907031) (lf 7453178237092054122508) (lf 14966907031) (lf 14966907031)) (node (lf 140204310388959) (lf 7674755358550294872112) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2886000675) (lf 8633995046589074866204) (lf 2886000675) (lf 2886000675)) (node (lf 97926681115943860034904068) (lf 8855446078252865290324) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1843297) (lf 6494019607249497178132) (lf 1843297) (lf 1843297)) (lf 3350935))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 8412670146501176623132) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 8855464092651374805076) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332622835744) (lf 7453277320681902964756) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 1269899) (lf 954863182198259723) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 8265096208204882935862) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 5534653800828964536328) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 7010528444612839030810) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1812111379) (lf 954873081225707592) (lf 1812111379) (lf 1812111379)) (node (lf 531458844581576726) (lf 9150593969139103825978) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1712209) (lf 828755799051681800) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 1071957877390688292) (lf 1974385) (lf 1974385))) (node (node (lf 18143888236557) (lf 1035953267681312868) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372703) (lf 8855392028460266979400) (lf 106115691372703) (lf 106115691372703)) (node (lf 135254830104726) (lf 828752500785184780) (lf 135254830104726) (lf 135254830104726)) (node (lf 140204243140798) (lf 891817192172601406) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1204363) (lf 3162463) (lf 1204363) (lf 1204363)) (node (lf 10847144912193109417990) (lf 8486529180390187106332) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8412670172896167501956) (lf 8855446081551400173658) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504007363) (lf 6051252714582900473878) (lf 15504007363) (lf 15504007363))) (node (node (lf 139275) (lf 1116992772206690358) (lf 139275) (lf 139275)) (node (lf 12819226795) (lf 8634085132875273601078) (lf 12819226795) (lf 12819226795)) (node (lf 129206375243971) (lf 5682272789415183171592) (lf 129206375243971) (lf 129206375243971)) (node (lf 129207851638955) (lf 7674755346455666966554) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5704491029) (lf 1117002668079775816) (lf 5704491029) (lf 5704491029)) (node (lf 9076653869361651925158) (lf 8486403099391829803072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132505178595529) (lf 999900281473581064) (lf 132505178595529) (lf 132505178595529)) (node (lf 974931) (lf 936849888703545382) (lf 974931) (lf 974931))) (node (node (lf 1302559) (lf 1117021359777448042) (lf 1302559) (lf 1302559)) (node (lf 9371806279240076607646) (lf 8486529204579442917448) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 52232909905947) (lf 7010555458514021908492) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195149) (lf 130854232637544) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 12416508041) (lf 8043618185729653817398) (lf 12416508041) (lf 12416508041)) (node (lf 8486430125394151096454) (lf 8634103170363527299168) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 125909249589412) (lf 7231889371298733047830) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1302667) (lf 1053944576715079738) (lf 1302667) (lf 1302667)) (node (lf 12953460881) (lf 9372026953419035902006) (lf 12953460881) (lf 12953460881)) (node (lf 42336164282380) (lf 6493947543058389352456) (lf 42336164282380) (lf 42336164282380)) (node (lf 69826438324327) (lf 7453340377673756033056) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 100615985488019) (lf 1026937272601968724) (lf 100615985488019) (lf 100615985488019)) (node (lf 32438948806682) (lf 8412697187890150195264) (lf 32438948806682) (lf 32438948806682)) (node (lf 8855446076609906933904) (lf 8781559980984648679432) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8121147447) (lf 936849888971980842) (lf 8121147447) (lf 8121147447))) (node (node (lf 14966579355) (lf 8633895967397272535068) (lf 14966579355) (lf 14966579355)) (node (lf 106115288670369) (lf 8486457149184428113996) (lf 106115288670369) (lf 106115288670369)) (node (lf 1826911) (lf 1071933684510949388) (lf 1826911) (lf 1826911)) (lf 3277083))) (node (node (node (lf 1122439) (lf 1053928084040663068) (lf 1122439) (lf 1122439)) (node (lf 102816082649251) (lf 8043681236124437119030) (lf 102816082649251) (lf 102816082649251)) (node (lf 4899512329) (lf 8855491123045232099428) (lf 4899512329) (lf 4899512329)) (node (lf 135805189808295) (lf 8781559988681230073878) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288473609) (lf 1026926277485690944) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 9150485882748046737466) (lf 12550824099) (lf 12550824099)) (node (lf 5302214727) (lf 6493992579054663139336) (lf 5302214727) (lf 5302214727)) (node (lf 132507192058031) (lf 828755800930730020) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 50031738724379) (lf 1035947770391609434) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 9150666030031676768320) (lf 1564735) (lf 1564735)) (node (lf 46734747664404) (lf 666609717644263436) (lf 46734747664404) (lf 46734747664404)) (node (lf 8121139304) (lf 8781559999676346351658) (lf 8121139304) (lf 8121139304))) (node (node (lf 123708011454621) (lf 7822320292945868685340) (lf 123708011454621) (lf 123708011454621)) (node (lf 55530505150531) (lf 9150666036628746534988) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101321375) (lf 6272631656766815633428) (lf 15101321375) (lf 15101321375)) (lf 3260715)))) (node (node (node (node (lf 548875) (lf 3342663) (lf 548875) (lf 548875)) (node (lf 15235113123) (lf 9150539909450900865052) (lf 15235113123) (lf 15235113123)) (node (lf 112713432342661) (lf 8855473099850629562452) (lf 112713432342661) (lf 112713432342661)) (node (lf 123709957996704) (lf 936849887495585812) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1946296333) (lf 1008906378532012039) (lf 1946296333) (lf 1946296333)) (node (lf 7449485359) (lf 8855392018564662329398) (lf 7449485359) (lf 7449485359)) (node (lf 58829040083011) (lf 6124949611188743929864) (lf 58829040083011) (lf 58829040083011)) (node (lf 13282196226605860044872) (lf 7674611231267590848538) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 12013707411) (lf 1008916276754251848) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 9150611983537613340730) (lf 101717107957911) (lf 101717107957911)) (node (lf 62127843418185) (lf 8191120055436793167880) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129454063665) (lf 828755801064947750) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 17594132414476) (lf 1080989264223535204) (lf 17594132414476) (lf 17594132414476)) (node (lf 105015911309487) (lf 8412697192288196706376) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510256201) (lf 6272640659568023879692) (lf 6510256201) (lf 6510256201)) (node (lf 3195139) (lf 107764488405060) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 9371972895929856196636) (lf 15503515811) (lf 15503515811)) (node (lf 12027628456416746422278) (lf 8634103167064992415834) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 8634112179769926238370) (lf 828750302432985110) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 253963) (lf 864793392365174842) (lf 253963) (lf 253963)) (node (lf 16040583343) (lf 8486529194683838267446) (lf 16040583343) (lf 16040583343)) (node (lf 8043708269824413548682) (lf 6272568599774962565128) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 129207784521898) (lf 828753601639006240) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 5704491029) (lf 954875280517398604) (lf 5704491029) (lf 5704491029)) (node (lf 9076653868811560468630) (lf 7822338327135587500096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 114912724066449) (lf 7453340364479616499720) (lf 114912724066449) (lf 114912724066449)) (node (lf 679987) (lf 7453340380972290916390) (lf 679987) (lf 679987))) (node (node (lf 2080595991) (lf 1144046255204073483) (lf 2080595991) (lf 2080595991)) (node (lf 4362584096) (lf 9371972920119112007752) (lf 4362584096) (lf 4362584096)) (node (lf 51683154083866) (lf 855785093665898508) (lf 51683154083866) (lf 51683154083866)) (node (lf 3211535) (lf 7674737355146901635140) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074084997) (lf 819740903416971292) (lf 11074084997) (lf 11074084997)) (node (lf 12416589961) (lf 8633913996089433210934) (lf 12416589961) (lf 12416589961)) (node (lf 57729259987013) (lf 8855473106447699329120) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029942616135) (lf 7453277321781414592534) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433735) (lf 1116994970222805003) (lf 1433735) (lf 1433735)) (node (lf 1080969475564880016) (lf 8265006138411358617658) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 112713566560397) (lf 6051252706886319079432) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438291503) (lf 7453376406470775062560) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 819742003734659206) (lf 1053958868151468043) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12550824107) (lf 8486511185782886891584) (lf 12550824107) (lf 12550824107)) (node (lf 1745107) (lf 5903624713299868942348) (lf 1745107) (lf 1745107)) (node (lf 17114800375) (lf 7231979454286396899370) (lf 17114800375) (lf 17114800375))) (node (node (lf 1318945) (lf 7084387479601361141788) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 9371900864724097204300) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701855) (lf 7453160227091591118868) (lf 69825498701855) (lf 69825498701855)) (lf 3211553))) (node (node (node (lf 1122313) (lf 1116978478823964700) (lf 1122313) (lf 1122313)) (node (lf 1053937981793255562) (lf 8633977046484216512566) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 57729796874249) (lf 9372026978707803340900) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108012517094375590) (lf 828750302701420570) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 5436219409) (lf 1080969472745799744) (lf 5436219409) (lf 5436219409)) (node (lf 409636) (lf 8412670162993851039802) (lf 409636) (lf 409636)) (node (lf 7449731143) (lf 8191093033839028895752) (lf 7449731143) (lf 7449731143)) (node (lf 131407411994831) (lf 765702103586127908) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 85232590957989897410068490) (lf 1117012563684425818) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956091) (lf 8265060189303468556360) (lf 69823350956091) (lf 69823350956091)) (node (lf 117112082825364) (lf 6272568601973985820684) (lf 117112082825364) (lf 117112082825364)) (node (lf 2039992) (lf 1071957878195994672) (lf 2039992) (lf 2039992))) (node (node (lf 1008911880453079196) (lf 8486403079600620503068) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 55531042054213) (lf 8486484175180238897236) (lf 55531042054213) (lf 55531042054213)) (node (lf 17114587355) (lf 7305649324896429572116) (lf 17114587355) (lf 17114587355)) (lf 3244337)))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 1106053) (lf 1106053)) (node (lf 303109) (lf 8486484144393913319452) (lf 303109) (lf 303109)) (node (lf 125908377247941) (lf 9150639019429028773972) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913040483) (lf 7453340371076686266388) (lf 6913040483) (lf 6913040483))) (node (node (lf 112709673787525) (lf 1026920777309929479) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228243495) (lf 8412697182392592056374) (lf 4228243495) (lf 4228243495)) (node (lf 99739700883462732043010058) (lf 7305541231908302716936) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 58830516477995) (lf 8781442897289941483546) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14161207443) (lf 1026930675532202056) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 9150639005135377612858) (lf 135802102669463) (lf 135802102669463)) (node (lf 101553310987325458780586000) (lf 7305703361494888349704) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129386946608) (lf 8781415882289246978086) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 88521223397517) (lf 1080990363466727526) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200551866527) (lf 9150566955237920948296) (lf 140200551866527) (lf 140200551866527)) (node (lf 696393) (lf 747674510937079820) (lf 696393) (lf 696393)) (node (lf 3318163) (lf 1071965575314260038) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 3309929) (lf 872488965) (lf 872488965)) (node (lf 127005875298467) (lf 9371981903129110954012) (lf 127005875298467) (lf 127005875298467)) (node (lf 12027736546106338197510) (lf 8855473103149164445786) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57181383442500) (lf 6272631657866327261206) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 647199) (lf 954865384912748602) (lf 647199) (lf 647199)) (node (lf 4362477585) (lf 9371972910223507357750) (lf 4362477585) (lf 4362477585)) (node (lf 8634058124478159274122) (lf 7305586267904576503816) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826572574827) (lf 7231916398394055458848) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 954848892909928580) (lf 1117004865827602439) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711688377) (lf 8265096213702441074752) (lf 16711688377) (lf 16711688377)) (node (lf 132506252353737) (lf 7674728314962298044424) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023603) (lf 7010555475006696325162) (lf 2023603) (lf 2023603))) (node (node (lf 6375596055) (lf 7084369465202851627036) (lf 6375596055) (lf 6375596055)) (node (lf 12953575601) (lf 9371981927318366765128) (lf 12953575601) (lf 12953575601)) (node (lf 122610245066955) (lf 101164465848332) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326223) (lf 936857581124190278) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221601413) (lf 918820095219302428) (lf 13221601413) (lf 13221601413)) (node (lf 101166211170440) (lf 7379562420672666271798) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535120453641) (lf 9371999954911015813216) (lf 44535120453641) (lf 44535120453641)) (node (lf 4353927054535982596166) (lf 1071957876451164182) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 1695919) (lf 900825487650652224) (lf 1695919) (lf 1695919)) (node (lf 417827) (lf 7527172404258653405242) (lf 417827) (lf 417827)) (node (lf 114362968260748) (lf 828750301493461000) (lf 114362968260748) (lf 114362968260748)) (node (lf 110621361578709332299202606) (lf 909815092638990368) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 2214780937) (lf 1117009264881107028) (lf 2214780937) (lf 2214780937)) (node (lf 105015911276699) (lf 8486529200181396406336) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794259) (lf 6493920523659648335884) (lf 1794259) (lf 1794259)) (node (lf 17114783975) (lf 7453367404769078444074) (lf 17114783975) (lf 17114783975))) (node (node (lf 6509830173) (lf 9371783744745506291740) (lf 6509830173) (lf 6509830173)) (node (lf 14161584323) (lf 8486529206778466173004) (lf 14161584323) (lf 14161584323)) (node (lf 12913288357932668928030) (lf 828747003763834900) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3211559))) (node (node (node (lf 13490069641) (lf 864791188308672523) (lf 13490069641) (lf 13490069641)) (node (lf 3288686629) (lf 7822338321638029361206) (lf 3288686629) (lf 3288686629)) (node (lf 114912455614601) (lf 9371999958209550696550) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500755045) (lf 6493992588950267789338) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14026940557) (lf 1116998268757737483) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 9371900854828492554298) (lf 1499191) (lf 1499191)) (node (lf 14966989007) (lf 828753600028393480) (lf 14966989007) (lf 14966989007)) (node (lf 140203773452495) (lf 7453277329477995986980) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 120409073901723) (lf 1026943869671735392) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823216705591) (lf 8855355999663247949896) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967005335) (lf 6051225687487578062860) (lf 14967005335) (lf 14967005335)) (node (lf 69826908110910) (lf 7453367408067613327408) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 1335331) (lf 9371846795140289593372) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 8412724220483030745172) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114587343) (lf 738671709728833556) (lf 17114587343) (lf 17114587343)) (lf 3244351)))) (node (node (node (node (lf 1597573) (lf 3293521) (lf 1597573) (lf 1597573)) (node (lf 125355399856260) (lf 8634085118581622439964) (lf 125355399856260) (lf 125355399856260)) (node (lf 7822338331541218279556) (lf 9372062998708729348180) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772459235) (lf 8781559987581718446100) (lf 15772459235) (lf 15772459235))) (node (node (lf 7526974222789667537028) (lf 1053942377423388726) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 9150566945342316298294) (lf 11879702695) (lf 11879702695)) (node (lf 113813212455107) (lf 5534689829625983565832) (lf 113813212455107) (lf 113813212455107)) (node (lf 58830449360938) (lf 1071957876719599642) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1220629) (lf 1080973870792310856) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 7822320312737077985344) (lf 105015642742935) (lf 105015642742935)) (node (lf 114912858317001) (lf 855785093397463048) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507124760752) (lf 855785095410728998) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10805813397) (lf 1117019160754192486) (lf 10805813397) (lf 10805813397)) (node (lf 9371810785588751548590) (lf 8634085142770878251080) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 991329) (lf 7305676342096147333132) (lf 991329) (lf 991329)) (node (lf 3227913) (lf 1071967774337515594) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 12416508069) (lf 9372026939125384740892) (lf 12416508069) (lf 12416508069)) (node (lf 127007486189767) (lf 9150666044325327929434) (lf 127007486189767) (lf 127007486189767)) (node (lf 125909316706469) (lf 828753600967917590) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1187975) (lf 1026922976333217803) (lf 1187975) (lf 1187975)) (node (lf 11216124835161333678096) (lf 9371981917422762115126) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 42336231399437) (lf 5903651732698609958920) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856897103) (lf 8781442900588476366880) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 116558702747780) (lf 1008922873824018516) (lf 116558702747780) (lf 116558702747780)) (node (lf 32439015923739) (lf 8855392024062220468288) (lf 32439015923739) (lf 32439015923739)) (node (lf 8855446076609906966728) (lf 891787499989942280) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 135255098540210) (lf 8781442906086034505770) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12819112095) (lf 8043600157037493141532) (lf 12819112095) (lf 12819112095)) (node (lf 106115691323553) (lf 9150666034429723279432) (lf 106115691323553) (lf 106115691323553)) (node (lf 122060489244826) (lf 7453376395475658784780) (lf 122060489244826) (lf 122060489244826)) (lf 3326231))) (node (node (node (lf 73735) (lf 1008892087766876188) (lf 73735) (lf 73735)) (node (lf 7181033515) (lf 8486367065097252634678) (lf 7181033515) (lf 7181033515)) (node (lf 5436416069) (lf 8634112179761805312100) (lf 5436416069) (lf 5436416069)) (node (lf 127008828350631) (lf 891795196571336726) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 2214731789) (lf 954868683447631936) (lf 2214731789) (lf 2214731789)) (node (lf 3959840787) (lf 8412616119798322495546) (lf 3959840787) (lf 3959840787)) (node (lf 5436465227) (lf 720650714149552136) (lf 5436465227) (lf 5436465227)) (node (lf 132507192090831) (lf 1071944679627227168) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 270357) (lf 1144030862913814612) (lf 270357) (lf 270357)) (node (lf 1581243) (lf 8855473088855513284672) (lf 1581243) (lf 1581243)) (node (lf 14698569875) (lf 7305577262904345001996) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 8781541985277836836906) (lf 16577781943) (lf 16577781943))) (node (node (lf 87046201075363972919820304) (lf 8412580074508629049372) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161633475) (lf 9371972922318135263308) (lf 14161633475) (lf 14161633475)) (node (lf 140202833862875) (lf 6272613642368306118676) (lf 140202833862875) (lf 140202833862875)) (lf 3326247))) (node (node (node (lf 221195) (lf 900819985864507403) (lf 221195) (lf 221195)) (node (lf 3221569572) (lf 8486421108292781178934) (lf 3221569572) (lf 3221569572)) (node (lf 936859236700815496) (lf 9150666053121420951658) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 66527500755017) (lf 6272640667264605274138) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11879587985) (lf 1144019867797536832) (lf 11879587985) (lf 11879587985)) (node (lf 65425170161703) (lf 8855419042361449857082) (lf 65425170161703) (lf 65425170161703)) (node (lf 16040714443) (lf 7453232278088559411208) (lf 16040714443) (lf 16040714443)) (node (lf 8855513644349823500462) (lf 891813892295540772) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 8043618172539944263818) (lf 1080987064931844192) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 96114251522628260181950494) (lf 8265096218100487585864) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 16577716375) (lf 6272613637970259607564) (lf 16577716375) (lf 16577716375)) (node (lf 140204310388927) (lf 8191264192615101841456) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 11208532131) (lf 8855355975473992138780) (lf 11208532131) (lf 11208532131)) (node (lf 112713432342723) (lf 9150593983432754987092) (lf 112713432342723) (lf 112713432342723)) (node (lf 6510338129) (lf 828755799856988180) (lf 6510338129) (lf 6510338129)) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p39383 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41c6e74e5da0ea05846e74e5b81ce02ec88384ed1cc239747f28e5b007a01c42348e64a26b01fc0b7816d020a041c0c18dcf00a604d2899c2771c7944be89a8ccd1c4a055c738815320ea376288fd133225e447c89e512fa25e44cc89a913d9e3644ee78a913984f236523c9c2650f261f9289ac29700c601fc89a833d03fa44de13287e5108a1f6482a5135a24e3922899cf731ea244c613c8dbca25f3a54896cd7d04f23a32895c16f225342c4132512782b63432892c5fb2247155c2e151218dba1e22858d0b10f8d447e17e8e4f1c92433613c8d728ff720bc3fd47f7852e018c0d890cd0fee415288ec29703620cf482a837f0fef1f6442287f6a2373c9417e8e54902b1ff440a47c1908e1f0288cc02f0849445e04381c7220544560868032a22706f406c511180621092887c4410b11424684882649fab02247ea4fdd80a23f72829c0bb0e1a414a886c5ab0e61442e2fe80f10096019c0ef8183013e14ac03c510980c60892883c0ef09c602ea3d9c7b30175441608184f501b1440e081910189ee03624e7c9b506e2273a87fc1f9044543f616080d8a1f70b0c06c50f98e1a146287bc5370e4543d61e8906ca1e720143cd5077a0ee02ea878c29120a943be403881190922042876c089053a0362259c08b09651eb602f80bb0f5a211c3cd8071000e4162875c0ff03d943a618f83a6896f022c25b50e780d60a7c06c50e58a621c8a870c1b100fe4382871c0ff0c25438608482fd0f61202607384e71011437626f805f07a2437286fc05f21bb115c21850db902e146282fd05f01751ede3db80baa1b31dcc2ec50d78ee60dfa86ac0bb0f5a211c3cd8070a197030406390caa1a7180c7f6480988ba0c0602f880885f70c0417d8730a1a30cfc39850cf8f5a02ea829d053057d416682c82248fbb1f7441787bd0289433619e8378a197134404f50c987560afa863c6030a3541de83b82268ff320fc3fc5067802a02ec833878ea18b20bc3f450c385461c1285fc1b100fe42fa400c845100143060859096901f1ff440750bf86f205a485ec7fb105e1f2285dc7af017541a619e80bb20d205a27f6c0bb0a363fb43d650b985461c6a85bcc2d09222f5a85ac36f075942ce05d85c903bd42c641f87e6a15f20843fe87aaa15b021407a908aa15704940958a0a8f6b1ed405d50a982a20bc2853c2d505e142962988720a14719dc3b350a185b60ddc1a1507581e641d284fc2d50685427627c80d8a13714142fd509981e21e5a828c0c1018e414284bc06903920c4c0a75095877a03e40f5509385aa0bba848c0bb20ce1f8a3f0c8470fc1423e42287d8a11b21143cf47b98bfa077a3d8c06101761ec43c9c7930f720512805c04d20151e9e42487a6a117015404e507990921f8a83bd0790fb11f5603190808f4b06a40c380bb012a1eb442387a48f2f0214025809c8f1b1f543ee878d0f2e1e6c4069076a1131ec405d480981761eb43d8878d0f261e6c4049077a0ee01c2843c845101142162fd8582a1071f74417880ca10307f4112507f87a210da83ec08b09e6036283dc8450f7141e642287b08fe31e5c3f85077801210c283ac085033a4142839c83f0f8d418683087d4a0e30aac195506f908e1f523e1c8490f8520164238804a0db02ec3d88793101210ba835c0bb20d31f0c833c8490f5d41961df83a2a0bf417c3da417f810e05fa831c10b029d1eee3dd883f0fb54186423879aa0af022482b4fff81163ffa82fc22320bb1e5c3ee505b8c321a6282cc7dd01761e5c3da5057854e09c20c0c087030141560fe82228303044c0c050538fd6211c3d6505180a60272827c0c101860e9a826c2350cd5412e3a48776a093141c2695047810e06021d0c7430ecd0e7e1d080d3073d411639184f90e09410e3718784a083102c2b5503f8412082c39f503d8132136a81dc167031940e63a18778a06f1d543b45035a00200ca819c74b0ef140c60ee83aea05f076c1d7502d866e1db2815c5350e4140a63a78784a04f408c39f5025859a0b1406c5023805a00bc3175021841e0aa4137501f854e09b280ec2a504dd152620b84d28a7f14fc0628548a0371d2c1b88304a033006c017841ea02f080413650158afa15d408e5013821e04d27f4c3db1fd1404604584fb07b612da807c10b026935266a48be197c219d43408be297c32f9c33b8be09a932f745ed867b17ad34fe69f8d4908b234ea69fc46b08a634fa802d0050b114036036875d088d402e03380f900f140264059007907e1eea802c1c10eb217ea801c0cb01a200ca800c203040a1cfa2c2c75d0b0a01b427d84469fff13f425b4ffd8ea61da27fdc0f9037a07aa7fcc71b0e460a8c7fbc50501b13fd639987390b0d209e07c81bd03d907d6423882683df07d406081ee9fe71d3c3b64ff1878a03fc1674fef8a2e20147f6c847102d3fae15187029fd3022c27d84ae8b17162c39a85849fcf161c2c2875d1fc93f6e04583d51fb53f9627a806d08e60f4c2234fd989ea3f627f1c1c10c123f8627b85fa9fbf019c27a8477088d3f7603380fd08f201e27edc4cb09e612ba7ecc4770a8d3f5e24885ac9fab0aa41384fd3840e09b27e8c4910d393f3e24885b29f9b149429c80d89f97046c0be4fc98aa615540194fc785721c5a7e2c2db06d20d027e1c207054a08ea7e0c2b904fd3efe287851517a9) (ReplayFast.packedGroup 6 0x13a483f484380da4412420c4e121bd01c602f807082d301fc0b4422380c6088a0b5c07f02d505be03f816e88670194219443180ca10c224cc083093110be032842e886f019421b443580ca10d20b6c07f02d908a60318228844f018c113414580c2051224bc083092d126e041849a812b01f404a483f8a22130a132c08104c91276041849c8f2321143c84835908a20d241cc847219d1ff63fe8842906f1ff441c48318ffa20c2410c7fd1041200e3fe8802905f20bc420482d905e20da412c83f10591ffe41f88248fa320fc3e8478f90921e3a3ccc8490ffd00563cc80148f2b1e5400a47918f2200523c7c78f0029407619e81b105260de280bc06321e1404e0d491529fb306fc84a476d8ea61db27e9c08920413f2e044901c9f87022480f47e980b2404a3f1c089202d1f6607e8fd8895f022c25740a5810a0292050c085014112c604584b0896b022c25a423b80d608ea13ac08904e909b6044826c84df02241374271811209c23e4c0891fa509ce0448272888f01b4223414f80d2053a03cc06700f1027e042809e8147021405147af810e3f2a0bec08702f905ee043817a8f3f1d443b445c980d63f0a216c04b033a453a112c2af213900e61128039085a3b1c89a81631a5d10b68ac8e17226a0584697442b8e9a1cc201cc2250b9210ac01c8e951a323c6c79d8da900fe06c414b833d03fa09943f4882f0f9244fc8a49156807300e4216914d1a1910b605d827902c6360a05dc279193100e601c90cb1a1900e68999159037a01a489c814f051a020419e81fd04ca1f8c42487af0fca21143ec879f0f22018c0d8802f020a44a48ad80e70176420426e864b22ba062401c801500e210b422484471b7d457632584dd1ac200dc00a8071085a11242238e18a2b732940c48c98a2b306f4831c06920c510ae2e4822508563a5468c8f1b1e760a5c0fe913722af058c75c515380fe041c0c28168a26f01a40de814f0036041489b442b8b9208942158d0d219645360b18eb4a20f18ac01950cb837a01a40a7810b1d9f0584700442b8b9208948a9915708561fb666686bf82c639c2215c1fd00c60204146806903620cf413287e50fc61fa44228849105e1e7c3ec87af0fda1fd43e4842b0d7e042c0a781cb2196039c05d90810c9645341d58ed5220e13b47698ecf1fca3b2c01e846700e1453632580d501a606c4146837b057e1dc4366870720a21c0c0c18fbd0ba205b2865c1cb0216014c0d8828d19ba351407583ab220e02ec1bd8d4309da174469c816d0af2060c09b90cb0ad510ae146808103fa0cf413287e310921ebc3f288450fb21e7c3c881b100c6041c894818519ba039c01c80bb2102005403884dd0c960f2c2158449088e3b3a35fc28d010207f419e82650fc621243fa87ed0f5e1f9442287d90362018c0348ca51bc6039c1d580bb210243241bd84dd0c961c1c35f87711c3e1c0c06180d3229a053a8abccff22ab058c7585153844a06f4034814f003645460d0914ea26f03cc89b514f81e60276042809ca29b041400d828d226f021489481830139172611285c91d2a3c6c79d91371b5209ec77b824d1ed5452603481bd029d44fe03f8105021605a40c48e06a26f3cec14b807f03fa0cf413287e310921ebc3f288450fb206c489b8eb9009603c4031806900f242047c086531ef211dc7be80ed0176138c2be8f7ea26f01a40de913b029e060c08291288b93089489b85c9229244fc7a2514b89c613b47b084771eb544fe078879706c644fa8a4cda1228f450c7a251459fc63d828a1c24d04fa3bb289fcffd0671172689f85c91e1b3c34859c2791b65422e8458187030a3582845cd830312378a786c2790f9f09dc1268d8a8b9344ac0fe808100c60a340d8833d04ca1f8c3f48849105e1ebc3e787c9211644a40b681051e1a0a340348ec301d60eac0ef814f0176072c2e48f9a9e1b1f8c42487cf0f5e0204031828d00d2053c13b824d03963ab478680eb075642ca845c0f12115450676181851c1944fe03481bd029e0414085913f226607f4146912903063fec1e18db30312383289fc069037a053c08281fd051a44ec0c19129225544f612682771cf544a604081b1067a44a40b4513b81f21e5a89bcf1520ab3c9412682771dc508961129055226b3dcc7a8912f9f12433612682771e11415682a8e951e363cec727879380fe06c419e810900c60a5c0fe82fd0f25415614687c7227644bc8669055226709e46be505585fa07f40408063051a0cf489b47c7851a1f1c82a912f9d1a39240d882fd1e8a04243eec0630fba43fe031824d21fe3bb282ad055225709dc88fce7b049a3a62845c1830f2d41560fe8081051a0cf413287e5108a1f64031828d20aa446c17e824d22651f1e7418e41021206c478a833d01020a3484c818302d21f1c41f87e704ca07ec771824d1e4908961128d2f1cbb056c72c4e5b806200bc10f854902791fee03f912a844b089467f815b1c811ee6040808504ca07ec8458ee28d871ec40a285d10f7a1fec1bf4225a23e02140318297225e0bf47128e4f1972392403f81b101ce0cf40fe82650fca1f8c3f48845109220bc3cf87d90f5e1f3c3f687f50f92089405d864b09ba44d42d28e5b1cc6397471883ab21920dec38386c30ee209dc7338e3d0e06015406180d3013a17ec0c187b89ccb01fc0c1819d02d2)) (q (ReplayFast.packedGroup 6 0x36fc3298dc48f9f09e43e78c989d2b068c89681a3007202ec6d091431a1a056c72490c11d9d068e01c8e95034634642168eb902ba055c70390c11c9d3c6e27a854083473a5401c81a31a1a3c6c70090c11c9241d40ab8eb49e3710b40ae8eb49ce30b541a041a39e3603cc74a80391ce2068c666815d1bb243040ab8e249eff0b6c1a141a39e3603cc0d18e709efb0f4c20f4f7980621082738c0bb1ce13c6e74a8f1b1ef233340ae8dd904ee44ec73d4f799e36068e0b181a29eef00242174f1b807202ec8958e709d2b3a547be8f1b1e760a4402580f100f23f74126844908ee3ddc7c08ef71ef218d40248653079a1f543eb80a10f3212e41fc4f7d9d2a012c078913d1e2a0a2c03c8fdd049a112423b8f571eca3bb47ad81f90ca60f348848f638fbe203c2194e9580723d8c78d8f7d010a019c07891571d2a01fc79d829103fa018c025807908923e047ec8eb9035203b405084b920b220e48a58817039a145c3018f7ea2af138c8ab81cd1efd455e26e84e501b20abc7c1514b8ca2194c7c190f11ef13d8e01c913d1e2a3d840778e8d00fe0a2c031804b01e2019c042807908923d94387809d014212e40d08eb50352436c8a59157039a3d8a86dc83921b5455e26e84e501b20abc7b3513da27a01bc0d15153855e1c0a8a2c02d043d433e05d815f1c1942ce1d3835f0749068e05d90b3034602ec85990df219e095289cc1a3013944a6894839ca16742cc0af8ca4a167093413b815f1be13906357861f0c5a087a05dce41017600e48599139218209e476c513984f244d60b08d608fc307f483787e12267088c13282f706760e7276cc15b1ae53b560df83bd03d60d841cf83391da71d3c3b44e418176039c7208039226605846f18ec32182454c71880c3018203dc0d781091da645148608e31021206bc0fe80630512020413b8ead219e060c76a826506760e9c1ce83a9226a1ed43f89139057d3b563f3907920e642ec0b484e309ca0cec76a8ed90f020e9a8a9d1330176451e0b0913f1bc5451617b87dd202d44fe0d18053013944ee0d190cea16305a48588264a2731c3c76b513589ca138c76c87811da944ce05d8039085a01bc12c5131a002087a897d061202d441684680709ee7140c786c3d3088d02ee7b98f0d01753dce7b98cdd1d86093413b8eac9ee700e48828f72a25706fc1de8378a2530abc3c151279f3a194c7c8511f9c1a055472a511d879a10c26a3c6d51a8d441601c90cb2209442e3ac8782a20b094c7ecc1a11fb143fe0e49062a1e30abc870c50301b1437e0d19098a1b3044482050558a5a1c8a7b9c42d1a453ac640b85169c833dcc758803920aa33fc792815d1bf643040ab8e4089a303dc26880a0a19f014c09f8135013a029401680f70a92087a7b9cf73227143361ec83d70e7d431e0d988389ee73c9401c842d877a03cc0df8379834207aa070c7590bca1e0a01cc03906f2038474a8f3b1ee607f4149837d867a0cb617b851c83ef062486440e180720de41968e8d06fa368421691471a1a3d1401b80e103ee41743d090cc83ef0c3c18b828b05ee088c0fb81f91dda0584700810b00b204ec2a790c70e7d433603884711ec9431e2a7821f0c7e15aa216cf51064a392417b81b1021210b4893507ba0f6051272dc2230fbb1f6c8038144885b0a2c3ee432d86f20df401c82f7226607f4145832d04ca0cf4898437d86f200e417b8e5b06fa10b468690c72299432e02a9150a18f41d476747ed8ec20cba216c37906fa00e421687ed1a5e058c76347f584ca41e43fa47ed83fa0a2c17b90170fae41e4132833d0fd942563b08326885b10b469790750f8f058470b442d85ee03cc0fe828b202e1f5c83c8265067a09dc73d8055034202721bec37900720bdc72d842d06f200e417b87c7218e3ad47a88f4501e2012c03c8e8d00fe03ac0d483ab0516018c1268eed1eca07e411187db20ba41bc3e887f90f6a1fac1be84dd2296407c3b88f630e1e072c7b090952249431e863912aa193041c84050c783fa0a2c80b87d720f2099419e912e8f8f00e43e38325219a3d42216c37900720bdc2168e5b9ee63a5479d8293067a07f428ec265065b1f948478222864b0c9439b832c885b012c078837900c600e417b828b1cb63a347a8807f03621f1c0de913b030601e422490c7085a0ea47a281f321fe17f43ef905d1eca20843da914b1ec618247b0870f0a3a12e405050c788920a2c05680ef1ec23f7423b8f571eca3d6c1e686531e5f089c8418430885b10b4700810701e2012c03c8f45036201fc145806321fe1f5c3ed905d20de3d943e187f90f6a1fac0b5837d22960afc2d287711ec61c3c8a24e5b86f20a2c01c82f703fa405c3eb907904ca09dc897833d223d0de678a8f1b06f244e23dcc10902890de67418f2f03623c54149833d1e3600e417b8085218e33fc0ad8e4100d2432475883ab06f205743fa8dfb20f2014c085826503ee00440fd8033217e3b8c0c187b9014a03dc72d50c99d06056c72081bd03620cf48648161033a37ea864c0f3052607ac3dc83a90fce1fe41bc50c79e2a415478d46c383721b0a72dc01f1cb54256042910aa0b3018c82c507780c641da3d2c0df0f49202604188088f1b01943c645858b0a161a840c293225141fe031911ca043138c863501f851a4322424c4f121b1211e14b90e0908b) (q (ReplayFast.packedGroup 6 0x1f863fd9137037a39640fb80ff052207f40318f89067a06c4848826509ba1f9c83983c50fc239948c047fb83ee03fc1e387fb037e07ac8d58dcf82c2056c6e747fb878e03fc0fe80630ff607ac70c8183010a09248aa47fb834e06f40e08161052207f403180811c2e373c3fd8e1c8d8704243614e198fc203fc0f988430c12058470b8e1d1c3206c427690908fc303fc06982a303e618240b08e171c3e38740d884f1212107de07f829103ee3b6415083bf037e07ac0f99175227236cc01b87e10f3601c47cc846f1f3944e689b82a1010a463426e85e922e60a8489951379cb2395276cc1f703fa3e248c081f71f1203fc1e28ed901a644e276cc1f71f120f140fe80ff03d6060c8b14e5982a638320fbc0ff078e07dc0df81eb1cb20d848bc82491db2056c8a04e59885a07de0fe8e5903ee3c061248f0883ef03fc0ad91891be2060c12481f69cb30f1c07f8f012272385c0a991371cb144e614881fd00c60cf40d8909104ca13743f287e7211e41cc8648e65037a0704730ce6109c6398a732c08503d603640348e64a1930bf480b4f0181fe034c1bc4d4581760a440fe80391a8a3c0466690131a46432407a917ca193432489c917ca193014c02c8c9904f633b2809ccdd035232948ca8151202643228b2d16b1b05449e14881fd224e3e243ea833d23521f5a80ece0d02be3b0a780c0391e0202ea7c8cf891f323e4427090909e034074127824b21be3c028a0c27b1c79407607d916d049e450480e81a5054202141b18ec3223e06a48c681c909ba44ca8a0c24b049e4264780501da28245926a2c0bb052207f401c80ff22ce460c8d88ccd203a45a414881fd00c602040d381bf037a07046978cb91a8a1fee19e810905fa1b0e36187faa36302ec01c824b201646c40ce91b31e123fec73d51b381fe0a841df81bf03e614dc16751b18496437c3fb8e7b9afa09ec73d518381fe0a440fe9183199a32948d8818321920efc0df81f30c1235140aa81b3202546c669180ff1be246c28c1d16d01fe460c0c1824f22ca0a841df81bf22ea07cc30483611fe20e7438c91ad8eb61e0a8c1c0ff049e460c0f581ef037e4664025809f0a5601e28c1c3bf213246628b3c03901fe02ec14881fd00c646cc8b38ccd1a8646b480e916983d6067464c827b19da0924691501d877e34bc3fac33d0fea40728b3c0390496459c73d90df04f635f28b3c039049e092c05d87f7033a3c066d9827b1e01457e2f2860a9ff70a448b447f7849e092c07f90df0fee457c78447f7852207f419e87f704ca0ea43f28ffb211e459a3fbd18322361fda8d9c039017646cc6918039017646cc74c80390496019c05d91b301fe07f415891b7030646ec8cc81f705420efc0df91751fe21c6c37486dd01b20eb447651bb807202ec8d991b7030603fc042911f037a46e415083bf22ea46340f984dd0bd245cc89951b9a2ca02ea8dbc0ff2132457c8cc51b3a36646d61278ccca3670f1c6fd80ff052207f4031824f194a46b40f5818321920eec8d8c155197146b60d381bf038234bc8d68d44a2ab3c240fbd08103ee041c13d8d609bf7350c1278f98817702ec67f91551bf63c928d7c081052642443db80131dc7203c2174dfb807202ec67f81611bf641d46ca827b1dc546b62719090a3570d848bc506981020a4c834509181020a4c19e9090a35341e41325061a0c244228d3d11b1f114696866841ea26f06846f8432d83fa0cf41969136a34713d422351a1877e467e0df819f03d5351e2a7856a815b037c6d940ab815a02ac06d883b059e1c1c38c8d46a33b3fe43054f099b7a09ec784516983fa0cf413287e5211e45a48cdd01705ee45628cccf8903fa46028cbc24f219334bc8648ca4a32b32940c28cdca3271ba43c15191849e3d128c7c4e31071463603481c901b1462e30481f2a30b1d642f28786a30346046d94df1837a46120fbcd8b03ee37c28c4cd7303ee373a8c3c1cb029d46161e381eaa30707f43fb82f71b6645648c0c1f71c1945fe3798782a02732e469190c122f2329419d810721610eee0e483bb218245e4652833b04ca1f9c839901319ba0d840f5517d993209ec1248ceca2f7187c320517983920a841dd8313073945de36e86aca2eb0d841d15133852207f4040806321121ed484790c5226545ce0d98f9aa2e345b4666516f878e3a628b6c24f1d3145ae13d8eaca2d3093c8b3d11b202d3fde8478ff6a2cb3e240fe9163a102041c706511380d2444a8b0c6170c75457e1df81bf03d545762d2816ea2b718240f8501d87520f1c80e82f722b2446a8abc1cd07393b8e1248ee2a2a70cf40d88168817702ec792514b854207348814e01839a38028a1c7030e0244f631286aea277153c820512d8c0a145a895c3cd085d3dae36f80d88177093c01cc03901763daa867c05d083d08960e4806904493fde17b9016817700e405d8f449fb3442400984308f9f14143e74f8185ee089a79dc32106361cfa74ac28b0ca21c2c3694e01855e3fda6d4c61f0d5d068e312866e817709e401c8e99007236cc05d80390346058c69147cf8f02454a0d1d0df219e00e601c81a30f9e36a468c81611c0e43040ad8e4e9b533cec6d4824d04f63bda3e7c1a300723a543e78f8102ba055c70090c11c913e0613c815d1ac243040ab8d728f9f1f3c6d091431a193ae626080949b7f) (ReplayFast.packedGroup 6 0x3fc8c8c1c101b1462614e87e2a307013c03c51818d0a1a045d9517d8cf619fc33b8baaa2f31d74313866aa2e71a0431e5171887200ca8b2c06922c945be30c863aa2db1ce4337516b897a12ec6ae516985720eb28b3c15b1a954596036858aa2c7140c3c147e5820203cc6b1430b89c2115c3f2843486070c0c394830aa2b7016409d51558cca08ea8a6c089054e03628a3c6ab2021450602e8032a27f189c3af873ea27313bc3278430a26f1c3415f486389f6218a89ac1c506b20a9c1ce51278e4a1dd27a9c0f501411b2e13186b71ea517462e886cb0ee93fae2828feaa23f185c31c413f866e1dba09cc13f003604e288dc6b70eed441e2068640a1e715442b5499d85521f8a431c3db088d109e431899d0ea6218c3b4899c883b107400f8426a1bf03dc05050c987aa107a858c7690e66190a840c2d305dd252e39d864690c7218c2cc8f09129541ee2a8856ca0bf15442b8434586de0d1280ec07d010238c2809c4170ae13fee3b0858c9fef1d841944ff185921c727dec54f0add3e6e20885729f2314dc3094f898e72190c320805d07ae107a7a2c21b00653c262a7856c9187105c3234863823e01fc03e819110c63b644614f018c3e1aa276cc07f010237c276bc4a90b793b3e31086409d8f10443204ec38c4600ca2d8c5cb0b613a6615383a29cf71c9431b4e678c4618840194e658aa216f2731c1751cc3155c2df4e5d8106020434e4e5b8dd61ba406c8e3d1cb314f43074e558dd6036271ec1e503c20362718c2b90501387e15786fe9c3b04bc0c84e198c3e190a70bc5ef0f0d230e1b088c29bf71b7438d4df185aa0d1a6f1c20104dd373e04180811ae536f628884c49b0713dc29e80d89ae7186434f4d458a9a16ca6a1c7590f153376031880d210e4174844800d2211333604184eb1071329604280f301b10dfe19e837e908b12cc25b83d509b51fee080915a8fef1e9c40347f587a211743f3c4310fcb43cc03847e18382040488047c780c2211480481448d9b00f4073846900e11afe31286a88bdb012c04f451d82264522216c5ed0777155c2de437d8386044c0bd43798c4a1c02196c7090c9e1b4a0fbc7590f0905b639f90010066188410f40bb8aae176c2de40ab821a06ec0ca817a807300e40558f15232234348a68f45017603fc0b68e49033e37c20b6ce8d01760f1c07f81af021207dc0b6919f1ea105b614b816c83ef07e41248eec82db0bf472d40bba3223b3c68640ad80fe018c14b81b120bd02ae05d816d01b602ac07280dd015a451c6c140ad815a07dc83a8db2862f06f41df81f283ef02b40b08e0c815b02b46be907502c23762056c29103fa02b483a815b1ae643048ac837d1b7902b66e79135052210b419687c6815700e48b880ab02da02ec01c81f7062e348c0b680390496437c0569164862f036c1278cdd01be44fc64c41f7852207f4809824f203902ae0b681f70156333486f91b11afa038c75340ab83ee02ac18b91b11a450c5e0b680db007202ec0fb80ab0fcd07de0558e99015605b406d80bb007207dc88f81bd1c2e348c8cc804b00f211dc89341f7815605b401c831703ee036c3fa81bd077e0de20fbc16d01561fd40558d232132060c8dc40ab81760a440fe8039236a02ac0fb91592182093c17b851d1a5d07de01c816d01b602ec14881fd015606f40fb824f077502ae18b816d0152036c05d829103fa00e41e386bf236232e408486cd054206fc0f5818322ea42c43b8833b01563fdc1ce46cd82121b3218bc16d00720c5c0768dfa8d9b0a440fe8d2f067a0bf43f08264862f05b405d80390d9a1f9418b8ec28fcb036c3f287e78fce0efc0df81eb033a1fd67cc80e31b651f9e691824b0fee06747fd8f088fcb093c6a180e320ea32623f0d07b0fc91b3688f86bf8d7e05541278cb88d7f093c6524317849e33720fbc0db03fa0f1c0f58183232d05b66a2816d0d7e05b46a281f7062e00e405d8d4502da058c14881fd1d8e0cf41328ec30fca423476b824908e23ab401d807083471c0c0d187008d8718b48834317862e43040b18ec2862f058c18b46618cb6198439f451d867a147218bc15b1c6107de0b081631bc505b66a2803902da05846ec916f03ee06f40ad8e2483ef3a6407f81eb033a092473d416d807203fc6a280bb03ee1f848cf8039017635140fb87e10fea0c5c0b681a7037a07047c4829103fa018c040833d22363e6c3618e5482db03fc0f581f3030618240ad8e5522b20bdc7c4816d05461b3218bc0ff062e034c0d381bd038239740fe806321221e4c73184f11cce1b3638c82ce862f03fc0fe806303d607cc0c1819d0c12056c3fd915905ee0c5c3c38f01036242440b684dd05461c648a1416d852207f4031833d0362424413287e50fce423c83987f9045205b41bf85d10d9a3ef23f0c29103fa0efc3f047f5807202ec6a281f701fe468407f87f51c32387c0d381bd038238747c44e1f83d6060c7c481fd00c606c4848908102123e647c88e5509c615f47cd4e199c32069c0de81c11c3a41d47804e1d852207f4031833d212209943f2908f2192398270cc0ff03d6060c0ce8f01052207f419e908104ca04243f2908f23361fee6b9827b049238f23fac29103fa1f861e387f51f1107de07f81f70ff644dc0de87e11c2f0a841df81eb03e645d430483611fe20e7438c83210f05)))) (q (q (ReplayFast.packedGroup 6 0x23448c2885685f7023c04888d110ce123443a91e511aa232c3a380cb0192022c04480870ece1a044608da9118e1c0435b8e571e9a3e7c74f87770eea1a5c17d85c70b4e152c2e288ba912b41840384867811e024446888670b4222ca433c08f23920244468853710af167c45e46cb8c3a3f7432044959e9636dc13c8f6c811f12343b7885706c61254047848d01960324063808910de219c8f989ad112a25bc8f391ef10ba0e9c4d987010d96269a44ac36310de0b6c0b3889523c2269a44ac08b010a00640448029010e36a44c884d70d5e14ac3128927133e19e410f82191cf9219e04580850112021c49c809310ce098c4d38da91aee22544b74d77932224e406480c7010a00ac00c91e723de256421283a713660fc41bb8dba90cf02140448d9a90af023c048848d092a0b6c42b886723ce25bc73a8939010a021c049889582ce35ea433d1e712de032c05e808b010a0064044802910ce269c6d486ad1322136426b840b0a8e0d8c38c886f043e059c10c8d7690cf098c8f3896f068e059c73a4857811e024424a82db091a256443388951cf23a144d38263110646f44d983671e9e267c3ab87850d661a6c30a8619132226b44c180cb017a215c883854690af022c042808909aa215c2068515124d3d3e3a6861b0e613a1604580890d5e185431287310e9a267a73cc08f0122219c4c1808b010a135c4ac852d0b1e249a711c757208535ae1b38784912b022c043854b0a9a170c4b7488385b60ddc8de4867811e024424a8867019602f42a28895134e24e444182630506024c73a48959272256406480c7011602140158019011236a48e98991084a0e9c4d986ad07e20ddc38c8f4f1b7609e47b84883811e24e44ac84950192031c0458085005600640448883134e36a48e98991084a0e9c4d986ad07e20ddc38c8da71e9d220e24682631fe2021404487191106223613e8d9a9107022479a4867891a023c048898310ce47244d6486792722564045802b003202242888857134e36a44c8842507e23e3242bc2631e8d213e30b873090971ce42c645af8116021c2e04495811e22a4048c48d0edd023e24691e50116167c1b18857109e2254433808f01762232047c889010a021c0b3854d1a8a16bc0478883012635ac0c88151031d023e27481671096021403d8089010e47cc452885d1142098c24a8d791c460d1c0478091036e1cb416f82dd0d361e3c35d90ba90cf479c44681670116021400c8089010e3a146bd826304f622847208e7890af0d8c42b88671ba30494853497d8a9e17944afc7590b0d21c6340876690cf0b6c84982f11b96084c08f88610ada1ce432148578b3e12341b1885710ce098c16d8085004e006404483471b36062409b8dfe90cf167c045808910ce25f46d48dcb12ed219e2cf848d06c6215c0458085010e16644a8885d125e024c6bd8167127647bc4af485f8a56184a42ec08b011236a4042802b003247e242bc08b010a00ac00c808910be216c42e885710e2219c6d491f88d970ddc365487185b646f41b38377230a21c242ec2db1ba2219c13191bd06ce0ddc43891ef10ba15347eb8fd10b8e1acc3c44dd1811602246e8520187e218da8e4c2c90e45257e2ab895f239217128ffc6db0e3947f66f08dd7030e35628fdc367230947e626c84d70a56108a8fbc2d31cd304941784dd385a60bc2246c3371ba61234734510f8eba443a8fac4911ac139a6013801906c604d42cc8f09116d12361b1848c9bbf13ac6eac6d712d720bc3da448d878647940458089091a25ac13188671ba336a44308dcb8432424a4b5c027003204d4044896b1bbe05646e5496b8112057c0aa8e2a891b009c00c813523ca02140438e6b091a37446ea8d6b02a235d2246d1cb02ce009c00c81351cd6098c0458085011200a44b58da9024a087c4b282191bba061c6a84489891212348334dd584f209ec0c58e6d049239a26e8c085010e353413c827b1baa09246e84ef58e8e1d1444e4da784f609dc6d34d899b1209e477a51f38116021429884d6a3e3186431c51ef8116021c2ef85c09cd7022473591ef030e06246ef51ef9cd602140448d55030a35fa4b5c96b10cd47b62488698a3cf022c04391e6a3d70494095885a9ba723446e9836310de059c8e5896e9eaf098c2488f571ea147a613184911dd93d5e72482fd1e2939de13184911ead374e6e98e7586c621ba6bbc0850112021c6bb8e7504f239da8f3c5510b853a1e1318e869ba7479c0c18085004e00640448087026a04946a68dd104f6374a8f3c183010a009c00c8089010e092409a81251a9a375413c8dd2a3cb031c013814ea3c7141c38851e184c60d1a8efc50709053a4613181671d2139ae0428089010e35e4735818b1ba51fd627387f4a3bb187439f51db8c364766131869aa3af0b6c8de496b82ce25aa8eac08b010e155c2f785c4a3a7022c0449176a3a315342d751cf82ce0d0a8e6c54709ad472e0458087224547262e383772071471e045808509ad47162f2860ca3871b7439045ab8b56185439851c180ae02828dfc6c7209546f61318340a3770834107873ea373020414487b4a36f139c1e8843721de12728dac1030a8946ce27583d10caa10da8d8c655086946ae73084b6a353020c2748838a3430a5c0dc9088a33f17fc2eb519b838a0d640bd519981fe465e0df80d8a32b) (q (ReplayFast.packedGroup 6 0x28f40978c1aa62b1af4825531383760362988c41909b54c3e10982f4a61b04bc17a530b93ea1a044f953098b1e16445d653078b1e16445dd530585521c7a981c4410cd9241e65b8906a603076c0c652ff85521c7297ec207054a09d297dc74f0f0d4be6086813ca5ef1cbc17852f585521c02882c0e9220941a60d89068a12306c484852ab89fe4aaa6d3c677252936266d38d88a26f03bc89b51a180c646828cfc4e3233d0c2e074830a8f8f06dc3e3437f85260dfa196c4ef06594b4639d92d0862f03fc18b528180c64a028e7c1b3239d46c627791b0a30319dc8c04eb981c63ae28ccc2a1233140860769020a03f03ac80f484983722122956c4df25594a9e0e392a6a4ff00fc93f497d8eb225f2874c1c921d14bce33a911ea2ab0ab48aa47fb83821fea2dcc1c70b714a2615392889fa71a8c7e947c9854a1f22977d2ef25e301f40408282a5df08644a252ed896612c42a892eb87aa15c2974ced9117d4b9e127871ea5cb19543c652e38c361a7a970c219050505d60ba92b2a5bf0b8419352dd8bb6182a96dce5722b14b6619b8ff2a5af1d4481652d587061e12969c38924214b467e9835ca59f1cec33752cd879a10ca3f3c0f701451e363f3878ca59714140e687810bf525ae0fe896aa5931d642ab85ef0b054b1e2f78e60a58b016409e4b0b8d0219ec58552c38d0219ec62f52c187e245ba95fc3f11ce94af6341867d0d0e318a95dd2b9176e1ad45de52b98d7a1adc5d84fb78c3a19a269fcd3f08b63eda95bc6750d061a045da52b5975a45f45d345b9823616e22f6c0f10bd94ace2a885bea5631cfc86692af8c5200ca956c3cf0976125a955c6a523554aa62f18e3c9f97081c7e543f98092118431a83f8a35b0e8c8d6839ca54f13f42dd85faa54b044c84b52a38c56129c35452a1803e0f5490e529f82160c3c0a7529d8eba19a237ec1ff04751bee37d80d70df93fb614680ef0e1e3fb294dc05701394a6622f84c10086038c27083cd2446201c843879910360fdc2c98516a52f01fc08481af20cd4a563a28766a5270b4c398521f8caa487a948c11f1f794a3e3eb9108a51b047c784528b8b7605f2944c34b0fc545b68b68588a50f3c2420f528585720eca941c2490c8549fe0c5927ea50302040fe878ea4ff037c04a527d8e7215c293dc06d00d649e63ae866ea4ef0d841ce47bf90621efa93ac7b71062174a939c1f9044549c61318fc4a4df01b403487390e661632936c36102f932de65b85c722c93e4e1e1860c9cbf11b47c94cb7996e116c72f526383fa41627dcc21905e9397e65b806d1cbe3eda3eac2910fa9397e65b847124c63ee4304806d1da201a403681571cbd49ae4d582b911e93ee603684711f7132de65b806d00ce34fa65bd26322ca1824036806900ce49ac22c8cb702b2336a935c60900d2019c65e815919bd49a68438436a4cf09e413e8ce4a4cb1ca417852638b3a3ff42d089809f6f11b42388fb6a4c3008400b925f86c604d292ec61d0c85496e39c87330b111e9603f87a48ce31d74920466d8ce21ccc33650138a9e404a92cc7430ee9495e25486a8a4ab07e4912522d8eae48b2929c36f207149461e88496a49f0d8c19c4c8ba49e322c0c48cbea49f062c0c28c88a49b086431e47e78026001c3f3524b8c2e18da924c79b100a10ba3fbc7f701290cce3aa83330ed5491e0368067090549163a99240a4870d9c197524180da01a491fc54f0b110de633783790ce148f63a486bd0ee948ee0ac8cb2a47305446595237a46e055c0ae8dcca46f37840a98e2e8fbb1f74114523583e60d8c0f6523386e240ca918c2b104a948be0d28361208d48b6036806b0dc619c2915c491098948a630e866ea44f1a943538668a44b0a2c82c478d8f1a4422911c3cd089a10ba910c1f9243f0a64884521d8ad604ea882c517220a206a90dc04b01e201e290cd003088d485e2818446a42b189435850e9855643a2909c3d5095d48463ad87848b7316e482351cf8b5205ba86bc1b90536435a3dcc1af0f7130ee2ac83e10e7d28e600e813492d70a4411448a592d61b4a1a1c7470e82461407085e5055e0d0c4be88a511962944579839b1346165457248a58e821d1c8c280e10bca25f41c98a8f055e22941cb89a30b2a29c24d1c60b22ca3f321a1d18501c20abc2f287452422268c4cc899718e61bcc1a1921314650d0e8c2874513460d0c61b83670e52473a4d1d18501c248441a183670e521bb461d89a3239e28e24d1d18501c20abc37b86ed134626942f292139c7a1832908d18506ce483e39491bca41b07a4299860ea4170404306520983aa0eba1a1d18506ce17943948e6102ca0d0a903c4ff0d420f84258497d8bca03848c28f09238a25f430591590636153c2c1856b1fca196c39f5205824a04ac5035203824a04ac42c51f98dc644f63ab8782a233153c864c7610e7d418630c8636a0871d6c1c487869f3f155c2de88630b193e363408f718c723a7e39287669d0b06fc8a64e7d8c3a190273cc6430c8201748644e758126132272bc7610b0536ee2e585ac9aef1ad445dc61b0d31219e20184150065215e00d91188b4f0dc41d742fb80ae0292048c08b011244f2047c2fb011e02444688867119621d43a385a70ece1a1c33d86811166231446082d30c3a0d9c3a383050eae088434bc4410cdd169e17d808f0122) (ReplayFast.packedGroup 6 0x60c98dd31b27554f76941876aa75739840bb81eaa63703fc391526f8ebe0caa5a8c6150426190a1a8c08b0c7a4ea44ec818314620d7c243931b27564f741a88b5116a64f443cf8b4e86a318f44ec835f01164ea40c18a3126364eac9ff812f2752129404585570ea639841a8873f0c4649bc0198419261e19229ffc58f16554f765aa858f16594eae097863d2636022c9d489d9030628c424393ab27fe374c730835127ba40dc55353ff9ba64ffc55553ab825e4eaa9ffc2e127dd477681b85570ea639840bb814f1f3e0d448ee531b811618f49d489d9030628c41af931b164716442ca8b22a637022c31e93a913b2060c518848726ba4f741a88e609463103429684db0c82426439d931b00da28c27a2c4191e894ff629684db213212129fac5571cad4fbe2ab8e570ec2477443153bd8c3a1d7c9de53e38ec24772518c40d09b6190432487390e6601540b649d98c7a4ddc4ec49f181a607aa4ecc59927c618f49fa8a3113b20d844f849d986c228c4243821906be416c359916113b245ba518c36127dd27c651d821914620f8c1f789f10a5a41549fdc4db0562023414253f58b324f8c9fa93f984324fde09582f4a7eb398c50d8a2d145e40dc4e193f383ba169a9f8c2c920a94fbe1af89dea7d3186438d86b30d314f8e31e93e30b324fa409793eb27db086498653eb9ba62ac29f4c12f27d23ee41af8b58a7d34ddc0979037275631529f3d03718d14f8e09785991f724f8c09784871ba62ad455b93d10f3e2aba9f2c5310c1d4f8e0978fb927c60d7c81b8b5ca7c70b8424393dd825e0bd4178872d0d3e097413d82771c3a0eb40b2836706b94eae9d59300a7b74ddc9d853d385ea0bc439787290ace18d43b353b1825e16446e98aa2a74b1cf41ae50fb859643ea964c75d0882160a8b0c52d0e35428e298871a8e9b1d348514a298432458231ec63d27364b2231ec3610c7a28a45088a0b2736121c9e88a09274a281c9a884b109e613fc9eb53a5890e282c9e88a092736416c359866d04423fc411a89db274a26f2514d3d314512f261f1847b074211945c24a298c7a28a45e48093090e301410c828527921312514d3d30c7a28a2992c055014928a6243939b276228a41af848727a24f6c10c905b0d664f7404984c5264a0a129eed39b178e4f745e653dba73630246018b39275e12c41ef83e1273a4cf49f08a88a76328a43a193d12762024c26384c50a0e4f6c10c905b050a27f635989fca7b70f8c3b3846508f62e029d8cbc5178e086482d82ef0d660b4c336823514ed4e96169901a94532f3c60580930432416c26282850d664c924fec2b10e3d18f61b0939b27624f6c4fe863d27a628a231ec21907e218f451d8a318c76185c3cf8a308c7b18f433b93a514614f6e9e993b12736121c9ed53e18d664dc29edc36127b54f7e10c9080a7b74f7c9ed8a2f27a24e9451353df93f608647dc856522dd4f6e1f88d73098e09ec96053b1a7a64ec409793db17b33ee45ec53b1a7a64ec29ebd25d0cda08f438f53d5842649729d8d3d5025e4f5c0498e1d02ca16fc1ef93b0a7af121c9eb93d11f722f743cf8bd6a7bb4cf438d83e1274d4f569ea93db81264eac70e53d5825e4f5417a85950432182c29b8b70a7b3164462653d79f722f7a9eac12f0b220bd410c8bd2a7a74d449d853d18c361b1c34c53cf8a6e1c6a9e6c6b31fe14f2e1f893c6a64b0ac499253c985624e8a96fc75f25bd4bfe97f826e8507024c14153c78126131a9e2c055013d4f0e16993aca7831acc158871ca77f076c2d353bd846a19ba9ddc2130c914ee609792f6a76f1d7c2c6831f0cd94ed61f0862ea767141c30553b189624ebe27984ff0e354eb610982ee9bcb4d442584ddb9bb637940c38d68a7570594730532b89e64caa9d4c55f02f216fa9d3c4f309614e962ab9366a747141c39153a187264e7e3ad8786a5ef4bdc2b3539d85c244fa9cdc3db09f612c29ccc47b00a2120a9cbc4ff0e0927664ef83ef13b13516542837117e925a62e583712071253e03f89691a8a253a96dd2db0b154e563ac873ea727429c17882d314954e460b389eca71f022c7e4856b0ada0f540988032a71b12dc27984daa5d7022c019813525d54e2e0eb89dea713167c2d08b9aa70f03541d25115811615ac2b683d522294e16340868317754e0e1988324a70302ac306537f996e249246bccb711ad4df6017801f02754dee29780d8a6d700949b553798ab200ca9bbc5310c154dd63ae93738b061ce494e53718e960dc43bb536f8e8e1d9a9b6c2350cd94dae06884b6a6d30f8425b53678eba160a9b2c75d0ce54d8e3a98582a6c31d5c339535187c24d4297fc29d25fd4d7e10782010c854d762c88595173d4d6e2c8859517414d6639c87330b054d5e1b38776a6ab103473e53538386044c0be535187aa19029a7c4ff0e014d36640933718794d2e9328766a69313fc61d84b6a68f187499e534583b6064a9a1c6170cea18da9a0d33717254cfe0ed8606a67b1d44334533b8d6e1b1c5d953398d6e1b1c60753378a9a36ea99ac03305d24cce2ad873ea663156c0a58ffaa65f03bc86d532d8a622112995c4ff0e414ca622092c8a64f0dbc58752b9a5722ee2992c5070e414c8e0678032a6431034323531f825e374a98dc52d26354c767048e150ee6384298dc40d08fd4c6639682f0a62f))) (q (ReplayFast.packedGroup 6 0x13629ffc29d04dd4ff608f82f0a7f70f5425853eb8d6e49629f4c2e70c461cfa9f3c23f0ed54f6e3af82350c3a19aa9ecc49127a14f2e08f930ea76f1cb4177539d85724e729d8c511012613129d7c36707594eae30e8644a73b076c1d9539784fa0bd29bac3d509694bae97586810d0e2ea2975cc670d0a2ee21a4c5cb0ef105d61a4817525d54dae10c928d05e94d8e2798de4a69b105c32052b18eba4ac29a0c7050e3d4cf63118640a5d74dac1b093af096e00c4017801f07be4baa861d0c30e354bee9ef8a9ea5bf1d7c314873ea3bb01e412d4f9f805e007c09a4ec385c24462731c6230436190a6fac4170ad536ee3ae873e979308bc31482109463167c50d417586924ea40ba85510ad641ec02d8134928707ac30748bb87c6047c2b847558ebe4ac21fac11f0ad90f862a8805d069b01642b84349869a28c41fa8349069a301445d8219275e12dc1ef83e10eaa250a45dc3f50692301460b8e63069a2f2460c91f9274222ea5e4c21920221d0c17787670e5a1a1431d8b850a5a2f224a1d08115190d461b883ac86930d34518835f1cc60d441b083f5069a404424393af096e0f841a4933d0d66416c4a18a0686934ebc25b83df07c21d542438dbb0d6637d43a7834925f537d682d8c0b1672300c5448371237d36ee9d78ec322c2121c8ee8c0b18262e2c10c878f8cf247c23aac2e10eaa1cfa1a8c35f06a116c639b866e86a30d3451885b107ea0d348fc8df50f1e1acc1a8478fa75e3b0a2d8c34d14620d343c783f5069a121c7cf86190b622d0c9e88b3b0d321acc1a6901126e916c630c9011090e4b7c5f98c1f17fe172c9e8869f20b6304412e86b30b6236ec91981650a962a449db933785c20d7296fd011090e4b7c98d905aa65b1c7c336824509054c6e3599374a5bf369c8a8c59f17f13e7e1fa8c091be7167c5fb434986921cfa1fac34d07ea40446f984b707be1d642c14ec3896e0f549b5808b0f120e541cb80d90a6a1c8407a84da9beb12cc6f9c75923250fd61fa834d14621e3c243836127f2286c5179337142937be02e84229bdb1b1c3a4877497b308d496f494f8e520bba1fac34d14620fd23c7d3af1d8614c425943f583063e7c243834d129e04bc98d8bd90ec64ebc25b84b3006200bc00f83d5043e04f41fa85310a5a454410c8ded07de4d045cf43f5a75e12dc1ea83cb0ec604bc8089151043237cc6f78ded1bea138c03283f505e60b6416b878f100e488a761d3af1d8612ca8a8d3e727d52f662438bd918d24f2c9a68be526ee31525ecc12f17b24cb42988fb922a14cb67dc860b22a12f660978487096a2f646e993cb15620b843b08c3aa6373ee463551518b22311a89fc189098d42e604981929f3f0d345188f9f1cc60d3485c913f0a623b0e30793af096e3b0c996513f825e3ee48088487227e4ebc25b83e127a2454435992efa6321a628a8d161267a31142c78ba6a27f312c99b8c32a1733e7c731834d217204bc0c19011090e416c35992ef096e00c4017801f07be04f410f91510e3614b410c916f05e637bc1f782d105a6193c53a913f176d4bbe243905b0d66148c38d5151843247c285cd01118e24ebc25b83df26c53e7e0c18e63025e0d3424393d322a213fc25b801f07be4d447cf90b90a624cb48a7860ea17342e49d84f9fa7b214c47cf5151869a04bc73193d31462121c38d84f30a624f6c25b93d907be42e69e8939d0b2231127cfc60b27b1398e1a68e629e8b21ac9cb4ec3803e4542731d3af096528c69a893af096d22ee6028c0d151a1d3460b4859905a20321a8c48706a118f60bb83970b7e1cd43c34351a0b622ec601434d86a21d64963834d0f0d1736165872286a318f49d4808b06a217347318a3106c2279c42c8a0f0b364ddc502485990b21284252808b13b23d147614e638b9a0d4431e84a10116121c73183611416281c9f4852d0a6a0d8442c93a91cc21d4c0bb80d9206e0b0c0a7871d0dce3e7a731c3510b9a398c5088a07141e1d0c3b386770d0a282485c89e69d87276438d872310d642b438284db0ea210640198557200117362e68351011618f49d48a31120e12944ec8ec31e8b132c32087390e761ccc10e816c9d87241c4ec81830e4642b47a284da93b3192432184191d85173631e93770b99250e0928dd3206e2a222e6c3510c7a121c4ec85cd0f3e250c8eed3d1180608649f491f122de14b42328b829287301410c9081206e2a322e6c4870c7a0d444ec85cd25de121c4a1835f1679250e98d821923e21a144a191dca6370d7c59c52ef86be2d028eec35f163d250e29689430432416c8b786b307c64fec38f4943a7e22ce22e6c5cd17f6167c60b45cd83064bbc2e68c09043247c48b783e308ca4ff45c445cd8e861d9c2e6859f17ee1a145bf45cd8e861d9c9e88707089214b40ea83af07660dcc1ba82b1056e1c7c359905b24b2250c5fb868b0b9a20d484450b98aae4b224eccc19181608648f8905b0d6645bc8b0846517150d4631e836106be4c6c1a8486ba1721c8a1a8c9d910d60d42861d0c30e4521ae31e808b275228c48ee43518c7a27641b0808b275228c41a893ab10d616549f7c59113d521ae9d484a50116121c51d886b27a228d430e925d0c82084c20c90810066272c17393eea75728942c789f6a63714c498d860e94630d8451843518c7a0d44298860f06be) (q (ReplayFast.packedGroup 6 0x183488b81a49ddb0d84a958eed1efa536ca7e54fb84621c12a6dceed1efa0d84165953b2382536a7bed25d0c3a08d4ab0821d1ef9536e16182cb1f12536c10e955529f5558e0e683a2a9b70b0c16582c920323e24321873b0e66469402d95630e0a481caaa85bd29b5558e958956329b54ac62a0871a9ddb40647c483612ad255ac109821d0436557420f82eb00564ac4ab483612ad618fc73c8eed29f955ae92e86430c3e53f2ab4d5650426557aab3c5bd0b8610b40e380d8aacb0b24161925d0c861cec3998623234a08ec028833904ad558eaaa871b0b7a13cc2a055618ebe19baaafd08122a5557665b908110f9505e07e8258a2a7454ca0b555b8e761ccca7854db81aa5374a6d555980b604eaaabc2e5208d5556a7b871b0a0a1c12a8ed51d16d1554e3118642aaa302fc0688540a8b31d84a2c554f84c637c2aa6c5a115d106662ed954b03321832aa5c5db1cc1538e7828db704f63d2a91cc39f29c6347c0b18ec0a46f48dc66b92391945552613b83acaa8f10242a98570aa8b1b6c3555523aa325484a8a82012a454cce3ae93329e6b187c36d86ab1def1f24a664eedaa323862773cd8b1dee09e4776488d9e6a22347735543aa021c7a6cecd891e6e367413e8ee8aa4f022ca9355419f1216f49958de4a9a753e4864417382e6534aa9fc29d04e143262ab90c8aa7b0a7415186aaaa770d84a95d52b1c3154e614e826ca8c70304a3154fda9fa540438e5537aa0253f2a9acdaf04fa3bf2a99c05d0c813ae60218eb8aa630804139552f84c609faa96c1c30226053aa95c61f1cf25462a94c1c5208d549e1ea8032aa17542c56e859515d9542e2c8950aaa4b12f43d2552381ae09b2a90c61f0d561abc36f9515a6a212baa08c3df095d454ea08859b2a2942fe149833d217d42f61578704820f041c8a990bd06fd547e2808446aa3b2c741b48ac8aa370dbc1d755198c3e3c0435782012a05421606980d7088e4212a8bc55f02e6545ca2585c2aa2f16f42df84b102e6400a0b8c1710b7d54565328a690b2229caa7ec72329fa1c72a89c75f29f21cfaa32d4e328c954465648c8117d6310c24891a6aa1f0dbc521550d85aa46f2a85c59b15b154265a0836f15e9541e19581170e7d54163b09332aa071abc370826ca9f30b8ca7c44d180ae1342a80c0c3018a1c12a7fc5e70c1d53f627c8540a9f71d8420f83d30b0553e61728032a9ef13dc2a054f58b32167c5bf54f38eea1dec3a48b1306de2d82a32cad506ee2982a0ed41d28ca2ffaa78c327065607241d154e98ec2156c172873ea9cf3f2401981310ad9506ea7494e728351fb696585fb03961fb2a77d09315ed53b672b94eb8ec21cf41935417a82e2a42a09c59114892c8e5918b2b1682163c5a94b239646504aa74cbc3183e163c62e54e78b2a16445d254e5959a0ddc52c54e386e20dbc52954e1829a3feaa6fc36f0681043e08781110e7d537606280d503e5536e82381a4a9b307cc0d254d7822a1622848c1fd212153562878716a9a7157c2df458d8bce05342c64f8d84323e3224fc4d7108a127c7ff54d18b422ef2a67c5990b422e12a66c75d0cd5532e2c491870b0553263a18747158d531e06180c10749531630586130bd238f2a61c2592306094aa60c67918f152fe29b9492a97b110424054bb8726388aa5cc393230952de35980e0a95f0fc4a5754b58bca47e2a59c383230952c62e393b2a62b0dc498a54af87de2de2a54c3f1295152b61ca86eb0f0952ae2f48788a9530fbc5b64e5b9cb61e0aa53c5330a420362a52c54f27fb0b4c9fe54a3823e374aa50c21922dd42fe08390bea7fb4ff42b6549f888619a2a4ec75d0e7e4abe31392aea87f18a4a1f549b880a15c2a4cc21905ea0bbc08f872d28ee15c2a4bc367075d10ee3af82350c4e10ec3375495a7be2b1aa49c44108f552462228672a91f14b426d548d860a0eb41109230a9171d1c4385489a15e145aa42c6812909521e37191f90e3a452c38d5485a3e21c4c13b9470a9070b2c29d871ea90345a460d547f87e20fbc5bb547da51a0bc2a3dc5c70ef1449e893869aa8f311049b6547787c618eaa3ac371156151ce35b9470a4cb49943bc54718c321a6aa37c5f7087a162a9bdc51f26f5438603690e0a8db0864177546b8256374aa34c2192581519e2c385890a0217eaa32c59d1711518e06a8540a8c30aa40fb545f8eae1e12a2ec6b328ad41262439048a8b713f425954598ab21cfaa2bc2b90e2951564338640a8a71adc9b8545185721c4aa27c21307c61922a26c12b05e1512e27e84b0a893171c92c54478c3a50eaa22c6e90a4e1c6a34bc75d0d2d510e7a7856305e151062208482a87f08bc337543d84821202a1dc441253950e625e8714a86f1d7c34b54358c3a1a5aa19c1dd076550c635b8710a85f0074018841ea85b014412a542b8922130aa14c21d0c91509e2cd8bf8a84b15347a754238e8e1d145455311a022160a04dc09b262150863a58776a83f007c04d8419271950762c985971745506e600859b171550662cf8c00a82f2aac2c78a72a82b0b4c3a383049fcf45647f35413966e166c58f5411950e165453451cd810a022c05e80cb2399503e3a187470e8a2afaa06c61b0d6a1a6aa05c66f0cd208cc38054098a9e4e52a03c1cf075d501617382e90065500e28a8fc6a8030d9c3c3538da71a) (ReplayFast.packedGroup 6 0x4ebe36e86aaa4bf087c12a498581ce01c24c0c21304ad24fe3a988910b3e24fc4c08759136245942e387612466229a4c0c75311e925fe109825492f71a94258493f927e008400b925f1e1124fe448859f0ea6243e448859312ad238e09782f091233ff44c0889112fe55ec4bd867b2529224647188910ec23ff44c092410b3224fa471c06b00ce238c9e1825491c70b2447182b1196e243c036806722ca120c2e38719246626143ac93af0f0955ee03680692af3496c93d55778dba3c02abac4111cf955ce1549571a37609ba89bc28f226d0dfe0d8837ea5430f7c9504489810612228d7c1b1235d377e0418ddea72f4e5c1d9489f913e4712ab7c04d00f155b63ab86f90f0955ae3208e6310cd557e09790a6aa8317ac30754ff8202427244fc89f2a82271a44fc7590bca1e1c3c182af1142227ca7f8e3caa831d642f28787037e55040c1955f03d555063ac85e52a821e1aaafc1010c1555760f494d89cab1ba472a5497a92e4612aa0c759113e22840f494d90bd21e0ca7fc4f90c15536e1519194a9b30e341c580d8a6bb177c3074929a6ba2e142cd8bfa9163172c81946738186031438040cd8d561f243394099804a02641b0853106c61c6c35980cd11ae4dfc65b892911621d0c1b78776819b009404c85310e460b2c435871b23e603342f184ff0c1e068426b40cd9c7a53fc06c4099804a4aa4731836106c6026420b819b0c92190410987390e761ccc2b8813123ba00cc03480cd019e0e8caa8955ca3bb021404584d881330264842c9070b324dfa04cc02506c64aa473191dd1cfa190431094d9210a026288bc0870116170a842c7330e72472c2c1925b0066171c0a5955e813300948ee8e7d0c82188430f836325524e3404c8e630c82188430f938d010a00cca6c87330e72192484293592ad2496c7ff86fd222e052488184d2a9b3218c8d184d2a3bb00941b192a91cc6101ca6c95410c3a18fc8ee94db02e6547cab4c14b24b5536e39987392ad253628eec33929b6030c16191dcaad34214a6d956582961624a8f8586a9b70ce411d94db0596094aaafcb23283648cc8a9555b8ebe08d4aaac14b06555506321821306c25502aa8c329047e0cbaaa6d4f92a095506a0e953ba126542aa6cc0332ab2021c04280bd018e5362a91c0870116031c89285aeaa231cf47fb54fd85861b9c38f5323855a1c72954c41928513bb607880a083371884204864082db19243218621083d009601292a9004a4ac40cd8e6329fa1c74391852902da190439c86210c3e15c4382813101924c8a0b6d4fd03361c8c294871d004a4ac4731840902da1c1406480cf29cd05b60128409256253f40cd87230a521c741b08e630c3e540c321951502da084c77654fd804a4ac40cd83611cc653f438e87230c3e540caa8938ea563106ca14419b804a066c954c61d0a9e1d74784873f023e0b4417848798b3e1684488419b86c24aa4a9f887903363d5e311821b045a0b8c108419b86c20b241618879256200947ab841b08124aa4a9d81310ad2400c90c8de5033e066c30685c30b8e544401980690ec21622a88d511136616844965511aa22267c49c896f27b2269aa88d5111bda168448d55118b422472958c6490c8208f4124955a9eaf21e41b092a92a7e0b0c16580252562106c20482c30592032c06880d529f20e8c7ab80d10812106c06594f920061d840a58ff729e3090c19754d1864a08f432192398e761ccc1944f578c46086c116821090f3009443c887d8c821ce42b54879a9e2092c1249523043a00941b0823d0436084c164839f255254fc15884090c7e54ec0988569033e066c80182eb0c1a379439f85c70b8615fc43c937f2a2200cc91c88f890f30e7c43c954d2a5e534243cc8790066235c65b923310f921e643c9233212621d243cc8db11da21e44708f57115d54ee7848024aa4753c410d821d25520b0c16580252a46190439c86210ae204c480192b0aa4753c4109955d0436087495482c30596009420494e701964ac638292b0a9e30b0c16582c9004a1924321841b0c4608eca6dc33900f2095a954c02506c2187c32086430812106c109821b2a4605b4776ccb7212622c20b6d1e729cd00961b08f892a560094a148e7d0c92190439d87331dda4aa4a6d871d0e4614a438290bd0192033c118832f029605b2a6dc3612a56009473e8eed29f94aa61b182132abe1c7439195010a521c1415691178672530a776c0250c821ccc39d864906c20b24161823d049253c401286410c4219241098e7d2852557c776813b0216067c88b86129ddb009432083611f1254aca148e7d0c92084c310955f05960284161873325523bb48d186090b053bb638d8eed0c154aa60d286132a5a445e8d1925a9ddb178c3824025a032556401292a91dda1c8c7be8fe51f12445c3048e56a22f009495483612a563bb439185290e3a3df438284d101a6406488b81a4a5533bb401287230a521c741b0952b20323e247ee83630672096412d81ff055a18fc1758705233b198c39f5117a08e176caa04025804a3bb480c83610596536c8e09559222d009600b8025083d445e16182cb0592445c0f083a32552190c39d8733234a00648ce8e3ca553087411e8249083e00ac1e992a929d9536e16591c105863bb480c9565043a107c01580252ab2445c71e81e1233b14a48ce51178c26))))) (q (q (q (ReplayFast.packedGroup 6 0xa440fe8041250132661b482631a11322669c8c891fe6269c04580891a0e348c64c86951a553266644808b1a46021c6648ff30f0216bc693896e99133b4c69c8d2d1322269c30c8c990d661b8c4d686830d3234e44d38c990f0216bc4b7864b010a139c1e88431101a417464e87d5191216a464d8d01047e090c677827d1a35322604280871986322411f8243198209f46634c9d811602240438cc51a1e16a4b414c99810a0224336823f0486326464e869519cb3244672827d1a09327664e8d1d04fa33c264cc08b010a022464c8ee71a1934e63ab86252c4d34b6b3f8ffd1a42021c66580891a16032405e8d3d224a1d5c69c87810dc634b44d6833d11a20d7c47c82cf0572345a892cd3d22861d74892568d867a34b2892d1250e7619bc11f95ef19d5449639f8625224a269a8a1c0c9018e1cd439c873d1a7219bc8a187812d19450e0438ccb0112342c696835d22855a3618890b2a2870cf44684d398112342c0458d391a8219a434a8625134d44960448d0b011634e434a8d411322032c0649125228647ccb4289392d16249c1f68d32acff59fc7fe8085192e022c69c89910cf219d449389ad2d0a44948e989a72d1a34cc23f84bf0a5a24e2b46c08b010a5a2c29684d6ad1700ac00c8939084a5a262489687a3ce25bab42c5370905449606580c70116021c8928d3d810e332c0458d3cad0725bcb40c5570b8934f62e08d3d12dd33f66a0865119f959fe7fe899eacfb59cc0448d0b011634e46a08695134e4d1c4ca567b8a5a103426d8649215a4152b3cc8632346135ab3bc031005e0baa93ec41724fa230ab3ac4a10bba16f2b39c089011636a2b38c5ef221559be16c812305e159b60f3860cacd7088412a566993ba2892841d083086d27ae5bf812f13d5599e7f79586accb138c88247f781c6561c25e87f6acc712f488256618bce1832b2fc12f13e9597672a80e0acb717dc8c95659944604bc5ff565798124c2462556538b2a594ab2acb9b26122e02b29c59b17ed59465c08681170d593e2f189a2ac9b04ac5074c119812306c33a8c10a91b0b4c3a583712102084ca46564b8dd61c72b24c67b0d025702b23c67b0d02300ab22cc070cee303ab21ca350cea28f2b20c2c304620962b1fd4db0e3558f629d8722ac771b9ca7f56398dce1c72829c0ef20a558de3af832eac6b189435556338c4a1bb435556318d6651c2b17c36907593bce15c8ef287bf0f7c2db84b6ac5b043c0194d6b8d6635aab15c2191ee158a6312929d88821bb494e56278dda19a27bcc01d1ef158963429060ac471bb4969562181f207b2aa6d54d0065536e28294daac3f1d642fc8786ac3b0ce4129561b8eae1bb433556198aae5042b0bc2d705e15856073870f2b95584e30181deac23017c07382890f65583e3408a26ac1b172c92c4eed80963bb286fc05521bd582e2a78f090ad6016c80756098c324802b03cf0900b615aab00c6b70d35551628295ea9cdf1894aa24d7bac0239bc6bd5605821a04442df56038db61afab00c18b1af557fe7c386531e3d57f63048363104d4b3684192ccabf70d8c0f94f2f8ca60a5c7974b638eba50fcad1803295a32d8c568837714bd4b9627792e4abf3037403841ab835603b43db55f78df61bfc2828786abeb0cc4af9c23504a557c6a6c8786a4170fb431b4fb5a416182a799c68120c13cc619883c89b033604798864f1e65360632986511f6935ee6c081851af539be0c48e6e9ce7062c0c48e72abdf08644c855ed8432251aaf5c2af0e0148ee0b1923a9963058c0ac8cb09957058c0ac8caaabd300b409a55e58c3e5792af3c10f02695796a9e9102abc746ec1364d278b52349a69ecd3d0b5234e2af0c4fd2425577e1ec8420abbb46ec7e155db884200bc09a55d9818203542a153fb89e64feaae7c01b2b9d575e02e8033081256a2aeac63f2b51414e1479052aba7355cae8cd5104ee3552ae7c02f08411e4e6ad8d4b1a9a354c3c98d54ab9b00c401782eb219905460a88d58ab970a2415f49e1943a07744f055c981f206f40f94fe183963f82ae3c04d201d5716026813aab8703e40f955c1988a300c2c88c62a443194491087df106e1a2aadfccdd086256f600795bb80264162adcd5b916aa075c4f255b983ba0754512512d88a644b2adbc3d528954a3e030806306114a06940928eab6b12a42e155b38bbe16faad8c2ad0df9444602e9111043d56be26f8518ab5b153c208856aab5714ec03b8482ab53017410f55a78a6e182aad2c5c70b79568e31384430cdd56863ac87830bde567e27e84aeab3b1cf439b8586ab33189433555979f9215aaac9c5470946136296bd32b0dbe1aa2510c387079127764ee95992b26288496b8a230742565c3408a1d24ba286a96bd2d7066e1dac50e87330c86286c10c86751e09564e3b895992b36286c10c9592ab370b2492e87230e3a190c32484f90c3e1c14a8082ad04aa014423c8078ab33084cac955978cf60e82acac55b0b11564e1af909313a1564610b9092a6233ffc988558f80ba549a1ddc5ef07753b9e12e827b1dcd563632a86511f2943e607790f88f2b0f3c0248794a0cb06fc83250d580be4352ac5c4bb07f1488e2769222ab131384911510181fa019c0e69100ab0f139c1e8842eab0b09c4136820f0d51560e26687e6ab0306dc0a2557f8c3e1aaaabec6dd0e39) (q (ReplayFast.packedGroup 6 0x93c64e91a719de0d7447c88d106d23f147c38e531b5e3c7c77e83d10286326a653cffd1972329c4d688a9010a022465d88d1011e23e41b482b91e6e3da41268d8899770064014835f0672087c65d4cb98192031c85980c7004e053c05e80c9197233041678383011d33060638027029e32e44d68757198219b433787811095330e10f961c9983091c1208cb5070632eeaf78ef311f132d606480c7196932e63ab86e30cd21ce42c44cb5811e0e72656c0c9018e42ca653c089115202146778e2311f226cc1b88ca7048a09046ce4ca7a7c219b264ec737259d16c63368089010e0d7496885b09313006405e8079018e021404381a521ee570a3dfc2771aad125e6a886351ab90de681b80df092e26443df89ad0cea267c3af823506f11efe06f8497132226cc0458027003202243df86931cde1abc4cf87390cf2249c4c488f9194e260c64e81dd026a546c1b088d0994f022c0428089010e47cc87b85371272092c122824f007257bc6c384bd1e05327647c80c7010a021c4c195c303ba06944378125272e353a4c4c02700320b2487b8723130611e490e856f10eb164c4ac47bf81be125c4d98089010e269c3df8875266e23441b7808701124cdc46880190052087c04495ef04c63ba243ac3a913220324063808b010a0064014917510de57bc10f88751272135c7ee91dc90eb022c04280931b164b04248968712b11efe4d380df092e26cc06580c90032022401488f906be0b2446882632bde087cafa899f0e0a1b1c7784497a06e125c4c489ad1c46267c8e989a706f623443df824510e91efe81b8989135a264424b8e23133e19e4493905512720dec46891d3134e3274042808904c61efc446c2411119327612388749313125c1bd903711a226443ad80890cea267c69c8cc9134e093c12683312bde23e413182b91dc9125e81b8497133e08d433695610f021ce472b449786f626444688675135a474c4d3849710eb098c4c88675135a19e449387bf127214b4b18871a8f7f208cb4487be9047022c0448f5b0ca63c523dfc4b9132200ac00c808912b210941f88f550ca63c4224bc0850112091c122824104c622321bdc089010e1efa06fc089010e037c24b837b0f7f0e4c99b437b892e037c4118d2d01120dec329864f206e26444688675135a474c4d3898910ea098c679877105ee022c0448d0d1a123444273831f0f0232bc6878109035e16a42ec87bf2b012626044808704c6331243ac33d28e1125e06f882306f6125c06f8d2d003200a432788750cea40dc4d6898905920cc410f825a931326cc46888f911ab0dbc825449781be208c06480c70112021c99b835f22ea0dec24b8875a06e264224bc0190052087c06f80c7017a02140438679206e21bc64e95ef124e33046469685030e07c4667437ba06e267a06fc8231a5a037c0b4865313124f7c44e4169819200a411d80cb018e02240438cf3198605a43828c870e7642cc67c8cef06ba0cf4457887506e223520b4c0c9005208ec0458cff01123224681864f0d5a265206fc0c9005208ec04580890ee2037c0b48cf319fe322468184e707a2193c14a86d91312265441d9177210e2664341843081bf037c0b4c6531da6267a06fc0c9005208ec063802701be053c65640df819200a411d8771092e34043c0808919e6021c6618cf9067a0a4c0d78109011633fc2738085191e1dc403280c7017a01ec65384492b0e201c40590870f861fe4844816906f6037c0c183a903d63342653c4591da6249a24bc087198606bc0458cff07a2139c01580190b5217644158829210e204421784970892113c25c842119f5321e04580890d5d25ae8f280c9005208ec06580890d261c144b58c871912194c44e89a106ee2312644ccf30d2a340a643cd090d2a34c24b5c0c9005208ec0458d2f197233fc6c082fd1139208e06480c7191233c4411875f21650de606580c906f1208e653882312d60504425866f19e2322406480c7190d329e6448cf10192031c04580870b861cd439c866f190f08d4859496b92d6472c411c8231912032c06385fb1ffa1d7491f8991194e321a411ccf1191234b406580c7005600642bb91cb0bf63ff42fe8991194e321c2b0856b1e12108486084490116168c41188052b0e348a653d1f3135a1a0c493852b0905321e696802b003210942408459124d25ae6788c8901160224043896b198a34346578d0f0b52329a4b5cc87191233c406480c712d642cc04583131a4525ae6448cf11a5a25ac653c0c9018e42cc04580870ebe0c4c18f95610e7217143b5896e92d70f44273864b0192031c0438437101a417485982f7063e25ac66185a91a01321e6968cbb011632e41e88087194e13b42d48085190e192c693849d092e12e425f879f2d1632d2693c4ed24d2204a678c79f19e1347e40781aa9a3702246834cf19912192c696808b0112021c4d98cf11a364cdc4688235091a23e41b78d2f1a1233e427383d121061f5268dccf1191226cc3258d2d1152123447c8371011634bc1e884e7011234240428437101a41743ea8cf9047e090c6c44cf1991226cc678875f199133c64548cc719de23e2663c3711a3d32263ab8c891c463b4c6638cc9193a33be1af808e999308d4337873b064d331e711848d193b23e44d680c9017a006401482cf043e57bc15c8ce6891b0cc41af848c9937) (ReplayFast.packedGroup 6 0x9c00c802902861d7c11a92292bde087c84988d106c221bc09a81eb02d1050e06f8ffd02861c1c4118089133e2354318967304be22744d382b110ca2344131837905021c64130845d08de3d7246acffd0286208c0458019011200a404389912bde087c4d089a723a626cc35686b311aa234499b8367209526867fe88230112219446882631dd6193ca3848658112021c432489d9ffa267c1d488230c6259cc4d3825f0562090c44e81430e0e037c044828104c211747a14261806e1a44afc88370f45097e7fe899f2ce6269c30d81431046322c46882630e3a1acc34d41438752208c06f8ffd00be01bc06580c9017a022c0428089010e26b416782b912d6267c33a89912ce6269c37f86b51f063dec79f8e971b5a050c27383d104c6097c13080dd006e4a5c4688e51063e4cda4b5c01900521d7c11a922924bd22361b0886e9047037c7fe806f104633bc00c8027026a031c0a780bd067207ac91b482381be3ff445480c7004e053c0648cef11f20ce4411836111a20e741b48ec102ae394a411c33911f222a40638027029e208c1b0819f11a20da472981531c11208e06380c924ed05a60ea81251bb9037e0b4903701bd1dae8e685b1881a47721bcc8230ca2193c78940df81be1dac1bc96730112269c4cf8c8911f2223464788d104c625ac4d087230b6209347ee8648991f0de44cf80df2ce6269c3b5816901960224043933706f642f44d986c71916050c15c89ac911b322447c80df0ed60de44cf9673134e032c06480850112223437f89ad0d6a0ae479f8dad1a3a09ec1208efa911b037c3b59673134e0de40b48c8b11a2098c4468c93047e346a446c0850112091c4464c8b81960224043933706f642f438e4c8981be59cc4d3816901120d7c19888d104c6341c06f876b2ce6269c1af88d104c60de44cf80cb019202140448c890482322c37f89ad0d6a3cfc6d2827d1de1322e3248fdd0e45322606f876b2ce6269c0b4835f11a2098c1988379019603244d08ff10e461c148218389079257f419249a186f2267c06f9673134e032c06480890dfe26b435a882390463d7a3b5c37902d2037cb3980cb019202243b5833306be0b244d3899f11a21bfc4d682630d6a34447af82451047194c78b476b8ed6037c0b4903706f2267cb3989a70196022c0448087047a092c4b5826311a24cdc1bd90bd136636043638c890ca635023b5c0df02d240dc1bc876b2ce6269c4cf86430c921ce488b896f134224e42488823113b098c4688361113926868f9840d082e260c493858f12b1208e04580891a1a0914411489d8112021c1b28865a66e0dec1b391bf13651dae06480bd059d16c678786531e850de60b493bd01bd05a606f837902d216c4125925c8b631dac1af85b124ba08f4660476b811e0324063839d0b63032405e82cf24ba388c1248cb9115223e466389b282d30de406f9673019202140448029047616c4677886502d21dac124889d191e25ac13d8ceb0ca6338a4b5cd0b0ca633ca44eccb50112231444e88eb193226520b4c865196a037c1bc85b12ce6032c064870502d225acb3e486581be0de467785b10112021c43289a106ba1cdc39d93dc90cb037c05e80c906f233bc1b085b1005208ec0638085004e006404383a50ed6092409a81eb192e23ac4328c8b03aa328264bc0850112323c64b86531a1609ec6754c97811233cc13d8ce28ed7037c1bc85b1019200a411d8ff3133e33dc3298d208b63092c12782b119de190c39d87330b621dac06480c7073a00a411d88a911f223444cf83692bfd16c606480c70112021c1ae8367074a3fcc1d688f886f3037c06480c706f216c465a8c9719360e0c8594c9b8192031c1d28c9b194e3fca64dc0c9005208ec45493c32c39325e2d880c9005208ec64d8c97133d326e7698c9a992f02146618cad191f325c3298c8e9987345c3298cf4995b0224656865304f233ca656c08904f2342a64dccad06f116c61bc80df0192031c2d88cc1193642cc65a838311f23fcc11f8c929983032406392290eae42ca2d8c0df0c3a0de41b380c9018e0ea41d287570cd219bc37185b1048e3fcc8b489ac8b63037c1bc80c9018e0ea41d2861d0eae19a43718cb90b61324e0428089191b33944ccc999191a09dc649499984f209ec67345b1810a022445489ad05723414649827b21010de606f9673011233bc1bc89991152269c47c89a10b62326446845b1ace6021404485b124ba08fc6838c9504f2344a4d0c0df11f222a406480890052021c4cf823b134223441ae873b19774f0c32149a199760da43298cf89333037c1bc8cef133232e44758ed302d1266676980df06f259cc06580c919721c140b4871d133105a606480df2ce6032c3828029047605a467e49998192032c3828999134222744ca86b706e234c24b5c0df2ce625ac0b48994997702240438d0b2d1a332a0b4c65302d132e630e87510cde4f9c92e43799ffa0de2653c24d21610de6064802906f208ec64dc24124b90de667788a906f2267c30e927886f323e404480872786329c1b488d106ba1cec32141439e3a194c7bd40df8192006401480df06f23ff40a1823b193633bc6614ca7810a0224aff824d1b39326e7fe8143133e0324014823b0496093caf78eff0ca63b820a1c0c7004e053c7fe88a90116021404480870c9632e4653824b048a))) (q (ReplayFast.packedGroup 6 0x216c4a8894126aa552c497893b012647d21b6c599128d0486013801902421dea094c41723b9048603780390cf600940428087034a047c1b082f105aa0bd446293d5098d00e6037836d0b4224846a3854f082252644c7402580de009401c8121025216c42d0892082530094090803900de022c042898f0d0a2484094889d12a90db62cc8954824300e403786810d0e19ec0908917025244ec4a341298b3201ba090c5b11236187432084170b32242201cc0252396073c03780c7017a21540f58039023e0d8409086810d0e4a1447388d902563e6c46f412181160214044884d11e625b449a88cb076604a4090909305660adc1d7827704fa08541b684891b4100e60128855018e02f40f5803905e20b541b084c68073009442a91cb039e00e4432886911b64a1449a4869ace61244476928513492196470928512d900e6b39885500de00940458089010e21944d280390cf60bc44ca82d3046a2282432c06f004a21942cc85a112aa56b44904865804a031c05e81eb0192022c43282cf033e381a432c70b25dd215643281e7111a230400c8027026a009403791eb1f3621a4343812510a921a6092886891830064013886503ce04d424683c5010a35640448dff04f23812446c019004e21940f38135004a472c043888d12da21a4092848d1bae059c1af84c6911b21940f391cb039e01bc340886112ca049481d835f118121d63a1877690cb031c05e9234828711049de4025818e02f491a91cb039e01bc06380bd011247cc012886503d6050c158887506c20ecc47388db0cee23ac737808b01120ecc47088e7115e23b410c91e890eb0064014821e8287009400c8029043e031c05e886503d6067c06380bd10ca07ac012898921ee096c03787630672095411a81430b42245a432c35f011e0b2400c80250052087c05e90f700f20cc412d4025804e006401281e7026a0d7c0478865059259cc8f980cb019200ac00c90f70e3a1c149438e7c90cb410c30483c50e4500968f980c7017a07ac01283612ce6472c0e78865292e238445788ed0922098c8498b510d3d2196a4b88da804b031c05e81eb2ce647cc0e7806f0ec6032c012853721ee430c1588e7d08220ecc2cc88de898f01bc46086811195050e03786850cee246a037cffd00de131c44688d110de260c042808710ca069408f836311f207748189397028521967fe84c710de031c05e806f2bf5131e7fe806f098d196613188d0898f260c0c18027003204d4784887487630f8c6a343a38116021420684d484bf032ca91413784f609e46f4406f9ffa021c32c825f026e01bc43283a323e624e40448e6f134e12441d893cf124d0e8e8f98939011239bc4d388d104c6131c4b78491296a234447c80c9018e022c04489b307460dbc7a84865a3e624e40448e6f134e0214043836310de024c1af88d104c635e40b384c712dd1dee09a8f0880df04dc8f989390112097c73789a701160214037836310de024c263896f09223684131835f11a1131e043954a80df04dc12f86e3136623e48f98939011239bc4d3806f0192031c04580870882552c493896f09220ec446883a306de098c7a843b186c221bc04984c508c2131a1bcc389230904de1d8835f11a226b412f806f06f20d9c8c2886513660d8c43789ad01960324042802700320224043869304c61adc3808e931b4a059c0c4896f1c06479c09b437987620d8c437808906f20d7c468825f010e1dec96991ef07121bb44b789a702ce3a1a3bdc3b106be23444d6825f00de1dec432c9a72ce626443418441124d1dee4d689b3019603240458089010e1a4c13186b70e023a4c3bd8f66876326b412f80cb0192031c05e8085010e23e404889a710ca0d9c4b589b30e0245d435b886f059e0ae46d68e97030e0ec24b5c37906f62344432836704be024446ad50d134d219612f8379012223e40448087266e23448c28864913b102c26c4865934e26b406580c90116021c4d987010d6e0dbc7d68ea10ef71adc043877b0b521966aa5896e86f3097c454837901be1acc37689b319de19621bcc9ad019202f467788f9059e0ae41bc8823a30a0d9c8b4437991f2269c45489ad0196032406389b30e020e9435b83711ee9097e06580c9133e097c1bc89ad0cea2644b3989a70dfe1ad40708cef13661964454437984be22a4037802b003200a40139219011602241bc91d30d5a26cc87b86b3059219669b888f886f347cc49c85371152021caa5896f133e032c06480c70116269c87b8491059223e48af89b3074a1c141b886c71f59097e043806f0056267c00c8029004e4864214808b0112097c8f9893906f21a4cb3991d3190e1ab44c895ef1366185487b86b30e920ac432c82850c76088425f803886f3021caa5896f23e624e44cf89a709222194468826184c64b8a12fc0870196552c4b7899f019226b433a89912ce6269c37f86b501c226cc3a4861b04be2194468425f8116022416a826323c244347b34143810a02240438d75067a35fa06fc08b01124852037c0df00de032c0648ffd1046050c47c833104be1d7c11a896b199219b416483890345097e06f8ffd1046050c47c835f11a20cc403780190052267c12f82c904b6087cb398ff1134e1acc8ed425f9ffa267c0a188f906be23444d68675132259cc4d381698c361ad48ec41438752208c7fe80c7017a) (q (ReplayFast.packedGroup 6 0x19542779087211e10c4656c013243d323e26593fa8da300946b3468f815219443ea87df0ffa1a3c34986951ac2323c808468f86ce1c2c328802505163a5436884ef09ca13c46af8d631aca01b434781fd1aaa0a9c3f09101194f353c0b18c848d1f1c2c328828b22121f7c41b90390d1d3266145905924aa07f46a888e7a5123552001c6510006239a647c1a7016e323c2838c9b0fca353c0d481ad1931326e27d806d0e161944145914d1aaa1f543ef906f04ee1ff43cd8d510da61a4c9cd84cb1aba1b346428c97849a3562647c0b71ac60cb46af8c971936323c6ad4c9b837206c464ccd650b76353264bc3db09f61c2c7f484b709721a4c28c8e95192b20bc40f4c8f9ac60cb46af8c8f1a9a06bc0d98c939a9632462be8d64991f16ec6b281b71a9622569528d588007000c00688949917020c26f87ac99132bdc6ac432d991244dc3278455051e1c3407784e100ca323c218880d210e20b4417881b0d161a3c19686d70a36373c6459088991f1c3414780ef0c9e11542708065001e10d44069087105a20bc40d90890d1e1b5c28d8c8b86ea173c81c4c898c9e115427087ef210e10d2643c23f1ab1116622c8d6695ef069c57b8d4f2292044c6a681b3036235946ad83bd1daa030ca63839d0bca0d840f74af7835254b46a64941a43e357a41ec29b09ca111c2be864b1aca1dcc0dc86d7233e209441e443981b239548c984f70e410f76165872301fa096a105d41d03f71684a7a40c783f63ff406341fb83f61994156850310c6111c01883dd04761abc1cd8704818f07ec0638665055a140c035843904160e6c38289410e72155c2ad86af1fd22bdc116803296a3027426d4af78a5a103c03a8484928307ec0e687a1041707ec0e681c904161d644a08ad18a9e161a567c5991be529365a685911671250621c8665128209147ef872292834554016801d027601ac06080c703f6140c10594d9067207240df92368417140c33282ad22aa082c0fd81c5039a1c1435789410a5a39847f4494183f6455410586650a060ab438286af005a00740e481bf0e46090c1648245073e0d844a0813d246d26ce6bd91fc934b4c9c5ae49a195a22c541b48abe933f2b441b8836f149915ee37e825a83f707ec4a0857a9277335c0ad8e2e8af70ab433281fb07b6218c281961f0e0a1a8449d857a93335194a8e4995a8ca263e4c7836f11820dc4a09498fa9ca16444c4ca5b06ee2b3a4b5cb4316aa16445b4494782b605840b18dc89277031c03586430c82105437e823f1275250633288632276153c7f490f320f617c4209960502e204d249ac93504f609dc6b849359ada09e471c457b8cca07ec43183db018e01ac49a81cb0be215d42bd8fe90a5a41541218245090a103c45e8940926b07ec2818665055a218c06089350e46415423b8fe51fd258640b887a122aa1bf400e802d027a027c0b8894692ab2d0409789e2928f04dc9028955128e05849338c9092ab05844cc49479dca3cf431a8f38826f04dc6fe8d5504fa379a09bc1372ba524d61218935029a56747fb4935848a07ec33288630e321214121823d22aa007401689350972133c224813b128d25462c0873e928f251c6ac8deb04f637fa4a3c9471b363d1c7a48d07007e17fcb32494782c233a413d8c94928340fc8aa493b829a22f6a7c8ff68f4305343cac7610b0d12fe3ca8e1b097e358a3cac4c1097635820fdc665055a140c383961f0e0a1abc39c873b0e660f7410584470476112417b814d1fee554412182470e463f942c381c1038e07ec3ca88bd1d5a33b401e87a0917b22f468682771a3122f649d88bd1d6924ee0ab8e4f04ee39223cacf0b1a6a250476541fb927607ec3ca89411d6609dc75b494182ae393413b8e468f2b32ac75541fb807a07ec3ca87a1117b056c45e47a181ca01c43d087f102ae38e480f8e3a8f2b058c75441fb807a07ec3ca80e500e21e843f881571c86407c722479582b638aa0fdc1fb128222f43ca82771cd924ee49d894d128e09dc68a494d9956333a4a3c1fb128232fc65487958106018408487b9200e1e524a0c277196124ee6698159195d24d6018820b0c861092497c4e10c0a114c28d491b8bd2464a479c05d084923b602d813c91d712ecad748e785321eb2470d0af0a31237e36d959891b704ac50448cb84322a8a460c36f06e2292245ece2d04ee389a45bc11902f522be07e956e91430dc4a87489d95262bdc1b48b42911b54f4434c6e10e3921961b1813890b703ec028807890ab39e420e485384363862426c61b23d916c62a78dba898f497411d825489130f8c7de43a3846a09621b6c093025e064a090cc870e72445a037c85311da238446d88af04c6022c0428089010e024c6d08d790922059c46340398a5a0e8a012c03900de0484012836d06c2021404381a5023e167c2d08489214e22f2244cf91214e22ca1b6c02700321dea090c019004e04ec0908025010a021c0d291eb00de0db49e995ed05e9048603780250032009c09d9673010a021c0d291eb091204842cc885a891316644a84121824239acb3980cb0192021404386951bb60bc439782d505a60bd4109925d0c921c141f18567116e0dec444412181160214043908b1bb100e603780390cf61a1c3408025010a009c00c8087024204ec0d291eb06da59cc0458085010e16642cf894d1212) (ReplayFast.packedGroup 6 0x1ecc41c8825102e145c25c8fe90b4a17c42e98d64908f089c6af83db1a56354c14b82911ab635540e281cd255512fe0758d631a56354c03181a701a6358425f83cf0a2e206c40c88171002204441c958b09320a446a886931bc63552344c2271abe03540608447003e01e224bc081010601fc6aa8d611a9a1a940e2961f0e09089e6958d53044e352c0e48d5b052e03ac6b181bd1a9e03b424b8c8508ae13843c686551ad203ac6b182271a9606f46a780ed09c2070c6a6807f034e34ac6a980630392356c14b8839102e072c6b28603092e321422b85170972341438387b3104a0354069864b0e061dc42ea85a50b52358486a9213007a357224bcd2b1aa6018c0758d63044e352c0de8d4f01da13840e18d4d00fe069c0e48d5b052e422484380c1092e01e40288d5d089644aa24bc0eb1ac613841138d4b0386353403f81a71a56354c03181bd1a9e03b40e48d5b052e1ecc4129089210e072c6b280d501a611246828707233e10d48d887710c961c0c6b4422781d6358c24b8d4f01da13846958d5300c6069c3448d5b038a353403f8847044e42248438cf10869089e6958d530516355c24b8d4f02ae089a423cd2b19da354a344c0eb1ac6125c6a784e101da34ac6a9829719da1ec224bc0eb1ac613846958d53001e06ec0df8c851a9a356c074884681d703ac6ab8d1b044f335c64240eb9ace346c64287bb1a9e34ac6a981a7051603ac24b844908ee11e46af8d5d0ca60f34adf8f63044d125e06086892bb234ac6a98d671a3632140698fdd00f2460c24b8649003a007c6a8891504ee355413784d90d4a1a9c6b494cd0e16318248ac64b0ca63502344cd1b190a1eec6a780eb1a56354c1458d6700c6069c0608707192e354434481f91fba01e424b8649003e245469e87ef0fd6423c41c9109044e192c6a0cfdf1abd34f66a780eb1a56354c145901f057e356c0ea81c5034a27b2344c7071a3632147ee8d67092e34ac6a98d5103f20ac41298d1b190a1eec6a780eb0516359c0608d5d1a1e113c6aa8d5f00f2007400f8fdf0c9644243ef908f106e1fbc344901f057e1d8c6ad83a91f860e4419c4d358e32151a698c299000534be8dd8274844f02e46958d530ca613b41138d65039607346a582fd1ab534b613a84b706764572695cd1b1a2d349e07580e71a47353c3dd8c8499370a3c64d4cbf997e356a056cd1b190a1eec6a781591a9635640e18247049e09346a68d531aae35440fc80eb015a0be41784d1d904a202a68dd167037a34660b18d4e9a2f1ee46424d139aae34361218d5899371c2c15f468f80da009406c914d050e0aac1508d551aa6355c04081fd1a1a442407392250fbe1a3c3fe846f1d2a358c34a8c9b1ac1173e14c84dd0a0213d427d86d71aca358c6b0846f01d2322c2e7851a9a2303a486a4ccb81fe444a475c4df079e126242ccd5d079a21623dfc2451996355a3ddc00f0f73091c6ac47938e1e23aa007cd111aa6359c01280f900ce344c6ae8465001e358c27c87931abe0f343dc8d551d0a0aa46ad87e1222635946a584ed05fa3cba3dccd531ace1e4c6af86531a26357423292cd0fa91e4e0078d6308ee1efa007cd111aa6359c01280f900ce003c6af85030f72355414881fd1a2e036488981bf0376352c6ad8d4d0f260bf43dd907f0d26192c3b887049a2f34441518d571a2b325c68747bf9aa634443dc8d5501f2460c6a88d59049e1efa688cd111a2701446b380f900f23f7423a8d63001e357a688cd671aa635a46ae8d1308ca325c6884d139ace1c2c6714d119aa2125c91047bd879e562a3dcc50301f2019c0448e850552356c06c9113052e06ec6a58d4d05fa1ee43de905d24e633f2686c0250ca619446af90f11ad120f619e816e8fbb35a438684e501de192c14380d7088220f46a58061036a1ec46a982a50cbe35548dc882f0da61b5c34a87731ac2359468691468f6306d403082fd001642243d8908f002208a2005c00b001a1f72687c2771aa120f6221883c9a1b176c83d879f04151eee11487bb0f71342e386932e9a13352c18f8d5a852b031406080c3017a0a546428cfb0f7d0a563328d5f1ace036c01d845d00e21e6c3df81031ac60a5427084e51abe19946b442958206358c01d864b052a0c2c6af429581fe353c06d805f010219946b4829502ae20e46a581ad1921341e0a78d4a8a3b06dc0d981ad1a96353428e8d4e9a0b138c8694ca79ac61f9407e8ca69a07356411f8d509a031a4c13a4cff8ca2359a67ecc971aa133ee03380fb01b133e60408293211133d6866914099e7356418a8d4a99e311546b34ced8ca6359a675c0f90fca3214674c45319cf00ec672c0e900e1333e1468d5a801f009407c845300ce13840328ce5001e0f446b08ce7199e13fc67486531aa60ab406c81a7038206fc6b28d5b0bfe3fb46714ce988a6138421a4ce599ca339e6b4832d19c5339622984e1085e333e01280f908a6019c270880d210e417440d8ce519ae355c6678cd299cb421c40d845309c214146b285ff19a6338e6ab8cd7849e3562669c0ef0e1e146a667c5ff1aca070406c828705520ab46aa8d5303fa194c8844ccb865a359a663c2a909fe1a94258803104dd331618a8d58998713bc21a48598c9e357424b844f227221643454cc18c9e1a548db43df89fa0f7a65fc3111ab132e60409262995f)))) (q (q (ReplayFast.packedGroup 6 0xc4c57b429589ba05446a980630226353403f80b900361ecc3da90890f6e41cc82e9087102a0a546b482ff09f613cc6af8d630caa32b4180c4dd018a10c4420844900f2321217fc1131a9a01fc05c84dd02a2354c03187b320e61edc40a82951ad2422484382f91ab604140168d6105fe09d419d91cf1aca14046af865507a2116421842ff9ac235a426e807f0172018c3db88152112421c3da882f0d263c0417f85a91aca140427b8d5f1ac619541e886d30862143c24c42ff89ba00bc00d849d09360f441e784b91abe357428084f5084235946b184751052321214ac4dd020a00b4281850509fe357c6b28d610b52473c1e8829485f305446a980630226353403f80b9020a00b40d8830106461a2483982f909ba140c28284ff0f6e357c6b28d61102a16a48e783d1067a199c24e42f98d1241cc1808323022635340a88d53022e045401682f90c9619846af837f05fe35521bfc1b10172041401781fd067a32e43ea816f09ce1f5c2d28d6120f212dc349826485ff09bc3518dba85f3009c010800f01b21a2483983010646044c6a681b102a2354c08b8115020a00bc01687c70b020be46b08cbf04de3ffc6aa85a510790be601783010b020c8c0898d4d036205446a98115022e009c010800f01b21f1c34487f920e604140168c8904de1c146aa87710efa0cf41bf873f02de0bfc17c85aa9913018c349857f0e7e1a8c644458186020c8c0898d4d00fe02e40d881511aa6018c0178115022e009c010800f01b21f1c3db88150d1241cc082802d1aca333c6b085a9239e0cf46aa826f0d461a4c39f849d07a216046af4ccf9a9a32fc660c5bf096d32fe03186930d4a32268488d548f8f1f1c6b284ed09d2357c6b08847908e25423e3c57d1abe13846b187c709ce35823e3c7c70a6a481c2bf873e8d130c0419181131a9a06c40a88d5300c601fc05c8021004e003c3d984dd01b21a246b28c8909c2329e2be8d5e99130c040898d4d036201fc05c81511aa6018c19187b3004e008400784dd194e03623e3c6ff0e061a843dfc77d0e7d1a262718ca686470084013800f01b6125c06c84f91ac50c060898d4d02a2354c0108027001e35a418080db092e03646b184f509ee13cc6af8d651ac216a419146678d2609bc6aa4323a366347442443019ad2044c6a681b102a2354c031807f01720c0414887b32112209484383231abe195421ad5bb086d0c8e0898d4d036200bc0108027001e15f46b287731092467c2d285a91ac635848d1937b1fd10c063ae864b1ad2044c6a681b102a2354c08b8115017200b439f862504de355465c8291822a044c27884ef1aca40546af4151998a045c08a802d047605446af865f0cce1cfa0a8c117022a00b411d8cd71ad2192c0898d4d01720a443dc8c8502a213bc082802d092e358c27984f71ac235946b383d10b5211742188cc1100e35543e18811239e0a5624e833b1a0105463dc815119090a4608b8115005a08ec66b8d690042009c00780d9052232143df80fd1ac50a460138021001e036406d8117022a00b411d81131a9a02e40a8ccd71ad213bc325807f1ace11746448300817300b41438291064635a43e3823b0172352c08a811719ad02e601382870042003c14a83231ad200b414887c704761bbc06c8d670c961a246af80b902a2321422e8157086a35646a7880f047e1e8c6758d5082a31eec12381511a9d1f1e1488d0d1aae0a3465f4689852a0a443448d610f8e0c8c6b447c7805a455435094e886470c8c148468985221a2465f82e5052a0a6c1498d691aaa1a8ca824689890e0a541488287005a08ec8aa86be852b0a4414a8d6906470a3c68941458d12051214ac291050e0414016829509f2140c28284ff1ac6357c6b28d610f8e08ec17b8cf10646352cac08689a012561a191c02d05220a1c3e3823b022e0c8c18f8d5b2ae61a223e3c2950a06357c27f8d6107a214146b284f91ac60a4405c8105005e006c01080270c96359c22a8431100e1f0c3e3833b280a473c66b811b1a991f1e14a86f70c9613fc6b085051aca140c6af8291050e0414016800f04ea35541498d5b074e43a417b87c71a950a5614882870042009c016800f01b2333c13a8d550512355c68282951a05341616586fe999f009c1438021001e0364148802f003600b4a02855b19ae08ec37f870505960e4c6678d5699af19748ce434b9f960d72148cd53052e0a446ad8d550696354c14b8d5b052235540168fc2922b1dfc351873e912b1e0c39986a8908f13fc35091aa9053017c27185c7092e003c8b38163112a35646a78d4d06260ef484b807f005e041476a80c301fe531c1ce8d570ee20cec8cf8829104a1f0c3d99611239e0a3c6aa8d61255635a23fec1b915ee0c4c6ad47ad835a34122e7c651053244243ef88210ffa173a344c2931aa912fe272829b211110a6151909c844f1acc214866c81d70904ae8400f9a363214007844901d6358c060807900a235742308d66801f03ac6b1800f09c635940e58d4b038202b60ac8d4e801f003c6a780ad1ab607240ac8d4a801f03ac6b18497044e34ac6a981a7001e06ec0df8c851a9a356c03f82970f59125e07480ed1a45089e32582271abe03ac6b18d2b1aa603540698d1b190a1eec6a7868908ea359c6ae86510c0a35a424b82271abe03ac6b18d2b1aa6018c0d384bf108e) (q (ReplayFast.packedGroup 6 0x442484782770fde355480f82a71ab516ae6b3802500ce02b46b180fd001e16aa17ec2fd1a0d14760568d6301fa359c0128067001e14746b485ab89f203641548d151aa914766af80ad1ac6359c3858c971fba2162056c0e71ace1c3c3dd8d4f015a352c28e85ab1abe17143f9882108d6408464845c58f76353c031901f1ab6425c6ac45ab8516138422a865319a6206c843908f1fb1160627f82a319f514763dd86051a9d13ae270844b2239126e6b484ff1ac214146b28cf107a2020c032849709ba081c6aa828920da10dc28e44359aae10d40ff82072ba110d627d8d610a0235942818d691a4e018c11d84371a2e11bc21a4437836e06e4684443580be020c14784dd1a1643548b5803507a6400a218c03b01b601c2104c209063a08ea14ac28b00c6003c846908f000e0a548b3442999a6359a1bfc61f0c8d0c8e6428d271aae0a8c14f829d1ad2354c6aa86510faa1f7c40783231abe11748d84323990a349c6ab829f1aa60a8c6b48651053a35543ea87db104a1fe41508d5b0603459c031800f029e15f417b8d650ee6435c424907f0676169418042ff801e036c24b8d63004a349c6ab84291ad2210c06c8d5f09e60bfc1e88d608603411c6a642ff88ba44e217cc1ad23510a5617b814e8523040c2144227a06e082a0e9cced02a33374ade843681d71a9425b40e78f72354a031c0631a9602b40734007930a001c11140e7990a018c8b340ad8f7602b2072d167190902e66868d528153140427d8d650b523582031c0b9020a00bc0898115022e353403f80e50152039c6b482a3055e0aa41568d571ab635546a98d27067a018c0758d5f0afa35944238d61239e13a483540eb81ca039c6b482ad1aa60aa46aa81fd017203ac676910881d703940738d69055a354c03181131a9a0abc6ad82a91aaa0cf40fe82a31aae349c05480d700fe02e4082802f0fae423c83c87c3211209940b784e70d2603aa073c0e501ce355c14e829f1aaa354c0a887d703a6192c3ea41d382a21f5c07280e71aae0a7c6a9829d1aaa07f44a080e501ce355c14f8d53022635341508d5b053a355419e811506ba1acc80a8d431aca359c3b98651162905460898d4d01ca039c6ab82a11ab60a746aa833d053e354c0fe80a901ae02e4082802f20f21f0c132816f0d261a54075c5a5096e3582073c0e71aa603ac642805f0226353407282ab1ab60a946aa8d270152030c03f80b9020a003c14887b520d21fc40c1815102c60ea40f58d4e82a3349c64d8d6681d703940738d53054a03aa073cd270152044c6a6807f01ce35942788151190a33fc693925519f905460548151034b11c46b341519a62359a073c29100c6349c05480e50226353403f80b90f6a1fc482e80e71ab6054464287bb1a9e407c3858d6682a302a403181131a9a01fc05c90890afa357c22d8cae81cf0a9c6aa81fd243e329a054c0e50186044c6a680b90042009c05481b3035206c46b28d4f1ab638043dd82ab1ad232146a9857d1abe116c97240e5822635340e98d5f01ca06cc64840e5804e008400780e501b206946a787e501ce35a46658d5709ca036c17c8d5b02a2354c0898d4d00fe0a5464c41a581ce35a414881131a9a06a414a81a51ac2039c6b480270042003c07280d901b605446a9806300fe02e4082802f005a1ecc3da9073105e089c65c86d91aaa1a4c696429581ce35a40a88cff1aa5089e0898d4d035205446a980e71ad21dc467f81511aa6018c0898d4d00fe02e40138021001e039406c80db0f6641cc0e98d5f034a358417c8d5b022e0454082802f20ee32e417b8d55074e0cec0b785a5096e1a9c4a841d381ce35a40138021001e039406c80db02a2354c0898d4d00fe02e432a84ef044e353c0d48cdd086906960738d69004e008400780e501b2036c0a88d530226353405c84eb034a357c32a82271a9e06a40e9422781b61eec3f2845325ca32120d2c2270ee2039c6b484eb004e008400780e501b2036c0a88d5300c6044c6a6807f022a02e480a8d6503660692113c0e71ad213ac0138021001e039406c80db05f2356c0a88d5300c6044c6a6807f022a02e408282271abe052c80a83a71aca0cec0d9906b239d089e0738d6902a2354c32a822681cf003c17c8d5b01ce052c8594227804e008400780e501b2036c0a88d530226353405c84e703a606a46a787bb0fca114c3c68c8483a71164adf40e7804e008400780e501b2036c17c8d5b02a2354c03181131a9a01fc08b8115017200bc3b8877f0f021cfc6b281b301ce358427481a58b521ecc41285d881cf1a8466040e582a2354c07282951aaa07f426e81131a9a01fc05c80e71abe14042818d651ad206cc67f905881cf039c6b181511aa6039414a8d5509ba018c0898d4d00fe02e40d28d690a0a13fc6b28d61036633c487a41a583fa13740898d4d0172006c90f86550fbe32e440781b3060235941e884fd1ac1039e07282951aaa137406282f91ab605446a981131a9a02e401384f5044a13dc6af8d691aca19540d98cb881cb0be46ad81511aa6044c6a68117092e0c8c6b18d6909ea13dc2798d5f1aca17146b086550b52069464280e701ca355c6a7845b044e2e442928316834b353424b8d6309e6358427b8d650b5213d46b487bb034a19b43dd8d4f1aa6125c6b184f51abe19540e98a16852b0be46ad82951ab2) (ReplayFast.packedGroup 6 0xa5614a8dcd02c232ca14ac15b02aa328a145c62b28b1099678095df0d51088e91d893a83fb153c6fa41f9881615ca0e9c6b32afd069616993ad1c310516135886722f5039625486ae816f134c26c80ad81ee0272054c73b0e660c9a031c4e3037220e201dc2af232d00d603394e68027133c9ba401180223cf413d8ef8802309f413c8eee801f03b48c74009a56a460495b8bbe800b1bec38184ff0d5d000e0568c8522ce000c0568c85000a03fc68c40078c06175a002c0ad190a06940038d5f0afa35940568c851aae00146a98295103600246b184e30bfe10a2004c0ad190a000c0808d18800f355c0028d530516001c3cd880520de11646769109002610ca003c063001e053c0568c851aae00146a9800301b602fc05e806305ee1d840038d650aee116c21880711aa200f414c900119ea3572003c28b015a321400184ed002206b46a787e508a602e400380091dc61f7a008c00301b6074a002c063001e33140a74003816e357c00880030a0205146b240038152356c0088035016e357c03680ad190a003c0018d4b035e06dc6a68d65010e38040728d688007000c6b18035016e357c0028d53007602b4642857d1aca11b42ff8295103610a2054c011016e07e46af40118006358c01a80b71abe01b401d80051aa60a2c0568c851a4e018c00781fd1aaa00446ae803d08c60a9486a879b010600348378d61044613ec17b914d05fa356a008c1fd1aaa02240018d63006a02dc6af806d007600146a9828b015a3214693805f001e0f4c00890890106358427d914d01b2356c1548d690fba00146a98cff084d00460fe8d550112000c6b180b71abe01b401d800f05fe0044223914d01b2356c15487dc8023423c0568c8500be00ec6938035000a354c14580b71abe13ec6b0808321761f0c2808d6523521fac0018d630a0635a438682bf0752035c0fe8d55001e09946ad83010ee20e9474c82f706760d641118d4d002202a40b74301807600146a9828b1a4e02b4642805f006a02dc6af84fb1ac2020c3db88310006358c280919f1ac9099601d80051aa60a2c69380ad190a017c01a80b71abe13ec6b080830f6e20c42808d6523521fac0018d630a0635a438682bf07521dcc80f85d71a9e17f4a6e41fd8006358c01a80b71abe00ec0028d53051602b46428d2700be003c04081fd197246e4844864b218a20bc84682a51aba0f4c17f8863242e111c6b08d6901ae1a54386905304ca1b541d4836f2266356a17fc0ad190a00ec0028d5308920a52152c03d08c63392001c035016e357c036803b000a354c14580ad190a349c02f800f09ea000c6b3802501b20aa46aa8081054a422465c908d0c961b347f28d5c854b000c05b8d5f00da13d40078d67004a036415782a48007359c0018d61010635a405b8d5f09ea00d401d80051aa60a2c0568c851a4e017c007870b0ca21a3c6ad82a51bbe333483b83710fd6326a152cd5b03f306d40dc8c92800735a401a80b71abe00ec0028d53051602b46428d2703f2356c15288630892359c8b380030afa06e46b242a58c96001405b8d5f007635a40fc8d5b006a354c14580ad190a349c3d88d4b0afa35940dc8d6708e2000a14cc063001e053c1878d5883f302dc6af84f5006a02b4642800f01cb1a3c6b34035815a32148b380b71abe01b40568c85007600146a98063001e053c17b85790afa359427184f109d2358c6b48d611ace1b441ed907d08e20aa46aa901720de1e6c4c286cd006a3574a7c87551fc902de0fc80b701c907e60568c850076349c0028d53051633b417f8d6681cb0394034829909ce07e46b04299807600146a9828b1a4e074a0fcc1f91ac602b4642800f20fa116c01d80051aa60a2c0568c851a4e4b946b48d670552194c6aa87d50fbe41bc407879b086600244c240e5815a03920fcc03b000a354c14580ad190a349c22b84e119da1e32002c005054a355401d8c871a1d0016035800f000a358c83e8d61053207e46af4299800a358c035800f09ea0a620fcc0051ac601ac00781f91aca13dc14cc6d101b107e60028d6300d6359c01d80ad190a003c01280d909f235a4327828f101205160fc8d58800b01ac01d82b1015a32140078d67004a11bc06c8299086a357c1968d690936141427f823b1aca358417b843719e60514ac38005101e1e8c05c42999ace0a642228d5e8533192c26e80ad190a11bc01d870f001e0cb46b4850509fe1bbc6b28d6121ba203484387f11036334c81085fd1a9e07cc1d496151f9635520fcc7fd036e352a01dc03b1aad039e26585428173115c672403b9ace02e401d8025001e19443298d691abe0a8c870403b815a321401d806922cd00ee05c803b1ad200940568c85001e0a6407390ed01b2355419182a10faa356c3ed87f9104a07e46af84ef05fd07e605683011909039e14c8025015a321400780d709ba039c17f8d5f1086140427d8d631aca3584384846f1916173c0d981b903fa35346ad8d5506b246240fc8d5085ff11743c640e7815a3214031800f22ce0bfc406905d1f02053a01dc025015a321400782910546358c06c849709ba140c27f85051abe35846b290dd01062034843905d0fea00ec6a8823d1aa646843ea88e71ab502b66718c971ace16ac6b4802500ce02b46b180fd001e147427a80d91aa2039c6b3870b050e1eec6a7865103f2))) (q (ReplayFast.packedGroup 6 0x1ce49ac939b0b79275e936835c92f713fc4bd479381de11843c949cf9fea533245bc07f218d0be626f80ed05f23ac21abc1c506ae22da4dbc9cf136e275a6d6c4bb0d3136ae0ba8e649a6b34d47fa4da580ce0134b164da180a210926cfcfa72b1a3caa685c4e51a15367663e8c830cea31c262ecc1f0b2631724a8c081051242224a0c9511281366e040807d1b3d363627390ef2b0d362e2988d898e46135c07a8d8789ae4a6c2694d819cca12c46bfcf9f25d935ee27f92129aeb171c9d984c29ae315ac2b98d6f8aaa04d26b6cdf50e72230a6b4c2132125359e82487109acb0cd46f04d639ba6294a681c75907a6340c2234d61881a45ea6afc8a115d1357624388469ab753e4019862d223135662cf8a049aaf10341bf4d558b9640e26a9c60b0b8e48ca6a8c4ff095d353e0b390a08da31d642f28787238a06fc3684d4d8bce1e8264fc159193d284609581251421352e7848d41823e429a69ec027026934ee09c81c3026904f6017801f027934de0a5811c886b10d43b34d35aa3e496a35fc6f10d7d3476036848311ad22f606494f9117927964e6812f1525273e4e789b79a3a26dc4f248bd8ec241c445e49b786ee26da699cfb503d61832698c7590bca1e0c697c78722be00ec8e24d2d824a5932686cd0d1e1134ae579867b15e1289651285911421349e2ab85869a471ceca664d1d86de0da44e64d1b85aa513268ccd191d761c2c76e4d198e1e1c2475f45858aae161268bcb3b0d8e2cf268acc5118aa37b462e45858b0a16f2689c5db26ed0a5e2ab85ef258e1d641be858685270a5c1498f0e8b0b155c730837d0b0906160c2951a9a1f3f9492d4d0daa96176c9c04d098dba59c2683c36f213d341639b873d1a5d340e2fb91628077040401d492f81da24ba680c1c12315339e27290f8999f00b46674ccd999a388a273c4e724a111be2378ce69277040c49d46d980ce1b6221bc5fd086d126e3ae849a8b03022c2c04cff8f02551267ec6252c35081610295d499e700dcafc4cf185424192676c75d2b45027e0ce809e8d1306543444ceb8eb2596a0e1c54f2c0d06060e1818099cb4964a794ce380ca46ba66ec5572acd335e17295068fdb14143f64ccf8036545a083c1b1020d33369169486998b0e2ca30458d8ec2163231ec5f50c7932fe17192de8af715ec12c4cb988e63c6a659c059206932be02c803322b6087c2049596851701a404482010216016401982a71f8607246f183550516418a073c4f301cd32b62dd8ffe994f0aa43528de2994706e43b98dd49937149c372843f27ad326664c845b08a6113469b4c999932119c22f8d3a99333ebc2368d32992f04cc09892ae992714ac648c40d09a51e6e8fc879b1c4522ee3b387250e5218dc45d82f0991719dc5d84c89859a58f2643c6e325a517ce2f99192990b203c2754c25a07e0952611c231046a1bfa5a4c5050e012d162209372965b08d49c14b1588821d742a7858295f343cc6478e64807713e401d4af7905215aa51fc6790c2e482a51ccf7d1cf927c620b8e7c93b73ed42a1860a930b04bc0c649738432447a4b8c21925e5259e6208167147d25464a88c790d8e31fa4a8c6b70d7a31d24a0cc7d19061ad4640493b89f234d249ac75d0b11239e0e4831f20c5236e84a814e90b317c40b8484981260a12423c6ed0d7d210608a82ea907b187c883809890631abc35482a90e0520beb1f87228f631ec449a8d6e9053182c7f3860c904b03fc0f948158b12042ca65480da10e44aa404c26b04210bce16a82f282af3abc71f815719ed2016155823a8ffb153c784856b00b6108401783d907a6160c2c481cb029e4a7c88c47f98bde155c76b47f5a07218041d747f3a76e18e2072c0e50e7256d23f7c0a90cd51fae36186ae8fcb16645c047dd8d061a045e147dba8fe2e1c1f68bca83471d740d147d78e760b9417194548fab049409589da8c5f3e7c317902314711f1ea6c961f1ca91eee3ab85e90dee1e0a3dcc40d0c911ed63ca8e57029645c23d8c08d126a38dc13e8e428f370aac8ab478d818627c23bfc12511b51df607980a28eab1b7496946d981f23a1236ac7570f0d1b4689487868d9b0da41bb8b2c8d4f13cc25740b98172138492446a382224de2350c64122f618849c6468f821a05f2344c10d037605f204fc0f300a6027a333c6dd03ed002600492bd0cce1a1433f8c608ccf4af46368631257a5302313c03104da09cc15492a28bb318b407245d78d020e822e7c5110e21171636e87848b570cc4194451dac0639bc7f4922689df0b0cb2544edaad6398c7338867285112ce3708f6a886b10dc21a8747152a1d1461194790b422e3221bc437086a038224dc627293d10d621a843688c73e2c7a5833d1d3910de3a1874518721d1c550823512e625c43a085a10b322e645fa84410a9e581c91f814b16c510d623186e3086a10dc3b28471184a1acca288b450e4a1a6c1af826315f1125e26d84d707aa12da238c6b323c6457a231c7450e8e259c54c8c2312fa46145f782af08b216545c84459a30a0e6c2f289a2886f1d143a386ed0dba30dc54c8c230bca4614821836722d22d2221ac343184d10c62fc94e0885304ac0928a0c865b13cc26684b2864716648a84301811613f48c84011802236ac6c682771b450bfe29584da85fb54447fd42bf8376588214cc2e12aad) (q (ReplayFast.packedGroup 6 0x24941f8811b0dba1c6c2838895090e130a44ac0170dba1c6cabe91d3112a1aa48a587330b892496358811b17022eb4592854d124a2ea42488fcf1fae171c8fc8ba70e8a186c86892e2920b4c2448249258dba245cabe871b0562244cb178a6a9227005c3ad921122961e0a482c0e117351ac608d8adf15ce2b6c358890515c51ac636e893e82373b4c08d86b116f22ddc5ba8b6b16e2521435988fa8e9f186447d87310d660cfca3846b182361ac45be8b85170212443a78b830eae416c3598b8717022e243408b7d170a12443c180e128b614fc5bf85111f751d3e6bb8b868d63046c3a78913124a1ac45ca8bb9177e251e30c84910a9a0fc48308fcf1ae61d9486846b182361d3c489892507e21ac45cb8f3317251ac608d874f122624941f886b11bbe12444a3905a8d630fc483086b11775251e38484c2924b2ea45c7854d1fae171c131806892272b8c56f8adb15ce2416248905b11d31acc49f474f8b721d3c5ca8bb9177e124482d94b726b51d3e1f8934317623ccc5da45b98b322eb208dced31232046a1d3c5c700d5046e1d3818102ca046c5b68b7916d62dc45b989050e9a474453185c70f29046e0048913074e0024474811b0b711ac674f92008b730fc4492411b83020fc40b286b10e6a16e408d95290f0d1ac69a18b9123a2171c4af43a79da61ac43a786ed108e1ce439a94111fd216dc06b80d526c21e2c11a83a6927f0384a8549199a723fa4423474f80121d3c48c4905802e241439a859111f62dbc48ac5e51a5d1f6e39a94110b6e45fa358ced30d62121c3ed8b6d16f22dac2a685910b5a23ec5b785c70de6276a47dc59101c22dba3edc6b11fd234e435889150012244c00487db0a9a121c4a383f1107e4d0c5ce8d750b591d3e004874f12251f6e5d98bab0fb6492a3a7c009127e251a358ced30e9e1ac400489190d62107447d89148d63189437686b091f700244a3891307e23d6447d8ea312920cf47d487810d62185431b494995ce16442f28adc928f005c48b8b81175a16446988b9a92332de494a8b7291d300245d69295174d1d3e47489190e9e40a48dd86f504d92466474891916f22dac2c8918516dd2466474884700122464489893f87e24932492d24b176524665c08bad0b2246145cd4915971e2df45ca8b9129524d0a489cb89252a2e0a483c3f1268523ee7d98fb10b523a8a474c2a704da5614106891491bb005c30f84a90d5e09ac46e855d083245ea46ec4a90c3e1abc1a995b4914f025c26b4891814a0bec02a837e8d873e242de46718eb202fa2efcb89295e2eb21e3c3370e7d0d661748134866f005c36140bf802e177c8f78d2f017d0676b2f8b88817f177c3c1409f8c56567a036c6dd1fe101ae376913c80d31d5c36a878306ce1acc1a0872d0d35019e202856a8047027c0ce813521b204e2010c35902fd005e05f8017066e1db400bc8fb002e008409a8f09004602fc00b8021026a01a40339203052a0f1c338402380d6019c12c80bf06622244453806d00ce241c0358255090251ac01189569123241c68e88dd122602fc7c985c711d22242489c06d00ce120403582550047008c487c4112b51241e8428f0924c202fa47dc363017d235e2899066912316644a9895b247a55ec4a44671928e327c48941a399aa056c71640d18b4a12ba067d0a9060d02fe338806d00d601a405f80cf0eae45b2067c06b00da19b406880cf034502fe33880bf196e01b40338919132e12042418507112225242cc8ffd133522461f18cb7123210444c38891248a266a448c06b00ce45cc340821324621c5a338c0bf11ae02fc65b889111ba4dfc48c85990ce2241a448c891017e01b403495790b3e266a46bccb70f3e246446e893e817f3ff448788fb196e235c06780bf00d2019c492898b03ba224446e82cf24d632c24c5c06711ae01ac4c5825505620eca4c5c06700da32dc4928481004656a2489c06900ce251c65481551941243e47d88d701a202fc036806712261204241840d0a0e243c2a2898b1ffa45942f289b10d7a515a4c5cffd1355243e489806d00ce120420888fb11ba243c49fc93f0ed1244e47d8ffd26fd23ee3a28da7122623ec48fc67b0ecd244e48988dd1a39244e6d385990ec632dc48989071a3a008400b8f0912fa026409a48fb996e01b4033891f13161204208859912a523d61b495491f89237629b924691af235c47d91651ffa23d43ac85e511ba2242477c41122f5237692088dc91d317948b248d791ae01b4034916524b6171c93d923d11d123762c888dc91af23bc7fe88f511ae34762cf889091af235c03385371a3938e65d1868318b138de8de8ba89c5f1aa435782a92bc538ae9f493349c371d64681858883ff188c0ff86429c0f1bac0fb4e038736587a6fec759295a07dc38d871d0f060e5c88147c78f8e53640fb4df3872617126f4c1671be1379e58c868315cd377e9758c69270a31fa6d2c0872625197e23a805107a6090403c80bd018a4034223865f045e36947848c95a4ba108a1d3c783074d16de2db84fd28210be630182f88daf146c64a84e5051e1c3436b4ddd8ec2162492d873d1bb1376e7e485709bb35164aa64dd59baa38ba023c565008e0fea6eace530756392a6e7c73f0abb157c2ae80328a371394386851a9b9b03fc1df82ce9b93184c0e0860a91db4b1447686469b77) (ReplayFast.packedGroup 6 0xab403c82549a631e240df91ac9a5f031406a81ea995717dc06c494d995625340ad8e269a3b16a46c64cf5871232d44c34cdd8bd61bfc3c44cd58bd61e1a664d5292c3e411a65bc6810b3e2e82659c13317262d8a658cbad0b3e2e6a4f5cfd520ae1e2a12bc25713d6094a42dc25710b6094a4f5c0fb00f124264be8048831b094c67d8256809301241af818c908f0b3442347c799d61f1a423c84712b652aa2bac2c713d50e560f48612831b3b4c0c68b8112120e52051c0f501450636769818c85bf4d2426a418d831a0e54024857505be0d849f689f4802f005c6ed4caf802e3692654c0171bb9329600b8dce8abb005c2ae4ca1802e37f264fc0171a5d325e00b8dd8976b005c7154b9f802e356a5cac017196522f600b88bc9727005c64b403b802e00ea417c017105d2dfe00b8cae96ef005c87d47eb802e1faa0a2c01702891f5e00b87d68603005c18046a3802e1a8a5bac017255d2dce00b949c8f6b005c3da44b3802e12ca3e3c0170f8d2dc600b907c96df005c67a4b6d802e563a148c017052110e600b843896c7005ca894ae3802e399a56bc017266927ae00b90fc93b7005caf849d9802e57924d8c0172bad26ae00b95969337005c5b14997802e58ea4c5c0172cb9261e00b94d892e7005caae495f802e53fa4adc0171ca9255e00b94da89db005c2764953802e33724a4c0172a4d24fe00b94d2924b005ca734921802e529a48ec01729f1246600b937a922f005ca024915802e2762489c0172229244600b938e90cf005c4334905802e43b2481c0172329240600b919891f7005c65248e9802e38f246cc0171b051f8600b87e09167005c7004871802e452a427c0172205211e00b90248fe7005c7fc40d9802e03623a6c0171f9900ce00b80328acf005c7e442df8aea01242c8836113d624442b3934b0cee0b7a2d6c36113d9159e3a685ac85bf29a4a5d8b9c831b3b4c0c68599165506361ca82df0fe616642ef89f5024e07542b3818d0a9615340b295b3172d0e567fe8394901f0754a4b43958416005c3ac85e501c20e5446c8d2e872b005c3ed8049230a0e5c1ca83670bca03843ac880f124e529ca03860e901f005c359880f108e248469748478d025142407c017122e34ba3f9c36100911f6e07085e522be13e44ed474f802e5312397c2a70b891ac636e91210f061cd4399875b0b7e44d49d74657802e1d6c3c3839b1cb50126769820b0ce20122326c0170eae1eecaf846198bde410a024ced3009116e681b8a6a8b67542c57345ad999a2e72024c049041515d69848b9a885715d4af1419d854e1e12066c62501990126024819d05bf14c48af419d9da60672130c2190fe506760ce8b8717023e345c4419d84c21664573819d17590b763ab838920860cc4664857d1659067610c8363033a0bca130c04904c22e1c58f8ad917022e2434082dd08562e1216ecb8117121a04a2886b304323f0431c825d0c2a1aaa130c04904c20b7416f8b8f172a2e5c5908b930d0210ae83083e30572098c7e382811ae6141c046848709a90b7e16e82610b720b7c6ef83a708562efc15c82192a5d10ae30c86810a9a0b542c8873106862e8216fc26105ba16e42cc8bbb20c20b542b282f085bb09840248adf15ca2b9c57186811e660f8c4748d6720b5098613082dd172a2e5c16f8b910dda249216fc74510e10b7613082dd05be002469c8cfd0c4a211c3769147046a09741d38fc507d329c43408a72874f2ca43408b2a85bf153413082dd05be1d6c4b983a7176a189442386ed0d56121c12e85ad0b8e1e2c1b38e70874f4d2c3b385651cf50b7e2a682df074e0fa459386ed01c22c8a1f4cfc504ba4dbcb198bb4874f29b442386ed090e16b42e3913c85bf153430b82df05b610aa16fca730b221b4453442dd95ce0b7457086ed127d0b7600b88b30e9a290c3ad950b122a24fa130cb8f04c22e9c42384870a9a0e9c2d6426197562eb48be8905175a1acc2c887111736141c8af411b854e56143ed95dc80933b4c024409fa2ee027c9d74049823609845b58b6d0a9a2dc456b80491c460d9c48c8b750c32483c16a873080932de42a68b71120624045b986170cee1d143268b7523e2418442788fb0e9e01241f482df05ba1acc00a85b30cae203cac3464d96f21b7447d433faafa244c38d426182361074358864d04c20cfc3ab86e323f2388c96983670e5e516c48e8b9323ae299a48ece2306ce1b8c969891d170a475c532491da3f2171c2a6891d1fae2eea48ec3f11c460e2c1c691f90dc6247401282711cee005c164871f0b22360c5cf491d802e388c1c5838d0dc647e4b04891d0b222e7c3dd8d83204a1c7a19fc33f16fa16645cb433f84c201b419f8b8512924b4c53282db03ee0d9c8de4949970a1acc4a44261971e01b45d48261174e1b8c71192d306ce29ac16d8e3684c31244130472f8c4a580c7f486688c9b046c3268b8f16fa2e5ca5489531726418433b8b91296a1cba4a9c6dd124b0384397c59117191936358811b124a1cbc326890992122e246d38ccd1705193619f864d128e249c666464d97761644a5a8b9e867f15344a9895717762ed430c84910d3e416c7e7833f0c9a1cc24abc9471915254e1f8960924962ec24a4c49120b51cbe49286b1023625245c48da7170647e4b018e231cde171c243836704ba16b439783409293)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x121402685729d2b01342b74e4f8a4e14ec06c4d23873203625bad39916e90e3e1c7839101b13276170832706560e3c8c64913ac0e244a46cc02511b20364871871e98e714f406c4ba5a1ca03d424f431d8cca197449a814d063a432484d47ed804a14c42bcd377105e38da039c329174a08d4039866d088a0094a6687391a9a3a4a039c329174a52d43f6823519da1acc6399449065208d467687ed174a52d463986b30eca4d5c11a875f00e658dc2bc86610b0501ce11a8ced004a2474039959c974b1fb419482350ebe00940fd854f174a5334691866d193a11142be832f039a2ddc2b582051c9d2e963f6832903f61acc3718ba52892153c11a8ced0ebe00942c385830cb619845b18f3b00e52e962cf8ba49d272ddc38e4073861e01ca743c53d0e4531ce37280251d0e179c5bb90e518e63a160e18e849d0f31cc0e193771d0b10846a34c738b3231ca64ec2350cda1114a66873919da1d7c01285870f42052c5bb8b75193a3ef40998b952b8e0952727c71f1fba09522bcc7390af255826ddcb950ae1327602e942c80e71b9c3728235004a0c940a680d916ee01cc1d147ed865208d4012844128f236ec64e86e30dce393c3f695ab01b11fb62f385f10fd9393ea3c86e71c921ce411a8dbb0882009499894e1133603645bb80750a76095402e847e9c9723a47c84dbb8dca10fc3364ba5989a1a145d24c7397161a146054b5f890e3992218c5511cc10ca63b183290cee1a04218800918e62d7c2cc8c0f1e12047c178835f05aa2c42639c6770d021d8c2cc8c0f22763c246a38be1023e10046398a331967075485c4c73804a070c33b86811a8e0f8c7848131173e52846394bd98b22313a218cbd906521a143b08681004a08d4198843119da16645c38f09038632cc7504cb7880200ca5ecc76306521a145ec8681046a3a4c5948599170e3c24659811f1d2e4c2a5ecc3290d0a32dc218ce490e7208d42208c9d28f2009474395691c9e1be42188b7301b201d49cc848102063a121cac74d072a03624e7d0430a0a4b4a194c763004a2f643b089cf1d2a00246dd845918de392c2a78d471e12070c200891d1d462d6c1988135005a052c3da83290b8e3a7a751ca2b023e3a5e0ea8da488b346141cc84589b772f643b18e950012273c6308761004a327c6378599180e44ec6a38f090386352420081311b7630c45cf93d918cd36ee0e1891d0bb643245cf8dba9d2b273c74a85a117552d5e0a59242939f273c5ab8e971e12047c178835f05aa2c2a74bc67b1d2d3a7e1b390389d2f16646014b578cf6273c74b8e9916ad273e74b81830d0e1d840128e95046a33b474f8b250662273c78481c31d432474aaa81349d3f3a5c74cc1d5250932a60a58ca8993f179464f4e979d2e19ec513859918063c2408f82f105aa0d845854e978d0e3a544f68235139e32ce67680250a9e32cc7844e9597b23a4e7438441230a17949ac858b063e5582743c4410ec2009411a843b1c9251e4a1f86252ad24d640198b4900ea0a8c2408e8580ba095273bc5db27e939b60f48331058e0f22735c59918151fbe3af82a105461fba725c599180d2f665ec859f1892392c33d8c451cb616645fb4237846e558272dc0251cb5399e37c86f701b139861f091309cb739245c9cb931e112f662cf8c491cb6392a1c0c38106622f6272dc67b188a2b3c2a784412c1624d272ad02f1649394e624867b188939462cf8c489c9f10fc37b936c9c9b247464b4e4b97361a1c6244e49846a50da723c2350c4a50da721c591180d38ae67e87c92c651bc62ac8b72874f0e9c1af8b8e87d3144473a43a787d21bc49b780091c5622841d34e2b964a22861b882d31141355631285b09a9f0d845c748b186ee22c25c7c58514e62bde9ef8bac90531b6c7f845859c86391c2c2882915ee4f7c1bb8b9b1aaa38ac5c74af7a7be2b7a414ce431c8e1614414936b15bd2b2e2e387dc90530ddc3a3947b0fbb153c57b8f088b0b391c72188291c92392c2c2965505b60ddc3a38acb060e0c146d390330eee050411087dd17052b2e16d83770e8e164418383051b4e40cc3bb814104422e743eec5c70fb916167248e4b15960b6c1bb87470b32353c5be83051b4e40cc3bb82211706171c35991790b092b2e56590a09c974c7c56c4e498b32279a723ce431bbe4f7c5d74e458bb6349a721ca6b1b96290a71ec3af039e38f271dd3ef13cd2b2e0b2954b159538de298861290530d8c41494a51c6e20a49ef8e3a9c7b51ec3064e3b964a23d48494e378b322b62414cddf105238b62cf8a68905329d45218d5f14ae153c784856b1052171c9294e2b86ee40cc2e38f7f02ca4aca1f4cddf14ea0fa45354e2784c651ca1f4c3e907411bc6378936e9c2f16645c54e0187422ba26afc59914c92b2e9c88b8e939f1664b2848a18e961de42e38305060e1ddc11081410fbb1acc4e746f19bbe2ebc3ee8bc08ddf1bbc37880d88d9b228452b88a10d9a2b2a450cd5f06d2228453a4d7f9afe512a6fec2e10396071c1a5832e813f1b7404f85c49bbf3ff40244ddd859a40aa6edc551293137668498ae69b9f04946d2d397032536363ac8e169213098ca384049921201249b58cb09b071d6436e86672afa046e3c188710e35027e08d809e9aeb04947dc4d73abee1e1245dc54f1175359e2b3856c993f327c3c14d5b8186) (ReplayFast.packedGroup 6 0x19240128621160a0cf439c8ee88dd70e643759210828f10240a34a39882200942aa411d823a01cc0128c932b5a351c3dac41b08121ed473189248f6b153c774877a8e57404c32481310f6915562b586490aa61554582433d992601ca08ec073023a324c64d8c150cf61a1c66787650b322e0c6098c0d267228e45e38d0f17de124488d83671fa2097434c872b1f9e059419e933715e128e63b08025147213b40a58e44982b01cc60a8213023a324c2cc90931a560bd41b084289a1f02ec9cd8e76982b333c0398c9b023a324c687867f0b322e1c60e8c150f724f445e5848727b202ec5f84d0f8b32303a667c0731926333c33d8322999f047464e4af38b322bca64ec5990b3e2ff264dc761004a187c70c917b1e26398c5828b6d16de0f5c1708e2e97432e8433d868717392e8664d8ba10b222e1a64dc67f0b36313a649c61d046a33b4a74802518e74974582ce63043a00ca51cc40d0a56324c8bd901108f5262e290860e908b0444aac479582963fda126c0c301ae15120a3c61d08363a8a08ec073023a093487b8537004a13b43eb886b028e14dc2ad8f1302961e542f190c2828f0b2c276875f24ba326c11a8249028e03622c6c3c50c1d159e00d841b0f6a2c12126c073049a066c3b18099004a398c95885670b1a009430e8b628f6b066c01286410e721ccc6dd458d8336153c78481c306573ba409a431d8a9e3532126c58d00e6047418e872304921d8c04c824d047a0b2c38d87b5004a1d8419586df193a54aa195c073023a0c74435871b0ec6026412687b51f121c1428185051cad0c763b180730132047412687b50b1a0874294853d004a1d8418e8845029601e406c8ae32c82190418791a4828f051c1954845829a0c722c6c073023a1d8c04c824d0f6a192470c816d00a21634391871d04aa14a4a7d458d8b1a0474039871b0ec602641268e19218614143da86491ee63e2472b458d80e60b0c1658649023a1d8c04c824d0f6a3e2401285291fca163406c47b59cc6009485190e51b164aa477182c9059613fc4c58e19096609241b28147071e5342126ce7d1472101c126431d8ec214c4775424da4ba093439190ad1d5639f402e87610c3a3ac40128c73127e21146c5424d8c3a3bcc3b08eb1004a14c429e8f8918e60364221858c848704c42b8411d863a01ccad6811d00e60c747548f03004a13b4017801b1cc609343eb87610296156c1b08f0b1e26333c3da858928ce10f406981cd0e0a554419794e90c92090c687871e9e27187ca744f11839a17ea785c0250fae13b40a58ff7005e006c45e855b1cc6558c3da411d8ec60c74039802509da052c2ad87610b1210f42c385c70eca3aa4781802f0036398c3eb81391c9a047430f81c716ee3c2c1b39551065e1924118847326813c2e3bc896b2b720eba754c02509da1f5c19882c919121c8c75483c906c604e40f681bd0376544408e4f03863a050c0394eff84de0a749824efb804a219c57186409df31b7c9094ef38ebe1b9c11c866a9de311d41209228849b00943eb840d220e1ee4296873309da121412682412aa93bbe04e90ad2a850c7618e80731cc61d8c012820b03364ac42b38ee900653bae7c485230b1219041e98c729dd31d84ab24ee783aa27825cecb9d0b222e0a69ac595284d33561e9864098e7190486786429807512c0ba4b05804a1924321841b15c5262e012891580662b8c488c4070c81236601287fd8c92101c48a45238c4234d21ecc5350a460362083c189020d0c760398e7d24ba017430e8025063a39f492e805d004a101c48e805d0c3a009410d8c96863b0c740cd854f16c50c763af841f1f1233b424d8443063a160a194c75b07363352039c073160a0ca43ad891b004a380c4c5825796ee3a1a039cc0318e62c1419480731e123ba43f6854f1a9a351c0e187610ffa3de4210891107a60f642c18ec30bc61fb421083d91ef256a412b82310f922364357870498e72c14601832918e63b9c0e18f091a8e1fb4aed4ee9833e3e42773c0250a6e3e446e48d2f16ee43da17dc2fb1dda1212601c329160a300c29b80251dcb3e44417860a98073b94601867f0fc9300e0398ee5174e16546014ee58d0a01cc33b859917053b8e85185311e8a362a76ec61b05aa1d1439882f10a960fd276ac6b32421317e85b8c5e867f1b7419f4ecb89de009475fce0319d62f4e5bb80d90a6a1c8a21cc75b004a380c6758b77004a1c8c277853b08712c165828ecb0b3e2f4c1b08f091a822c0a5e9cb050b3e3afc33f8b9b18e62d347658a1b03aa286c092913b21722f4a765cb05159d3afe58280731d77167c6224b05960a19dc63980730b3e2d3c1b08a1d1b9f07546e74eb588022492582c67700e6167c5828d4b064539862cf8b9c98e70d7c1948e611d6a0e141c382c9004a1c8c7f884f918e53ad67308329004a0cc4164871d0e460f2427c81010a6e078c06c82ad298539861948ebb1d6a1d8c19882c9070e0e1475f87230a9e1d8401284f901b203f41ee82591cc20c7c9658ad09d7f0b2439180251d52082a75dceb506520cc416483c90e460d8c08081ed038206f49c195110f92031ca704eb78cfe3192317c62f2bcd21662ab88589d6b3fc41944eb3ab0a1ab2758c6e5088a19a2756c21924093aae36d871a9d530e1c1c28e4e9d2b104c74a84849d47159c5b14e9f8826)) (q (ReplayFast.packedGroup 6 0x5bc01284ed24ba084c73e8403082a01cc28990810c3a424c4da875d0ab62ed2289c7e5014a1124325870702de18c4345882d24ba084c73e83e3004a33349aa95752102084c05280730a2643dc158930d109229da289c073261a29dc4428a93150e1edc52c8ae110920a0c284851306ea46e23f2c16f24ba084c0528e7d07c6009466693552aea01cc1d482c90e4643dc28387e52cd242042c889bc8fcb420472285910f6f39d453b45dd8a6e3b920b7c5dd294a05bc2ee80731386281c4e3416f82de52942ee45d185a61d1c15bc2ef0c662364398416f804a333452787e50c961c1c052844900e62b2c3458ab714fa2ac444c889714ba20cc41b87432cde024c3e18ad90766546c1d7818f05660adc1ba816f0ba21eda56cc1cf03b63e445514acba6d61772527c0a50bba2b2c0398a4f1afd2b2e16480250a6e3e446e494fd0e3e07a45654a4f80e60864503909306be293a503c21922de0f8c94882f48bbb17740398ad9137a4f7c5034ae194b240bc5434ad98bba01cc6ba8a8905a6282690282f088cb0b4c23290809197049417a45dd91961f940398a09210201cc3f288cb0bba28264dd89c328d2271a465d31f119527be727871e91970294986812f00e6164497b88cb07c652fa494c219156d1f96052913b0b321f9484085990bba1f9603987ed0e57167c54345dd85a6119675682f085f71d74a1a42ed8fce0bea05fc5db0fb902962d08073014a02fc17683610fca11945378a6d1dba290a176c0bf0b421f9403985dd05da19dc49445dd8fca322c5d440a58e5602fc0528465a7fa1ce465d40a58b42119405f872b033601cc3b1802514de26e453192b11cc6024c052803313de0494001810d0bba299c25a84911afa36cc0b3833906be290a4f7c0730b4238b2232c4650e571cac33b85a1017e01cc5d4892994d60b4c7a788d98a964ff2395c5a10fca01cc53691f713dd16ce20b872a88cb07f405fc5b306c202fa176ca6d27be2e9a05fc4650fca02fc5f78d35263e2b8205fc1fb08ca1d942d987e500e61fb41768b8313ce29945c28b6b199e19dc1098b810c92190c1af83e30e6605b458f93c700a252342488b8b017e2df2176c2ed16de2e8498f89ec88cb16cc3f286870cfe1654232859b181e2fe43f68361178e34ac50445b38b6624a43f28ad917de23641698d3511c62b841b18b270cf62ee49388b28964f2ec49388b2695c327bc33d89f295b31d9403987630b0a1fb456c809906c61b4256ccf8905da2b644f38a65170a553c4418b9c85db343c10986490c860f8c30a92f70ac60bb439848d991b219ec5704bef80e629b433d8a70973b05940b38b8b2b662df2494c5b30fca01cc343867f0b2a11942358af11516303c60687ed178e39d4504927106c62cea2d9c7e500e61d8c5f791530b6624a45ce927106c62c8a5cec2630ec601cc8a982d31c762e748de88e30cf6186c1b48b870d364f345914d35970619ec5c34bef8fca19fc69a4bd997b2303a5cdc4ef04752b2e37280d88fcb1f942d08b9b1d622b2c5f780730ec60e9c0128e8506ce461475486cc9d6316843f280730a9e4ff47164e8594e245a452b4acb86c62b2c5f7d3c30b4201cc3b18b9b24ba0e9a565c7e50b4201cc3b18b9b074e27c45378a711372298c5f78a69159625f453a4acb95964faa5f7c0930a2236f473a848709220f8c533905f0aa2170c08f816503212e6e3b180251736333404c85a10fca27c492e82131cfa0f8c03990811372298c42493c91ce92e6e5f785a117361d943f28ddf00e63ac47428baf182a2c92742c0730fca16849ef8eb09cab3c247cf8e849737168403987630b0a1f941b08bef1d964f7c6ef8baf164a0dc44f68e5517353b2e0398eb1a6d629aa5f7c0730b421d8c5f74ea98c3a1d742a781c31a8e10245da4b1b868653224b3c96716353a8e2f387dc84af009412b4e459cea29ea221c75d0a9e3c247428443102935fe2cf8aa29abf29744e1902f154517762a892b30b8617746bf48a1938639d453e47e58fca22840398d5f14c922863f288a10d0e01cc5478d5fa7863912695c46b1ce91f963f2859500e634ac6af4e7782e62c12722d25d0fc938f609c80029b7746142f2920d130d324e4e48c93150134ae9e1925c9a1f4c3484089b89927024c097800291431f9492e8c931cfa01740128ccd00e6343c3b1915316462284a0d4d0f8fda107c80c8f891cfa0f4c3ae94ca999f42045324c9386be0b243f2925d042601cc649953a99372a1452289bd151a059caa74c938eba497473e805d21ca573420f4c1586e238f25f7c35f0b091f9603985a11abe4f7c3f24ba1a7be2dbe4dc8a6b27da299246ccb110cfe2b9214cc299065d11663f083c884af095c06c433daafe36a437984ae863f50f4914420987b21c8a08ec577065d01ce03982092b5a082408e8025067a0c7c22c885b864619ec64e443984b60c4412a431f841210e408e4313859658f2104c2090a9e01cc5f7841b004a102448e911915c60cf4774420980e60cf408e875b004a2fbc10491850bca340c998831304362c145b7855906363fea189d33111b20c4c7c48ffa86270c4c18f885a84130cf41048ba0861f156c774420997de0cf408e875b00e600947018ceb0dd63b2c7318b7701b2406439180fd1dd630545b78209061e096260ac3dd062a09525f7c0730c82) (q (ReplayFast.packedGroup 6 0x934300813d0cf611940529447064504f6039809b193a04f4326c4291ba504f63f38507151e27245408ac11926024c09e84c5274e124405d8a9c89132aa42c88a8e88cb0294232913b08ca1224340850700e6153c6a393fd07c62282232c489014a1194295899488cb122434087e70cf6141c052807308ca228455b8a8914fa2ac44e18aaf07c64fac049812f088252f42e3889d00051226244896b0c99122604d864d00e6532428386951ba6047c24493df17b639d451546958a0e2acc4e48a8115822b1c10c80930506131434a84910eea2a742e3871e8c9b026c28380a50c9a14ac4cf464d938e0b4c84082190c99271e0398ab300e618bc4e492bf15012686a5181f88c9b301c4718a2a8a73149429c89870c9a17acab6874c933f026c64e499b8b3228324b5d13b01491cc64b58731132b1a04567498fa30a387c070496b81361d8c4b542258a7211048c285e501c208942c5485995461644544473181361d940528859131e374c16990810c661cc42a5856325922cfc5068bfd0b8e4cfa4c7c0730c5e1644554496bac922f6433b88588fb301dc3ec84790a8a3ef427b889dab8e162a42cce431891212e1698a508e3f39942798d808c5f01cc54786811511180627c87008acf21c43c1453b882219221ebc02d0882266a16dc5f922150aae1eb94ca84e71d1c3a28aae82df05dc2e14149933e268204dc09b19d602940a4816f0ace026c139853b059601dc01287590a9e351c74f840122623094492427382de029404d81490ace01cc3b180250eb2153c3e381f32c0e09cc19c913105860aac129416f8292026c052802502de3b1c189944509de1ce4139c1f30eb20b6a0b7c149013605bc13942db81b246342fc858684e71d642a78f092c0e18ba0a4c0a506262654052802509da026ca2284ef0ab61d6406c85f90292161a10bc84b0c8107ceb0f895b03ed02861cb961e813705bc05280250e3e029410b86010ace09cc1b0807302de1d8c012809b05b613b400d80a112a64204109959b073e0ce44b5889d2a6a0eb204dc0a5042e18042b3827306c201cc3b180250a5a1ee420691070136324481e87390e6618845718363073e0ce44a9896b08f61214988889d049621640b981f30afa3b040ac8dd48acf009476384110ace090e39c824315c509ce0b780a5004a09cc38fc537279e21ac86180d50a0a268a139c71f0c02085c1b0807302de503c0528763004a0c8c16d84ed1cc6006c13980a1138e0e7c19c898f0eee36bc7a0865104f209ec78f8f69047a3bf24e3d59b0426167c84089b78b322a1a38fc601042e05bc05280250a5a441c04d8ae30a5a1ee42068c9106c60d843b1848508f6092c808871f02e61acc2e38ce48c03029401285dd042e26540b783610c024f7c946859f214e2c0a4cac0a5004a17744ca49b58a9a3f5a4cac16f128513a603984e892870c8c33b8ace842f02940b782170a6e1c8c9e790c32a02141406a82c91285223e2cc8c129067166459d482d859243da3f2c073156e19dc55f479b8b3e313210bc0a5042e28e40b78601042e1e6c33b859f23ee286a3cdc6010ba23aea300c0730b3e13a6552867715450b6ea809482842f01cc10b8a2523ee254a10bc0a502de1e6c419860106460b6c01284ed005e01cc60182170fca156c2748b2f1a2e2cf49ec92592b4a2cd2274c59109d11f961b893710a271944a0a44e9a63e277210bc1050fca085c5438a8d14ee1fd46f693d90b8e4ea46a242178b22144c4498aa71382223c6f693d1261a46fc10b821506da06e4274848f06e6076483346018f3601cc0b783230cee20b46f686011253286c5fb931f154518062c886011512169c59c483382de02942968832905b20b4a3a8b5890671c8c38d90c3059613fc6c3479b86be0b6a337caa5060b164454542db80e61d8c33782db144a254c4b5889d205e315c9388b0885b71d8c337807302de503c4ca87770f361b1c3288833060a0b6c569920913a520ce3f289c7205e2a9a416cd5f188e4fcc5ac479b8ec6503c4ca87770f3626d4817859917f11b9637284da8f372d3c2c88d168dcb0154777466f82de0294039802507524fc416483230cee2b3cacd8ff10e4613b410986b309f2156c6f2866f144a4c34a77466fa4b2171c2de859f2cd24c348408c9a8cd30b2412d825926461bf20b7c0a502de178603988d8887f17845bb416f82de19a40528537004a53f472586e5087e4cb2334c16f014a01cc1b089d10f3627440b7866924ba084c039882d2102254a334c0a500e605bc1b089d11252149c29d89b7004a20cc4168953113a5054110875d088219a433786e726b2496c0e580d892a72ab42c88a928cd311043ae802509362d14334866d0962496c11989531fc120b63b28361014a01cc3b18995105a40e24e8c36302dd26de4db8025199a0294296935502de0d840398929925253f4138839f0ec627444b5889d0eba11049cc943f0672087c7a095491df927464e8883292531f944e88a551252424a4e8c7630e8626541d689fd0eed26de9f880a48f371b8c3cd9302936b26dc1d787790c02270450f888313a123663ae854f0882205478446d781de1b5a44ec369113a1644584489789e2328a419c7630fca1d1c4b58995206620b63bb84410b8e4c6a3f2ca5b0b2229623dbc05900651a2e373866c8a27164453d416f814a) (ReplayFast.packedGroup 6 0x195e2f286568aab10442aa49d395c6274648e9118848704a420b8242938f49f420b9547271a015404e80c501ee12dc2a445798a5615e24e0c5a10da926de298849f26ed06166838185214d268673d876692d7176c05d855712d5267ea0787668a6741d404e85330c25266e1568784930f084c7b843f58a9e0fd49a548d7802a0e821f3c3e711ad25ae9cd936692332ddc3904911882e417a3f9cba50fe5222644481410b4216645378a8d11b256b455c8da7156122262cc814112220c1c00a88890fb20e845494911802a05042d0859f12222464ad6897d074229d248cd5ad14d1244600a81410b42167c4888d4712fa0f8c1d09061156d24465518a6911b2369c55248a186c22bb244ec61d0b61221693e88c310b704cc0988ae290af408c9ca48458fb2032c4c745f98bf232aa419cddf17151fbe72787228fcf09bc1ae45258a4a07549c58b4c8a471874291429f853e1fba1c8c3911bf90e9e3b183a68b0b1d8c2c247d98eb2327a3bfc38319e9146e077851a801702c4005400789c6001a2f0c0ed0bc1174607685d0863b0c7475145698ad22112010c1c500411cc629884da8e570a846e6471f8202340236acddf175d1a5631089108c9b154ca4d4601805e4a8201ac051006917de1478d0a8173115c05c414581120512005c0af0015003e0d6800e800f06b400345e189c244b22e8c1ad2c25152eb3989d88a4b277c0ee8a1a88973e3c7ca844b1f45147e3ae84410a9e532a1fdc76326de454a184d53f04a50bee7118cb5199908969b78aa283ef0ae485a4141802a4dba09ec0150ecd02960fb85f7130d026e58886771619005605283fb0cf604f400a807314720bec11280a5027a026c0a042fb8b322a2a112c073002a0c1c3bf813d87f601cc00a86810cf62abc052859911b22a2200ad4a505f604f400a82fb07f61a0404d80a5004a0d8c1128599180a2ce4a298c0a85f7029428f874705f608841698dd302aa0c2228fc0a51472026c42d809b014a147c0a0c0250281147e0528a39002a0fec33d809b004a0894447836310660d443859370891f0b4ca1243ff98de19dc63d43fb87fe026c0528073091e0feca5283fe891f029451c83ff81360ffc64e414185f6511c0a082250c010ffe0398025014a005404d822506c62c6c2cc8a8f167e305460e4225844a457a1fdc8d908c90ef62cc8a8e855717948c283bd0c210936a6b873e808b093433d960e802b0aac1fd86810cf6011405280151d3e026c0398763147235c49618a27155e0f8c2058dd327fa35242a58551185a317c89f8fce87f70aac04d8045014a28e423291f704990aae05285e1008b011403982ab0cf6166438f8a8a8557026c03982338b32123a022c045014a00540a0d4410eba524c778925c808b05043408073240a011400a809b014a0094a4994410eba110415583ff00a201dca1f803322be156c96485890bc6176c2f3935328160364119866d2bd64b449c941418136266c039804501360054052802507f605041ff840f28821d74220915f00ee50fc019855b259216242f185db0bce4d4c08a80d9046619b497a95eb06ba2bcc16a88e3091f193454743fb8282005405280730557215ca20875d08820aac6d04141802a524c052404587f6011433d80a500e6050403980a511b20fea244c3830da90fee1fd859f0b3211e68fb8a0487f701cc183c59f136d04f64ca8045808a02944cf84110d2a0fea022c99f008a17441fd40458136394200ac045027a25f400a424d946619dc515404588f200540528073008a19ec0a0c141082207f48798695138a2a9453f8ab90a3e2a620a0c67b0d02026c05280730ec62abc6228a271342374c6a4811f276241ec62f4045802a141c04d80a500e6050420890f303fa1a544e48a811582011454e414181361d9423c8015027a0294232913b0eb2153c169824d05e2047c6b98fbd06ce11cc18381410b1111e600a80a52276026c03980a5002a1d9424486812aea123c1698dd3023e4204109854f162a11047de893509ee11e40a091b52cd60c2228fc4912761123e28388a107c611043ec84808913026c00a80a500e655d424489c927be28aa244d1f707f7026c039859f1551005605280150a5601cc3b183fb133e19ec34095c10f72084c3f343fb814a14bc295851f027a141c01293550eae1cc44ed89870bf255b448c4015827a026c0528025044a005210ac2b910910116049922a802b0fec09e84891ab201cc05285070cf61cac16987650d0211246e99081008a048c109928f0a4a2fe42138c0d178e08549d88e75091e0052292d25d0d0202945e28c0517ee4ca49d8849117d912261fd867b027a141c05280730b2212244e089f9143e2874169932905e2284c2b2942a891316440978dd3136d0fee09e809b014a00944cf82258a4a08944c74015802a200c1fd446580e62acc33b8aba827b029409e913b08ca029409e87b90426026c295935500e6122433d87e7a10219ba244c213210212223bfd5ad014904f605284652b5a04f234ac2d327760bba09ec13d0cf6026c23280a50fce1a5438fc77f1ba51a56052809b08ca1f9c34a813d0cf6141c03989c515721c7c55f47e7a88e0bec300c2ad0c011c7e3a185fd00e61adc9f5911b0e2a39740dc828d0e3e221453b82bb01261314245849124e91c7e98688e30e5a09dcb0046958136)))) (q (q (ReplayFast.packedGroup 6 0x1b84012853d01b2078c46e88b30c19237616480150e4614a47f886e1004a14f406c81e30792179c7c9444397ae3fc437182c921ee0b3c22183a111b92f5e4cf8bd70dd217948c294b3196a1dfc4b98e5897af03844cf4ae18ec62b843428eb691bb0b3c09c8a111cd608646fb4701ace623722a9c6310e010c3e017830e80cf154c03348978546356a14dc29b112d1eb607687ac976b0ea47734af19cb62362011c053004500d6200803493a3176c30749a3912a55f436e82c5059a1c6c5b8838d224217d41af8bb48b9f311463085cf17ad21e6049825d25c12116376945e8fb71644605470187e20fb4419442f9a3e10ba32bd67718750c5629b92dc828f479c2a890f3197e051a167d25d02db0b3c29d816d15e10bb63758e0301b10b3e1768d4705da05b41678bdc85db05b40fd42cf90f21ed20b6c2cf1c3221140b68bdb059d05b6167897d059e1f6c5ee82cf05da195c00c816c859f274429d8bdd05da268c4e887010ec2351c78481c3081204c46988029017a032490c8079059e48fc12a831504b5274667a8bd8934738641768763013214dc38d886b2186141406580d513450bb61768bdd19ea0cac7cd811f26951bfeb39837f0c3e106c4e843238c3e1abc77c957e85db38643808bdd19ea0bb41918d2529721bfa176c2ed15e333d419142ed9c321c04aa98bdd19ea2bc432190f70a6e0bb439c93ff1a9a538c189824f03d6120c308843d0bca430a578d4cf1a4a1d9c8c294b90e521d141b391bd0b322bc2291c5230c8534963b387430e8a28dc6928c128e030d8c380485b8e72216c2b8429983020a62380cbdd1c321c0467a80a306be54fc19894e28e032f743808e1919ea0cc417682531f960042363c6c723b51c0692e870117ba1d8c10588790f6a1922380cbdd06f20d8c6978e1917ba34ac38082c91a5d34d620d8d318812274a380c701065534ae67a8d2a9a5f0d8c6978bdd066257cc1954d2f8ec6082cacd8e1919ea533c6838d090e861adc38894b10ee934ae1d08d0691db043c47647018ebe08d49ed82c124521114380432b9e12070c2a78f9f0655274620489d09a4b04bc9a54d218dba55fa68bc3830ccd28ce0f18a3293cb0e844f2934a9a1f156c3ac94d72729342e3ae8ad69a1316842cc8b869a0f168470b4d0191b2110a67ace190029339636d93ce99bb14dc6a94c99aafe3c0413680d7242511fe64c847f1bbd2a2e5718ca486474a5419146ff8bca2a2c37f4ccf8eb6034c1cd8d728dff1bfc3084cc58dc650ea65dc6ed2afd32c61cd8d2290c7218c90b86ac99571bd437980d89947098c8de8d6b0d35327e02a8f5299370e2cab64bb997721d9a4e3c25d090e36a2488c911138d1aa636e91770d521ccc39747fb8ff620ba649d17b0029323606980d5071a3372645ccc50fc531ee29586a698071064323472f984a1cbc60146ff9a5e1bfa2e6c5cd04a91bfe3c686ff1a61177e05e807888b7116c6ef43ef87de177a4d2c9a518e131be11682310955300e36e8c030b89317e27f878298af1abc35486f50fc5215e2ad885698a319e46284bcd979a024c507499b847620144cd4bb5912a2ec45da8733275d311e00e823a984b3f5482b8784982b06fc3c34c0d8d561ab431584ae838b05fc0e28c05838e1e1a351c0330d46042c2c34c03a2ae1e0a5f3d38d00a602b404e84d3018a4da25eece1911112f6e29b915e894f12cc35544238056022c05e91dd1b0e14b42114337866e129c01947eb806612b43f54bd9a52a0e844474bc7815a134a31bd36f0ece1c943a294230c6e0fc453f403d879a00f2557cab30cf62aba5dcc7450e8e19ba04dcb0b01352ed636e957d0e3654e401886a6813f1b743ac8d09013d2ec636e809f813e1e0a5d7c88917531b748e98ceb05b62ddcabe4ba7993a522c1834ba58dba03825d0c6ed01c12c269e08776931305641d748c1961223044c44b838db62d62565c4a91b1107765658b8303ba288a5cecb6514764c0462a4b858b4232c25c1cacb13c52e065dd8b7909222e5a5b7c59915b12dae1ff876696b31894a1d4b5590c63dcc3544b358f62054c646491989662462563c863158e00c459a4b45a306092c74349998b4226622e6c0511fba173403c46bf8c4a1afc3f186ae967f564c26d4579a3e615e259ec0d7270d21669b788588c4f18ac253c627094d2c265848b5506d22ab259ac62b15712cbe15182ce964f5954b29965695c32edc5e186770da92b4e1b88b2287df2b4c1f78c0895b3591460d416797e6059c50743ef87d60fbc5ee4ad387da0fbc5e64a5b9f7e296a1ffc3ff1b392b2e0eb81d516a52b1e223921710c6035c7594ac19cde189436d8ef69573540c35443ff87fe19ec3408c648cdb1bbc33644ab84da0012253c4a70d5d10b6255842c956f48f463840b99836164c62c403d807a02e2558c44719312a2e07084f9131d1bc699986f1006529ee43192171e01296e5df8b790a222e8a22bc45719ed287e51283c893b7287c4ed4a5582b638fa06ecd1121aa03746da4a5194a219443298f9694a33c8c3278f2c88af3c8c22b8f26800b00143554a4f855209b2519c1e912b5289e7708d9104f63c3a512c0c301a607b250fd2bb143d116e22d8d2508a6348222dc45b1cbd287e99d8bc0942714345f349fd85461bfa4fccf971e5a194c7d349dba5722ef24eccb770e45) (q (ReplayFast.packedGroup 6 0x1fd433b84270d0225e40e8466f946e285c4b48a1c89871fb426145638a5a2b2a20ec41d2c550ef633b93df14bd0b1612e963283b30ef4b15868103b219bca6441d9877a1d0cb158685017e18c43b282c5002a00940ec8562877b58ac1de866f8c621a0405f80150d0a377c3fd86770fba0cecb14866e8fbb005431886851bbe1fec71587dc8ff71b748b043bdac561a1405f8631077a1d9416247dd8cee1a044b9476586be14ce89d8584858b58ac3408c9d058a1d8c9ef9152877b02fcb1586850c620ef41af85850a56102c2b982ff1d3e14ca1dec35f0779158e00a85311d564fc457043bdac561a143188585077a1a041629494877b02fcb1586850c6216142958681058a2bcc1de860b06ee51ea162d3f1017d076629881d92386078c1df884683b34f9429886dd238655042f48ddd058a036205fc63103b202fc34086770d0a158c31bd3c30091158e2b18a8083b3076431b804904263dc43408765210218bc4e447658426222484082ef05a22e0c3b18d5522a518de02482131b4e4204261c59f1549076602482131ee21a146d3863704263dc40ec84c28c6f2224024863711120124109876521ee4f3c36f8537004a092c5bb8485063a44423b2d08114d919be1af8b108c73084c465462f802a4c34177908105a235543174637a3fe1b6c312823d299918ce8a281348b4f0b54425445f9ef256a205fc98700930b3c02480bf13f6169c039845f2695169e05f82cf009227ec53e8dd308bf047c0978f0917890fd6243825d0d5d02fe22f80bf002a0fd205fc45f00920b3c05f85a700e64d2c0928a308b4f169c02482cf0c7219bc3b2866f0ee2012416781db12ee2a8c9b7863718921a1c33d8633074d1d960498125032519be02482cf13864dbc167804910c218dc51580450d0e1894376943b13d918e633780930c72076c94681928cdf286c4e193f3145d18de36e8ca1013d02fe22f8f09023e02fc132c073269502fe784811f00920b3c9a580bf1e12047c2a793fd05e21f941688d54817f00940e18d4712fa08cc16780bf0fba171caf087fb2c063e443b28ae104ca1acc3ba4633989a58a462245cf84e61d9a22fc049059e481422f80731ba6166454445a784660b3c02489df024a08cc1678049269601cc6e98a5c87370e6c5bb432986521d6c6558783242217a4691451f80e622ea1c6c75b1be5012646e8048856f18945b140498466222434982cf0ec60e3402482b70d0219dc3428be116622a044ff893312620e9c31281d1253a2fa215bc04926de26ec092934a809301241c682b727be1a041678685074e119428f8888856f4dbc1c682cf13420fb41d383a111124d2c15b8da7024a58a44e2438d871a58ac342867727be158e4448a7f1706298a1c6d3df009258ac44486770d0a0e345c1867726d619ba1c6c9b914da21e473742b7824a2732024c0490ac60e343408a8113fe4c7c5e58b1b056d158e1c682cf26d6130a0ecc2f505de047c39694770ae507462d38371075a07440ec887520720a3c27888a489871a0458d8681098618bc8fb8a0c89870fc497b93b90ac62724949863321010e364d083e31a8e0e3444487670e8e2e844f2438d859e1d8c1c6868108ca011458d931f15b20ade16982b6871b18dc1c68766809358ac02486850cee22242618ce527be298a261d3df14fd012644484c30b9e1a1433b8889059e01249e786dd27be2afa024c76300922b823cdc6dd279d173e44485cf098739bcb0191ff1d56097424382b10a0e130c31a827e8b9f107429b93cf0d661d0c3ba85c70c151076342867727be29b21eec2b121ed08962cd822484670b3c20e83dd155e0b3c3cd823307ba1d8c56788d917090f7611982cf0f36107455d807306620e2496986b32c3e0f7494a85ce87bb0b241e483dd24692aee1678233083a1e6c1398abb0ece167c7294abb84e626543b349a3812612446e24995934600523cdc41d059e26543cd8aaf87120cc411a80a90b4239246ef479b859e08cc20e89950f3616846ef962b002a1a0428fc51f1939265620e82cf2c56005434089a327be11923cdc2c909d31b8c38e441d89d208cc167841d0f351f960398aae8f3701cc2cf8a1b0c7347dc55144e984660b3c20e83a10f351076b1580150d02107403982cf09d220a4a4a44e9a7be1f9220ec2332c5619dc3428639002a01cc20e84e90a3f153c887851f022a35524b9d3df157513a611983a9059e167c4ee91f709d118e60398015059e0e9c4148e608a87086431c441d84660b3c2a1841d132a32722a1c233059e107400a8ff10db6250a119c23306f225cc1198331059e150c1ca8e548a8701cc2a143958ec2351c18e81c31e12100409a802d004e042c35188bd0bc60e524b9c23311bb01ccb154543874239aa221c07307410aae16495f48467110c16782ab04663c24680811f05e2374c16a846506be2c2a119c23308860b3c15592051ba61664317423388860aac340823288cf078cb3042ab859e0aac680845f859e58ac902934a883b0e84508934a871b25f4a0742ab933e25f44cf82ab08860b3c20e85e5230a52cc1c5838d011e1d343088973087a51bc9ac8d0f029d10761d3841d1f1e113422f84671f2a3e8c69484f501fa150a155c99f059e1d8ca5982ab0b422e3a155d18529660aac1c5838d011e1d32221c4430592005439185291fe2) (ReplayFast.packedGroup 6 0x13cc9a883bd096a12bc06280d513550ef6279872305921cd421f83bd0a3a4a9c9a8808b1cee0d9439a843f077a1474953935101164ea4582473589e6190c903871a8abb1ccc39d94f1247110fe39a864326a2022c21f855c8e6b4d4439c861f289616fa2afc6db18b915762df855f160910fe2f8843e8a97245c1ae443f89fa022c5bb43bd89e6022c391871b10d613fc90386410c86484c02e843f0b760ef4307443f887e16fc10d855c89e74d8c8bd8e1900ba0f5427992130c3e022c49f808b09e64d8c8bd921307aa1cd42a5917b1c32017430f8855122e210242ac21b1949210610188408a974d8c8bd87350a9613cc69392128f13462438e47358f124d8c8bd8e190a96086c239873509e6484c5b685bf0226162a3c4d3631c32086c9b1861f22f613cc90988550aa2152c48992b28a9713cc8bd92130c3e152c42a907b279638622a5c54b0c3e022c4468e4e8a9713cc8bd85f12425147628e91210dba13f48bd871b0e3a484c2fa854a8a3b4d44258944b09fe1e22103c9e1176a075c5a741338c621d8c45d8025002a01cc3428e6f0eba237c1038133073e1472099cd4f0aa204ca53fc21300e63dc2207c2010a5a29fc358840f00aa136a53fc52d220e187c77f49338dbe1c6a434c15902b6337a234c36108bb0804136918910d254c2227c45d089e11a466d46b18402087a2b3c6dd23a62254abe8dfb020613cc49986b1275e1ccc2b385c48d6324142fa86b0926722546fd84f32afa040c36e86a7181a00c414e890504da0e5c3334879842618ea033c0670a9e15ac1f181fd189644ec92694a11c7224cc43c8c5480cf019c51191f71555019e2a7856b07c607f4625960700ce44ec4c1891d14fe0c3c6aa94a118a929fe2a7856b07c607f4625960700ce08644c18b9f22de315240ac4410eba205252fc5770afe4002275c4c11fde13aa077c0ef21b612e4776445d9d92117466c4a5b8cf2004251bcc3b095d28c606c9113037e544250ec0091a52384c0ae8ec494373e7c7504a1784322eb2381c4f90e05284e172902682db1ee40b64309aa620c22506d27d02d908ce9f882328baf481450885d7085127967b68f0504ee3d2a4efc2f71f163d2c70990bf1d39272600494c304b61f244ef84948cb319644d349799a323b6c76f870d1d792186157871c90b7104442d864090631d844bc47fd813a006c02a87fc8db3593c06c44ab85ca2182251c61f09560dfa108c35f06c60de430f8f13094631bc31389c91062261c58282e3267a08442ba8251212a132c36c861292e74264051932504b51e564f289730fae13b43ca82c9070a0e1c3f749ff85aa098c8de869b06ce3b524fdd17b1c323c4c2018b04938b398c30f89c513f527964f2925c922b398c954891493f7398c70c8f132a322db48bd49e5843a27924f6c61f0009279611a8ced123a556c58249738ec20b241af959b1fe21c8c27c89e526a2156431086951c5e25ca4f2c21d0ec22c1448e8f13029642f4aa849df80aa453a22cc6eb05920e2482184590e45273687981470f6927263138033160a10641bf45038c3a4f6c11a95610a061d7c4c385748ebf08d430e875f19ae5584af98cd51609271617089bb8c82190c02e8c96869b087cad4834c895750bc25549ab89661c6a4ccca3b025e305a4c3c387029a0c923c1c829105a0d7c56382c90f0639b41e484b308261c84118860929d925e6172955485fb05340e082fc8c9b3e7c3264973859254dc7f846ef81aa034c315c7031d6612bc018862b0955104e06c84b326563aca099c5330266104c2b845218dde52421cac3951e12070c49881348947031425185211b0d0e561b18395065525a672484412ad22dd2498c2e5021624c22a1c6170cf2150a4a9c0550159250e52d8c5914262efa499cc51174524c611a926e9233016410f48a58bf2410a430c55b1a6d212e2ac80328f07078c510447d881e11f23b2c0d301aa1c12337c6dd238617143c181cd07b114ce75a89aa83f341046b781f8873f19bc1cf852d03a218c43b2962a883b1cd439c841c877b03fc657439f8cde0ef43f6839e83cb07840f2884a873f18c43b181d10caa222433783bd067214cc5d28361073e1612299d1f3279e1b8436f8e4a877b07443188861077a1a141b0853290f30d8456048618cde22243b18631077a082c5c189429097068426b808b094624623b2c68506c216121dec66f111237ec1de466f8cde18c43b2852b0b420e9a3b2c7650cde07443098847833e3c223b2c66f108e14ac3b288478c620e9c3eec6852c551d96337888910ba07443ee81e103ca58ac3b286810ec618c45b747dd8c2619ba1cfc39f13323e2a3b2c6ef16b119be318962b0d0a0e9c340866e8e5f047c7dc46db8b325062337d13b193919561b181d08c5f0c0462f43bd87421d9c3a383bc8ac7167c261c59915d91276408849c883b1cbc9d743bd955a254c2cd913b14e90d266cb86551b8107469ef962b03a21a044e486810c62119410c862e83a358ac3428889017e18c40e881d98ff6377a0e8c889017e074436d8e6f214609745c181d9111202fc31292572c561a141de93df017e12e453a89b914ce21ec534887f043209fc3a181db0b960d243ba860706ea17da1ded3df14ad0746b15867703b2222434980bf077a10742b184c30fda19bc0e88c530b2244ec60941d186e2))) (q (ReplayFast.packedGroup 6 0x1c3428d87ad1036206440b8eaf211a1e9c41c8063116e03e423781b71e3e3a0467b87831c7e00dc79281130db212e4260814f1e420c84b0c900116d9133e07a80f104b111be67b8ce91dc100863778f271e52138c45280211e4a0f6c2378d9101e203d467b8f19051e0a243a68f2d1e1e206c4bd908d099e2432237cf290dde3c9c27186c90f5620843a6846e8d933ca445280211e4a0f6c05e86c919ee03ec07c8f191d5e0a3c1448f2d1e1e25ec35284b9202209f493f8ee11bf2581410087b68d931bbc79384e30d923c6407f875e8d9311ac3a6881b0cb7423467940218dde3c9c27187951036206484688110f4e0084237cf1901fe03ec427428b82c633da010c46b0dde3c9c146828f05123c7c7968f0f0516364425e827d1dc208040108f2100ba33cc67b80f908de1b247574021a55a3ae42d285a903060084740446f818a02f41e984750066111c806865b021d0a2e78786ef1e4e03c40798cf71d5e3cac237815d02ae3b841458df8921b0a94790479588d61bbc79380db0a2e12f46c880f50f2a3c62452c0711b2221c607880f3109f33dc3afc1631d5d1d3623586ef0f2a3c9a038c6ef1e4e3ca4271846b01b601f40388e3f00c206dc3a640718dde3c9c79484e308d6036c06280c3017a1d7c75780f9199633dc78c803700e21e8c3f5c8210f2b334c795478399ee00dc3778f2709c611acb31475f9e5206b403e86ef1e4e138c23580db0ebe1d3641c9275102e169428b84b9097a1d323afc1cf08d61bbc02f8cf700ee1844486446b8dde3c9c2358f2a821b37e40868f248e9b3fa479246ff8afa3c8a086c183030e3a04086928a8ddf040ca0b46d9812a09e40c1919b1e1d1b2693f8df88d7f3abc67b815702ba418c6fc462b8cea5142281c3310a05175e994820a8abf4d5404c422b8456266a2acc12b024a279a290c91d212913ee4448b6515860da458b44a3a5ee513c986446988d22d8425182b918f20ac42418a3509f614848728bb51b4914862348b6109f6120c51a8cb317c513ee24181251469128e2348b61090628d40ea83b2893b20f4a90448389060d84589449986ce1e1c3c285c70d66181c1d587148907120c6e58c62890711a45b09093042623d455e848318fa38643218c750c2a27fa241d09308d22d841b78e7104ee11a485a8b6088fb05e43f5447b824a075c0c9446986c60d7c58982d51cd228d2209c2c906621474872879487ff4c6434d439588d239ba1c3c9cb025e2a421bec5bb2b3d0c9e59a813685230074af442518d921262108c7090a3105feb3989fb0666187cb39800506be1d84789817f160a1564717967309da0ccc002817f26a22c120bfc6ff041503b616388a513f60d8c164835f01da153c89d817f0aea10f472b8feb09fa3aca0bfc54f06be1bbc2f887a081db1d8481682c902fe03b41c3814d0db105fe6968443142103b62ba843d09ba0b1c198800503da04e41af8761205a0b2422486931bc2382c1088367085a05fc6eb82511c1e03b46718dff04da1f24171909484a305fc6eb82b10a0e0a44427931d07fe1c5c4b342118662001409c8575087a382c26e82c703da11241af86931c1208444388b7126623844706817b07a2561c6eb88070b521272108c331027200146f08761205a383c1d4855f0c0a110c4ee8bff27da312a002c327076e120c193838507120cc41af8363072a0df4128861f13f61d7c00282110fc6128a128c4830ec20c9c1c3838504a203642098625046a1482209c331064e0e241c2838709060d8c1ca837d04a203643b781390826593c4e444138bae34b2128c37d06620d8c241839502720c9c1c3838507120d7c0f48613018a1d843b789210e9a03f42098251046a2872209c7e308263904b0c91308827006c00f817b2a9618ac35386be86fb120c1af8327070e0e147438412864f39b4198876109060c9c3c181e306fa4e0ca888589046213ec06c437d86620d8c1af837d2a961e0c0f18483064e0de473683c513be08c4a75847b1fc6395c1ed8c7b298511ee0a583310f06078c1af83631cda120c19383c513be08c484a82e306fa552c305857d298611f4af0847a88fb0cdc03a847c93bf0c045b8860a9393002470947838662120c3c1832706f239b41e482c10db205345b880d909fa163236cc33106be4e0c91c8b2d18dd120e01483312ce6006410f80270ede0d8c1ca91eb026a21746f580492bdd0c9e3b0835f064e1cf439d8e2e864f0cc41b1839502721e0c05d87610ede39b41af83a91fee0c9c0c0814d046a08c43e480d91b52120c1e486d9139200248c189e4890708c411a876f048a120c0048e13024a277a241c74d087a120a4f0cf9d097a36da42acf071ede09f46dc473588d2190a2efc7350bbe2efc03983a7002a386410988548e6b1cd45728d690bbe2efc4f08bc11bbe497494a8bb28e6b1cd41b089f293c3177c1d08bbe90d710641bf941e8e6b21ac2ef8bbf03061cd44a7c0491227084c446c94f0ecd21ae2ef8bbf03061cd4024821300e621568408a708e6b1cd45d588550c3e4d342ef8d09177d21562ef8bbf1a12177c5df80150e6a2eac0c18911023e177c9a58bbe8e6b177c3188ddf03062efc0e884431781177e3b6833514e251ac6e9928d170d1476198845889e70e4c3c244b58032177a257d5e11fb6182a21fc76707421d145db43bd8116) (q (ReplayFast.packedGroup 6 0x77c75c85fd0f5243ac400819507fa00f60958df8806f003c75781bb07c600040c181ed0bfa35c428b92f9103637e4400812707f900867958d9109820f8c07185071e32094c38780211d0200dc28c88190f4e3ae40c18d7125f21c8c2148df8806f141c27084df09c63c8c7928f2907b6136c1be40218e1e1304071800f1d5e0004010879319ce14647928f2d09c63ca418082a904a1008626080431036206440087a71d72060c0c482791bf23c3c09c86b10ac218c41fe400f8212003c0af8df8801f058c67b8001009a042c03c95c5026a003c0109187206e351c2008f2b004a01cc578852108d222cc528402182c633dc000804d00f2042cae28135001e073c79480211fba15a479386110c06395c2c190ff0eb23c7c1b0836311810086085816319ee351cae2400f88ea351a003c7a319e5000605e80c100421cdc0318eaf000236440788cf7000e060c0ae86bf1bf2014c50d40078002364407a8f19007a3ca40318eaf0dde3c9c30184e308d6001c3f587d2800f00046c880ab01ea3c64078803d1e52018c75786ef1e4e008406085d107563c7c18d86be800300f479480631d5e1bbc793860309c611ac06d807d016a145c40c8817103a1e9c3e880070ba202540008041006e003c7708cf704960acc78c400781ba37e40318eaf000e03040c18187064102d63778f27098202d479040dd8dde3c9c01e8f2900c63abc30184e308d6036c01f818b03be3c8405a9489012902d600386ef1e4e031425c84bd24263c92031c0631bf203e4038c16119ed018e003803d1e521a2474081b30042018c10180c10186031447d8d9100fa03e467b803701fe3c643778f27007a3ca4271846b01ba0a341448f1f1e1e0d5413640638182030c06288fb1b2203fc1084007807a008439e85a50b7e001c0c18021018204640bd82e100c6364407880f30d7d018e010800703060464060817b06b63c3c04083571e3e0a4c01e8f290372018c67b80f91d5e062c6fc804d06b1018e3778f27007a3ca4271846b006e3442003c007007a018a003c10d1d5e03e40ab8d91007a3ca40d480b500e21e0c79180071e4906a63778f2708d600f479484e302ae36440868eaf01f233dc2e9865b1055043601080c103523c7c086810883bf1304a448eb8835300f479486ef1e4e055c6c881a90ba20eac78c80fb051506a601e8f29035a1bbc793860300fa138c23580db0f9a1f4c0fa88210baa408428b87710ee61c1c25e8f2d0ce63c94352829300e220e40328f2282af1bbc793803d1e52138c01080c101ea03cc78c8eaf0c0606b4055810d1e3e0eac2e887cd03ea174a086c1150636053a055c0f301e2055a01ec03d01f23abc05581a91e4504260ac8e3e815702ac79080f11b22010c3778f270982562440388110f4e043201ec0ab1e421bbc7938cf7021200f479141098afa2952055c6ef1e4e02ac2708f230afa3cac084832503623c7c1e9802108d61bbc79380bd01f603e402884751e320f2475789172a3e0eac38786cd1c462ca20d8ca5519ed02ae05581098042042467b816314aa0584757831b22b237e2084c0210e6e1cf423586ef1e4e02f407d80f900a23c647578605021216241e98475122e2474a8f904f0c961dc43c086d71e590426010831b022a461a055c021018a030c05e8f1f10e236440848eaf01f2240c67b8f19051a077c0d881b51d0238fc0b0952d1bf20b8405541df99ee00dc03e846b01b64352084cf1f02c633dc028816319ee03ec78c828d10e2364403e802108d61bbc79380c1017a057c0ac8df91c7e15f48318f23123a01941e5842e8043042467b80211b2203cc3af4021821233dc01086ef1e4e077c7908a5525321bfa0efc0bd018a008406181df1d5e240c0848cf714aa05846fc810b0afe15dc8668b950421077e145810982123c8c07c8eaf004206a60ac857d1c7d04260788d9100fa03e475780fb1e3200843778f2701b602f417c8f2100a20f4425c84bd1e4a0f542db95b72bc20df42d28e81030e06a40ef816b020a04241e3857f1c7d077e27080650c0a1f2c83987c110421ecc3e6892f056a077a1e8c6ef1e4e138407c8eaf004211ac2f0881b1032421c40887a71eee04360788d9101f23abc93f8df901b6030404a810d0306061c2d283218d1e3a0217cc0f91d5e03c46c886ef1e4e13042f0881b210e5622108cf1904fa3b82086c0db018249fc04a84e7021906de272821080430084031c6ef1e4e3ca43018eaf01f203fc12c40219e52008479184cf1b2206dc75780f9000e1e0c792400781f233dc01b80070dde3c9c271846b220a03fc78c86ef1e4e018c128c2791e1d06de03e80650dde3c9c23581b70f5a058c67b80fb1e321c3c79541b7800e1bbc79384e308d6058c67b80fb1e320a24787874d1036421c0db95871e4906de06186a504fa378c7704063897213044bd83d51e41001e03286ef1e4e138c23580db1e5a018c78c80ff1d5e001c79283d1097a145c17c881b10320c844088250800f3cb40318f1901fe3abc032846b0dde3c9c0db846f2042206c40b832103ea1b3c003446f80c63c6407f8eaf035a1bbc79384e308d6036c06286c10d8a13ac7908321103620ac28b85d509721694909432188d60a3e8438cc2836f3abc796807d0dde3c9c23587ad0e123caa031c07d00ca1bbc79384e308d6036c06280c1051e) (ReplayFast.packedGroup 6 0x32a2010c5050f0242f2007c5a5096d001e6bd8c988003003c757800119ee29540b08df90216067c69d4001800e3c9c7ee8001004200d62b9804d006d008600080071e4e003c75780210c123ca47ee8f21006a112423b85370ede3cac79183cd2446201c3cc81391bf210a402386811a5900d600080071e4e22bc6fc85590b421dbc6964001801e3abc0038f27004218247ee8f21000207840f380351bf215cc0aa8e3f007a12d403c801b003e053c01f8fdf09ea23a414f94c2807f159479194ed089a0d9c1d78b1e807b001c7938fdd1e4200d46fc8565004215cc0078eaf03c2182479485fd0002112423b85371e563c8c01283cd2446201c40587990ffe011c2d180151b4e1a043368c0e806b060c0038f27001e3abc01086091e523f7479088af032a11dc2958e811e4606cc9118d47100e57149be87c3020a5814353803d02d500860038f271fba3c840108d91001e3abc01a8df9115e013422484771e563c8c01283cd006e060c0ca8e811a8e57140828111021638fc0d7803f0b4a05cc0b5871f0fc21f1416090871e3210cc13c8a5105523c3a01fc0071e4e003c757858b09ee401201bc139026a04442b54035801e3abc00081551c7e06f491a4021801e3abc0d0800f1d5e00d40038f27001e3abc90d804b0bda14ac0fc8139104e37e40aa8e3e800f00842fe803f006e3c8c27080070a0e003c757909919ee115c074877d229e12e402b85171e42203440d4021807e001c84c800f1d5e000401f81ed037a38fc0038cf702a6008201fc007001e0684757403d8b523c9201bc007001e3abc01b921b004637e40aa8e3f007a5724283857d0c1500f6003800f1d5e000401b921b004637e40aa8e3f0f2e065c740807f08ea15cc0de8f210aca3cac224808503ce10f42be91130aea3ca41438f1909c606cc2ff870f127a03ba01bc007001e3abc01ac071004341d46fc4007806a06c40078eaf006e06fc78f81c11e5206ec74080d5006a38fc0308021000e3c846c880e300fa0004028824b00f23cac770844908ea0554791803f1bf215a401e813908164acc9098f25097a347201ec04101aa060c0b887f704f63c9478783d501d500de01a8e3f0042001c7908d910a0e003c7578001006e29540aa8cf71bf2402c795844908ea010c78f82a1077e0e940f5803d1049010e791802500a60184071807d036a010c79489571e5a294414784be80873c8c071807d0bfe00fc2c08f25097a599a01fcf2d14a21c2414d4037801e3abc000832505420efc0f58825006e00f63a780251e5500de1928001001e3abc1df81eb06c233c201ac00f1d5e06f40038f21000200d40a79063003637e401b816119ee11d403c40379b22003c75781bd006a418c6fc803f2a5a3a040c48021029e009c029801b01c6141c0008f2300ca00dc79287f7089201e422b4037801e3abc0de90631bf254b47408189029e04140168001006e3c7c8348f0f053a09b41b0835f03d500de0de814f004e0a841df8901167a1d6431740358042003c7578f2b004a00d448083170bc64eca01acf2b004a36440038f21004200d401b81831bf200fc418800f1d5e06f446d82e3007a0f4c290805100e100f6795802500023c8c22a87f71e4a25240288cf70616294415184ff222500de6fc876f1e1234b40398f2a806b001c790805b106200846c88507001e3abc0008f2b004a01cc01a803107aa0f4c7928f23201e556425e84550eda14cc2028b78806b016c0de852105420efc18b81eb0e9e45d2010c0071e42000412c80512986094c0108e3f02aa37e42b48035026a04e40168411069900d60078eaf02aa067c6fc4021800e3c8412c8001298611d479184e11e323cac387802504a6003c75780510042364428381bd006a37e401f803d0436104477d81131d02062401b84bd1e4a010c02f876f0e46327405c405f881a0664257404383da43dc214403d801e3abc0de80071e42096400094c308ea3c8c2708f191e561c3c129805100423644071803d03da07ac2fe83a919a6207c3f895cb0d623c3a01ec00f1d5e001c79082590002530c1298f2b004a00d40c18d91000e3c840108f1900020964795870f298611d479184e11bf200fc01b84b904a61fdc79283d51e1223ca01bc0e311c2025201ac47500a2042c807813b0ad24b6c52f80348043000422494c2800f001c2308f2a800f36442608043004200dc003805f01163c941e783f70ac2009c00c813b0079017e1588cf700be130402180e3001e3abc02982a5220a1e743d1908d0bfa1e9c4108eb90a32060c38390eb0e56069c78f8cf9130209fa003c02119ee36444018006806f008467b8f191b22196c2608813103609f467382791dc23cb47878201194e0aa41378f250d2623aa010cd9100420064027804d1dc237e47958635006e09f478c40378982010c0078eaf00a600dc400856507f900de26080e3001e3abc3d4881b1d72145c0c181890bfa0afc74040219b22130402180e31e5600841258ee10c6a00dc7968709036e206c400883507fa16643484037801e3abc79580250042014c6c8824b1dc200dc26089571e52018c40083f90f7a0f2c79292ab144d018e26080e3103617fc28b405389ca138c79689571e5100de7958025001e3abc00081bb006e13742728b770aea2cbc7964037801e3abc0dd8f2b0c6a130402180e3006e))))) (q (q (q (ReplayFast.packedGroup 6 0x11c015860c81472fcc2cb8b96813b54cc321402b817200ac9e790f70a0a0a8c2f2870524ba187411e86968057398c02380b91ffa179c2f185e501324bfc04e87230e3a14f401580d911661b9c051830f02fa038c798836481473ff42f280a3013a1c74391853d0bc6179c01580d9055a530c19c959b06be084c849908114a5028e05c8888805701bc7fe85e5013202e404e871d0032009c01580c91cfa1dec20f409d817201bc7fe85e50132178c2f3945b008e0b0c5bb80a304ae0424167824904963b140b18d2880df011c298806f26ba55049f291f301721fca037cffd008e01bc42f809880df01bc92e85310172037407892a90139037603780470a624f9405c925d09ae13f4861406f808e4f9429880b900de274424f406f8a6242b439140479ffa037405c806f0c1220bc3918089010a022c01291f3049208f41258047111224e44f08fa2808f0bdc7d18d291b6e3d2c000846d008d01be7fe80dd042602e49bb860b0a6e14a49b180eb01e6041401d82af004a01bc1b08099296a03a4086d29521262312074c483134e186c074406f87720d9c06e90cb1ffa073c05c8025021222241d083af00de4e8447f4109804a21bc4d38939134625ba082c0f3077206fc38e82a1235a0d8469940f3820a02e430585370a523ed406e918301e6078c1e2835f0e3a042404789970cd10426821964107461c12079c0f30c1614dc1b28ffd230a0262079c0dd0c1614dc7da9183020a14a405c83610f1a07ac0798caf037a0d743f48294820b182c29485371f6a3ff405c83c306724e7c731809925fe0d943c68caf266d03ae57c80ea81ff188432340eba6c61b0a06ed25d0c92190c39c873301d6182406e40eba4ba02e438d860b105e00848c280c881d31acc47489a70cb21a6a06ecfe50b05032606480cb0e0902e605c85310e46037407f80b9078a187c29896730c824aa438d81e5080e26ac6c48365037e06ec07440dd8c3e02e4298967327ca037432092a90e360b2416584071bf63ff44d588b3107a071c6c4836501d31a942a540dda1ca02e6b3980dd01723c0436f87191b922dda05cc0dd017259cc074954b02ee10b45bb40e9aa2a14a449940dd8172187c96b80dd1d0e545430f96732a9605dc1a984a681bb47fc06e80b91ffa187c35782690e4619047ee835f01cb0ce42bd40ddace6271205cc61f0c82187c32180dd1e6a2e9430f80e50bb634342ab80b881cb117419140dd8c3e386487b8641062a462419140db8f1255fa066ca511b3d02de8a98ad3283501561b080cd00aa12a407287010d62103c02f83e10219015608480b707be033406e805f195a128408280f301d210c4898805500ba136c29a80e311121da406d40e3871e4cda06dc4a1020a038c398948f0b8e03ac06d40f384024bfa05bc0dd020a033402f82131b163624079835f0aa20f8405b84310b860f8c1028165127e1d4c4448f09023e2e748b78dd3156904360798def09a5042606680dd00be05d46d58d8901e714b46f7895309b1037606e85af2752245206ec0cd04364bfc2ab8695019a087488b8917122a05e42e1835d094207345bb886117a5033606687010c86192495487390e761ccc31192ff222e2a2c0bc93a90b860d742508c8f039a2762066c0cd01ba0396254812101ca1764356847d02ee1b8425983d9114d037606e836101e613bc31e8d8907b2041600c91e7084503ce06e83611b16097c07982cb0586361c1ec8177224503ce066836101ba362c12f90550e3a1c8c079810507b20ab412a90990b9a1362082c177274a05ba079c53511660abc2e0817707b103c607a954281df086455a40db88d2345406d8ded28350376066808b094212940ba85bb01d2037400e82e71792152c01081cd1d2503a60ba808b0e6e0d740e68b7701d2008438e40dd82ea128404580dd01d717c4074cbd316ee58e206ed3b502ea0f7c39f82e105d20372071c5f509de2f4a06ec3df0b76129425092c7218614b426696792995036e9838c16819b033425492ff04ce083c106808902ea0f7c06d85f507b21efc38d40db819a12a4252817525fe083c7e584a101b61c8c8618697041e083400e85f1120a03d42d88c9509b5036e06684a902ea4bfc13380890be20f62066c353224502fe0f481e319361eec06c40b98b7a190473c84cb2cea3b5c861406b9a5a38f2031c6ed193601ac3ab8062816b355c16740ab809229fc05f40a599261d9a04ac14f022a215a038c39305c2275a032c0730ecd018e65d842b0199018639c863f0ae1017e018801f043d015e6b482ce80a7014c59b805706be2bb202bc053166e429c09283631409014e0308053150e015c5768369075a0ae45fe8ed300bd01860298bff11122a1c9ef81a517ed017e6008053150e016e1b8874b16120d4202bc053150e0d8423c4053a06e2ffc03983a1180258ac5fb805317f61d6c02b8aed072617145fe876728a21d1435993db17f1015e0298bfb2126084c10c8e1917ed014e3498053206e2ffc46b801518021d9c39289fe80830ae41318693002a1c4c13f87670e2e1ae435d87250e524a1434f8281068e0104a92405380a62ff44508e991409014e3498aed206e2ffc46b801518021d9c1c98e230e8a2fe2025c15b19a1011e8978cf28087022401289a7127247544b7837b092219647b2403f814a442a01ec027005a) (q (ReplayFast.packedGroup 6 0x158a09dd3f7026f424c57a411d83be105420181370276188c49f811c82771054201891d0eb6219c0a5855b065e161c11885f8823b04ec3ad841508062474311873f026e06847ab92fd023a27aa09dc02d037e1054201891d026e04ec0d081e1199e275a0f0c75b04ce35ca0efc1bf026e04ec0d0875b018635ca0dfc41508062474220861d03361bc209dc31303e504de20a8403123a0e4c09b8c971eae068482b413787320e241b38ffd08221054206875b0e722b8c30f863f02960b3c2c385c70bde17e403b843905620eb45a08b4b16ca26d4599412b8182030c05e82cd1c9e470a008c2530022096a088c655159d013621e959510961622011c2450e463f74011801107860d8c38e83b9055a13e408880f92a2228c4ae38573009904462b5804d0fc21e844af404d827200948f58e12804700441b187230e3a03f415684f906be0cc43e490991442036401284948023008c1238241027e0d8c1af8cef0f920134095823b02220ab47f8801100a201d432481051391004615680c3048a090403c80110c8605b470c87331a5a08ac4a08e14825701341af87c906c6008c1228241027e07fc008d099026e426408285731fba1c8c0958010809b08bc02641118ae601446b3404d848a090492e835f0f920d8c84c8023027e04442b9804c82230914120925d06be1f241b1909919de008c09f80511ace013608281368047091412380230792239c026836310ca35c414885690cbe24d44024023809a008c088854f0275008e12282472016008c8ac8241027e0d8c1af88650ad60a440ef853b1fba197c391910f0f9208ec156804908d2004442a81bf1a92193c0498db082c732f40b18e3283bf04e402681f8838f156c12641c188ca1a043f2412b82564a340dd41bfac8628b20ddcad92c8e30420dcc68108d106de2f58c152a8106d64ad80d90f0a0a84390404b809638a20adcce102b638d202ec05d226106ce7fe8aab11121a14340867714d22aa45c18aa4836304ac97b41af91de222202cc417122235b402c8d70835b33ac17641a78d66069a0d4cd6d059d069e1bb942082df0dc41a883af057a05ba075c44f01d500f600d803c834359cc4fd419f837e0bf20cdc629046d06663ad84f282db49740b641978a120f9a0cac4110f69062e18f93aa831309f49a2417baafe05e612e8fc082d71d1c0b0d08104260582030c153019e05ac81b817900c206241f1817b082e062c03983a1269627dc0978b8a831727d49dc8b8883130d840b5417b86c20f8c0bd82cf0436235c167863f05c224b44dd417b85c22f0c4fa8b7917764f1c2438b8127722e2473285510b8e4f8c6f6846880c3033c0a98641206e188c0bd80990c92084c17a811f00c215620bdc6490c3a05e437d89db0c421ccc81b816b05c208740bd81891f4e3dbc012823d106200ca0c4c249047e3e14012807300662f0c234874916ae1dda0bdc6fb13b6177c0c4833102f6061a0c4cfa706be01cc0c3c2b9165505e60b58f132ce6187c1709459160a190a0b5d03702d605e20bdc073087d05d6109811f02e905e65738d4b15ce0b54a268b8882eb4974506416b80e63804849821324ba10fa0b0ccf50ecd054e06781530bbe05840b5817914de05d45214179948605de6b48e1882d726e40158a6902d60d7c5318a57012604949a2416186c2290c0b08a6f02eb0b5484991bd0426566c36641619c32084c1b090931485054e067815302c205d41b08a6f14860b548de83630d9905d64408e19043a086c0cd892482c3033c0a98a65289a0b541b08a4282a729d443f887b137205ac531966f02ea386453786b702a6299409788e327720ffcb0b872d0e520fcc1f28dad0d32446c3ba87910e2a122c0dc82bb12a1054e53a816102ea386453786b702d6298c383817714ce054c394947c82a738645378a750eea171c0a98e650c2a186c9cd864514da4d1c20d8897269d05de9ec879f14d905d631c89b882c305845398cf5043608743838bef002a084c30f888105de0b44378416194ea05841d08a7282c304fc52b82b914ea51441d686bd0d6e1b340b08a6d14de18a4117821b05ce20220b0c88128a21acc35e86b714da0584537416b937205ac0fe8a6482d704bc25140cf819e2b7c2d6816b23ee29aa0b5d03702d5033e0ba85b9019e05dc59240cf8daa0ddc3a582d5019e546a0bbc13f02eb1b545d68743067601945c7416b82d62eb20b8c54f1e12070cb36900f0b0d05be16993712466420480d84f1035a49520b5c4430da9036e06d8e1882c3189404e87512afe19ac24d8d0b0f91057e42d809880c71bb43ab92d500c5057637693da82af0a0c1fa93c682a71dd42e38b5f0d31053e10c82b9050a0bd40c59284824f24246b591bc8243049c0a781211605053e0a9814f02ae05b41098127210229220abc14f2aea158a093c12700e64d2c94684c282ab111c6818ece829f053c0a9cffd160d053e2d08adc824f40dc5834121a7be292208acc8306de2d9a089c3491b8d04266968e12820b34b40e8920481e70d8c1af829681e319ec33f85de81d73b44766845119bd02fe05f85390c2503a610982190f7230ca071c8c3059d02ee4ca8567002902e628684c8808f10447cd8059006d00ae01580bb26a2011a037c6490c821884582404780de011c05c944b274e183a06ec35f162d03261af8ae68057) (ReplayFast.packedGroup 6 0x31c03c8767002a19ec0318426821301fc0408df110e5041e03c81070e864ba403c807f010237c40b08872819b031c03c8073088603343b38745084e0e04083ced911a504163b38745084d03b66d38426805f01e40178443019a031c03f808106be02ae6f888d2805f031c0768363005e020c03e80812392398c055810125fe368cac18f64820301e406382c9105255f44cf40ab9fe2472403c801519ea324c30f88292b622d542688427011612a405540ed80f2031c32a802f019e22643a380ed002a19fc4148426805f031c9f8802e819b1864063402f818e01e4017807308860c540828101019a0b3a082c03700f1040603d851d132500be06380790caa00bc07cc82d01ef167c4ba40ed8ece01e2017c07900f6322401582cf06c64f148e48ff1043613b401780ed002a324c30f882906be32e455c95b1015503b6041807d010237144bd8da2819b020c03e8c8906c64f146e28db7076a0ef2063c0cd00f201ccb1588e5019a031c170807900e61d8c221876711fa1d141c98427230a227401c8b22819b21dc03c93df02d6239203ccffd00f102de03f808111920d144784079816e23dc03c886d00fe01f40ea818e80f33ff403c40c780fe02046f888ac816f04fc1af8ed9119d02ae213807d010202dc0558d8f1b26331c3278d98816f109c045807d0102368c6638112815701f432886531b861a946cd408b810601f46df8d9480f33b641b088ce80eb0d840e8406783762ee201bc03700460ec41cf80731341008e055859f1b4e00dc033802318a604cc7c68c5a80cf019c6e5859f0241019e3a1836100ca074201bc8dd174e019c01b875d006e008c32a888911be08843b180b7282a454a033c889170600de10c8da71ee24f7c18281b28047167c011803591ba1952011c631004658ac6d380150d021a1462796291bbd008e46e8889073e159a008c35f00460044002882d10520b24391871d0cd22d1429e86e100f2311c129401186c6008c41482c90eda0044391871d0116019c164804f27e225cc01b80250fde261c01a87c9018d00de0668fdd00ea35c401b8108819b09643e4849481171db441482c900e6019c9f889730092117424a40678656082a027c385143d00d60cf8a208023008c1b1876d10520b2439186691fba42648bd8011006a117409c81051c0a37fc13c80028077006469e402380ce00ec027802300520064047821f0555013e36591c88047019c164803b0e463f7407e8e7d0046094ca61804f07ae087a011c0230077019c164825b04b20e8c117808f199a3fc439186630cba00ec1e48997037a0a540878b7e807743a401d822280cf0b2438e80670cd20b24b20904500df0b24044845880cf0b2404582c90eda019c07693f11dda01bc03b80cd01121f1a066c24105921c8c07b807708ee14dc0668765246903de16483c90e461c7429390bc81db0b24076918301fa1c8a076c2c90117008c129406f88d2005424a40679f960c22026ca73165648cc5e1404b867207bc76281dd03a21492021c76721020702013c6ab1aa21aba00dc14b0ec2565402180670272102c01385551ffa156c6a685870bca11cc00d802d009a443c2e3811f07c656a4024846913b2012c7dc8c6c80974d0c55b404380ce00b4021890f0271010e021806702961d84aca84750272102c024804b206e0772025c331029648ea021c06702961d84aca8475004e006c2ad910f0b0e047c0178139081610440218a13066222f4076825a8087052c013801b0ec200b4026855b221e07bc03781cd009240dc21c846916ee1f3c11183110086012c328815a80df53a40a5855d206e01240f7806f145a2d74625894d0312068a037c2191299019e033806f02960b943b0955080df1d840178027003600b4351814b2b2a14041878067027201bc04589cd00563334788408b805a56a2037c01b004e00bc2ad8761061e0adc01686a319fe01bc00d802f061e4f6c210406f805a105cad440678ab6052c172801b005a1d8409c959506563554498833524ba573c330806f1fba093c84c807901f24b9c061813904de184c045859d0b42019a045c5df12f205643d8406f85ca04e4195814b0ec256540178931004e006c01686a30a0208d419781cd24ba0cd412a89010542210c309804300e6019c4a6859d142d010e4348162804300e43ad8ceb1c06010c6668b7702aa1c74abe808b0c821924037873b02960084aa8408b808606b46758e0316ee1c8c07b80fd0e3a55f473192ff01160b841c993a106c226ec96885ef0c7e1a3c9a983268117010c6668195020200e40218ccd01163e2470d410199d6010c7018b772afa022c3919363077606b407b81010a3a052c69a83652ab248ba010c021042d022e02186eb1d7d010e02181290072089a044c025010a022424a4043817a33ac01c85410e361b8c02140399ffa04741bd808b06ce041c01c813b021b18746624107ace61dac08688d511a1022e08e81e10ed63ff408e81e123aa0dec06580bd01160224043877105ee15140f2810d130625bc46889ad12720b54248851105e23d847538dbd020e3eaa086c14302190796b3988c700ae269a0f0c11d1c4600e409dc11d00873ff4b39837b0116010c086c025059e084c086411d82760474324413b827604746a3413b9ffa084c09d836103be34b417a41df80e6223209dc13b2126))) (q (ReplayFast.packedGroup 6 0x10405786b3002e2d1c05b807328a102de7c68889152e1bb49b7867b1859005e0b680b511121bb400b40b58eb60b841c99551016a0d849a9835c816b3f4c154873f1bc6045c0a240af83323e3444480af152e4dbc33d9629185902be444861f1e02441c7f48d39002f05ac54c8017123d01066ef804100e633d49e18a6680832c846ef94510d661d9c3a3874514ce4f6c5c840178e8a10dc01c8a98800f3ff40578017000e30cc5808b4b04320ae4840952f25e62a7c61e8e4708d1005e7fe80af000e3e345a3896115f6005c94a8c2d1c5601046174017802a19ec7158c2c800f001c0b6800716020b5429d944d17e5001e109801716022d2c15c952f000e30f2057cadb1ad23ff45cb8ddf19ea4a5492e8b90800302047fe8001172e377c1af8adb05aa0d8c4f488e316fa424c10982cf014f230c20b927d0c9a187c5f3400186be0d8c000401782da084c10d80af1119000605380011602286400b80b4800f086c30f800722f502d616a853b11c62fca00bc96f0426086c10e82f3023e04bc5f98411002d0006053808102da084c10d8001015f0054649861f000f315c2068006800302043839081015e1d6c4e7838925a60cc40bf81c5184a3e2c7a58c231d3a41fc00040afa126420452340a78102029c61980af06f2167c61040b3a52a30b2057c081015e4dbc54b40af802a19ec0578c2c81630d7c58040af8eae1bb467e87852c6a0e0c3e440a786be3e34041cdcb1601020604080a7186a020c039816b1541020e04180ab886e1d9a041c0a7186a020c5cc8c2b0b2256b45fa40a7806e58ac0418b99002a1a0433b8c4119ca30e2045c2cf10d6090c07140838b4202067fe8c4280ff01cc1cf407d85521a94ab8407b98e219c46254079a4ba11a2017c6dd01b500b614094390d39003651287e0801701e4005800d00ca1d14213802d02ba00b403c800d00ca1d14213844300fa0b3c10992f0805b01e4006844300e600b4b158992805b01e400680650e8a109c0058ba1006e03da006c00d203a00ba006c02d00f2003403d8075113101ee00688a3001601e401588930b36164443f88ef110d0036017807b06e24dc403f802f00161a4c00680b301621b4c41d908f22122624181407f80f21d1c289876680f701e401787470ece002c1d4807b084e369c33f807f0102264c0ec8566810305ac03c407f80f201ec2138da70e8e1d9c00580f1131a4f0c05a407b80f2002c03d89af19fa0884a0a8367108901ee03c807b199a4f7c0b58992805b01e4017802d1db2234c005807f075a0d9c04088c90dba388c06d84271b4e22fa040c079005a3b6443987470ece234c005867b1c56109a03fc00b005e0ac4abe82b9119100b6016807f01020d14017402d80f200bc43983a126e21acc00583a9005a4ba430f8f012afe02749a8935f010621449df835102421c2c01580b6810701e403d89250b3222d2016c079005e0e8400583a91b4e1a042138ac1016d002e03c80152c5601e4444802d0016110c4d4407d80f24d540fe892b0b2a2572016c079111200b43928064805b020c040869e802700ac010400b80f222240328745084e022c009800b05c201e4016803901ed00b60fd889d2711004e3b193290bae051c9c4400b80f222240328745084e002c11a8079111201943a280ab00f2222417b800d016201fc041807d010235e47468e7f0026404419682291d123a2c7478c850fbd002e03c88890eb64bf4005802d01a60e6414c402d83024bf413a8d05005a54a4197400ba5fa09c403c888900ca1d1421382f7014e02cc05780b100fe020c06b83990df2350c0638e83001638940a8857d1d49031e808936926c902ae03c8889002a1d6c041808103023324aca90111ec9022e03d87d8805f01e404580ab002a00bc082936f113100be03c80ab002a00bc06680c70caa47c422180ed135102ae06380cd00f201fc04080f90caa0d7c2218755015503e6066808b018e01e40808993074220a4213867f01f2033a080c08b019a031c03f80811be2345c45f402f819a022c063807900f6040432a802f132604240838ccd084d04260458079018e040432a81411131041e0458079018e040432a802f132622643a380cd0ece265433f81d8805f031c066808b005e040403c865512c60e8400a8829084e19fc0678ff1105a1accb0689748203040408240ed990e03b2082c079088601cc066808b018e264c64381048203084c0638079019a0aac07640cd819a0402045c0cd01160406063807f010237c41af88c8811700bc063807923923fc40838101002a01cc64988291fb63f9426884272b62022a080c0c72392041c7f8808300fa020408090df1b46329c6e24101818e3fc48e484f91cc600bc03d808301021a542098101096e4bfc7b2410780f2020c03e8cf5059e192426584d11b89033603c80c7019a019432a87070ece19ec3438427020e0e9c03c859911b22512083c0c700f2033403286550ece1a1c087810702c20182083c079019a1d9c33d8427002a189403d84ed0eba11040e340cd80f21d1421387430e8e1c9c01780c700fe020c76c8107111622ac43980cd0911041e76c80790e8a109c0638381018e01e43a18727005e01fc04188d31172410c066c5c70b6900be063835f00f2031c066865525d200bc0668079018e195408381090e8e043c76c88c8821f) (q (ReplayFast.packedGroup 6 0x3ec59f41278782116a08ed2d305460de449d808920860e244e7875b022603cc0e28a4f008235cc313833710c6247408b8cfb0956006c23f4117839616aa044c37925a600a400c821f0092022449d91c681130cc4044411385ba0d7c32a81170dda00540898127023a4dbc5254127802a4dbc44f411d84c61794034411b945630c45868e9118cd045e070811385ba195408b83831bbe38ac08941179bbe1d5c16e86550f0a1bb4089c0150449043e2a7805c821b195c25b41098e6a1272083c9530d41041638e811b0f090406017899e81f317d49cf40f781ee04040178b4081ef03dc0838b3901f22cec0808da7168104067698ffd168204040828e19122601cc083c16b14b104167fe8b4111ae2d0a080cb3901f2369c59d40ff9ad2497207cc0f902022ce492e821306c203fa080c361043203fe3ea82f481f32b3484982130432497459c40f79ffa2d0207acaa70b262a32078c2d30c363d3c02b854d160103b6b2d80d912b61c74150878481973154a978120804301b40fe8ceb1bca0eec036802b004222240fe8ffd19d63794ad680cb017a0094493896f134e260c49c8541092214347dd40e5881203fa065c0cb0eb23334015802109de3ff407682cb0e4603f407240ed99d607cc2fc80d903922b4206dcc9f01ea470432440cb90fa1044015802106be023c0658ccd0f8e340c166872301fa398c26389b10c7e343a036c61f0c8201b4abb93510dba348430f967300561d64333802105b65684153839d083209ac56b40cb8716381a063cc03059d02463768f0119fa0c6451b402f805e153c2b6811f04c900f60df8e7c805f00f403983a100ca1d144478073111a084c01e83a1005e49747c68e6a805f00f401780730742166460e403d805e01cc032803d068611c4070403d807a00bc64e403d83f600e47c68ace805f031c017802b00ca1d1403983a1007a032c063802f00e60e8467296030122341c2a78f090386180415b403d81b603b4063802f005601cc03287450e820e8401e8c6518ee281c447403d8a6e0b8401594bf0af211049cc90cd084a153c784803d16e60d8401d40ed818e01cc1d080f10a3e341a06dc02f01b603b429893771a2626dc71b8dc90bc653f447d40ed81da03c406380730742036c017802b12d6020428f80f716f62ef4419894715d103de2ca8bcf1832154cb1240f1805e00ac03983a1138103b6063802f005601cc03287270742112429b83150af2000430585c701da2f7c7eb8c6a81db036c0178073117614dca5f94410af200ac21d8da081b7031c032874500e60e84017802b0197237463240c7805e00ac5ed80c38b42377a017c0c3018e00bc04f81a8805f031c03980650e8a0e84065859b01b600bc01b8c6481b700dc06740cb806e3132017c54f162a1104887819b005e00f40a680db0196479c2fd40db8a9e393c74a8cb72925031e03983a10db5030e2cf802100ca1d140618037199a3112061c03712ed0176800805d123215ba04fc21303bd01e60618079013e014c5a0875912b2031c60b836115ea0b5484991bd043223d46048a91023a00845c48c1b0a2a1262063c0c700f2027c3ac83670b8a306c5a08053019b0ae4a1940c780f22d04a40807916820eb4158957c8187283c03c8b41013e014c0ed8759273a0ebc60d836707661e1c15885c72746181a04fc9590fb101e63ac895900f21f1c06182cd018e345c337809e818f305c1af8af505aa46f4aa783671b1a0d8c0b34079983603341af80c7182e1d6457a82d5024e05a403c8c08819b03341af81370432386460440d782965542066c35f018f084c09b40bb8426424c17a8af506c234b205bd1c906c9002e005816e816b002c0cb40b3801617da057c00b035501fe005879080df2f941318aea805f08e434540178a22515c70c86b3042605ea000c0810002005c0178ed3187d00be0408001002e00bc6ef8ffd186625bc27792fb035a380c16587ee805f00bc7698b96805f3ff4017405785aa328a017c02b1852164cad68bf2802f00bc00b80570b3e2e3200bc02f002e322403783610082023c3e3406f805e005c03f806f2cf6253a03fcddf06c601bc9f8894e80df02cc4ca405780562f6c6ef4041866201ba017c0170bbe0d7c0178041184e164489d8bf080830de4017896d0caa2a74618935500821f6461340418b2242046e98bf10426047c506402f95fe35a41b18048802f005c020802f12da1f6457f909304260b3c01b8c30805f00bc6ef805715b500be03f80af15f6043457e8745005e04f2057c0af086e1e6c09e40af80fe424c10982cf0092159c6108965002a1d9c3a28591185a2fb45c98cc480ff58ac00a879b006d01060208ddf00fe44ec059962b17da02962c884348083029402091070a5a3244a2287fb26d1005e00b80af1bbe01fc3fd88890eb60e4c1bd9211273e1ba41c88b7720a902ce3fd801480ff30c403f8006815f005c05780a58bbe4d5461b8745081a0292057c3612cf60106015890b171a33342c88b9116fa1d1420b80a4802f005c2ef8ddf059e084c05d888c802f005c1678041072602d490840419112159c00b82cf0426008e8408a9c802f005c0208c3112da1f6401140418ace222200bc0730726001c71188dd0165001eb158c30800302047fe8001000e005c5a5882318520d849ce8a18802f020400080071f1a) (ReplayFast.packedGroup 6 0x1f6c626407d8ec62daa004c05b05ee074400491f7145d00269b782f71112016c00486ed0eae00643129633281238ac1aa87848013009417b81d118ca360c17b81d118ca00643b18009227618da02dc7470ece016c1a8837100fa0bdc0e891f71455000e4768002811319f4343846880fb1c2c43a40778cea06e2018c66522aa00c42234075a1260482033cb1d16321adc58b40638a7e3e92026cffd0099018684081751ba5014684082132b350136026806300a20134033802f00990146026802f009a18c4028806d02d6054a028c04d00c205ac318805102a50186030804d0bbe187c318807502a629a400c80e304264e7400b89b914c616cc446407582d60132030c04d0c6205ac0a9800d14ad002e98a800a809b01844fa807500ee2f0c6ef80ff08d201345dd9093042601f2026c04d02d2177a03ec077178638646ef4077809a01dc59585df030e42d2030cdd115ce01dc595804d0bbe053c9ce8ba323ee29cca5c806080ef0d8c4fa8077171204bc85380c880ef0d7c6a58ae680eb0d84573404d80ee0d7c026802b019e086403e88cb13e9013602680750026377a03acb2b174601f44fa8075172e013417b89231786172c03081db043240bc30382f505de0dd41b9812d02461cb439482d7076618ec3ba80b5016501f61b08076809b29cc57b804d06be01da026c92700ea2e5c539804d199a01b401084691776123c5c4404d80562e8c03a8b971786172c026407795ce01d4493807714e62e3c03e8ccd00da00842348bbb0eb203c45c4407d80562e8c03a807d172d01de17b80771b96033a03bc63100ed01f64588bc280eb01d41b0807d019e08646ec407d80ea249c04c8ccd00da0d842348bbb0eb22b9c30d805680eb27d403a91f714e501d603a863105ee01de009806080eb27d406793ed1bb62e22033c0cf00ea1612029c01900a626647dc4053a5b2019c03b80f70032305c505805303b604e485581ef1ac901de00c807718aa2d9451d899903b601f498f8ac280fb00643ac93b9214e26141d783e307e22c5c0c9816506ce2f94046933709b24e843c283df00f901de81b8067a156374c07a401980c6010c03b806700321d64017805f0112074449440898ec602242c881ba811307442e7407780ee010c006836480ef214c30f87592ce601dc6d4809d26a22b5a03bc61f0eb259cc04e864115ae0d3c86640678eb2019c30e80630dda037c65d8f011f6e0f6c03b826b1a16087406340779c56018a033c0c32c52018e017888880870d8400c802f006e018c021802f11121fe40178043111259cc30f82cf18ae12b458285ef02e5018e3b1806311122c9cb1480770ec657040dd867b0b223122021c7630032018c0178889006e010c0448e2b00ce570433d8c48811300640178076808700bc44496730c3e010c3ac917b1c3238acae687e32afe0cf437991071e1a071c5824043805e22243ac86f500860674abf4043801a00bc444801900c600dc03b8e2b04e6070404d804311ea293203bc03710b1019e3b1859100cd018e0178bae80bf1b748e9810480bb19c4055405180a200943ec4051805e22245d087671dea1f6200cc02f00320d8400686d0803300bc00c888910ba1f62027c6dd0a6242940db82cb03690066024821303be012444487d900520064b39821e808b185c30d8c68807f0864587400d801a0114027803f139e0e24969801306f200e41988c2329d637d40fd403f86be0114047803f1b7617948c283b9131500fe006804500a200fc02e840d00ee121202ec051001a0114079875906be013c01f80c5021a018a01fc051001a01141af808f01e6013c1b18759007e017402f80638a9200541fd405f89fe043202ec40d220e1cec3fe82de80a30034022835f011e01441b180f300ba00fc27c8547081a041c0b6405d801a01140fe852f03f501468e485350f8d013e006817f06be00340278cf5008a018c30f932101c61d9c3a3874528461654536404f801a086c0068045009e189cb39855b1609013e0228627001a018c30f87590e7e0bac420910714f65652022c00d008a0b3c00a8912808b03cc00682cf06be322c3ac861f18ae0cf40bf865680831e1c2828784801b0d8c0178041001a011409591d30f8d0116020800d2c52195413987670fca47dc0224041802a014402086550b9d01060288041139e4b4c4fe875b071235cc02e8331009d0106020805d001a04441198759021d01760068bdb06f20144646800d131e0254a374051801a01441c4805d0bca11042c591e5017d017602883890caa1d5c00a800d10b244ec2a7805d00910146b0f87570f0a1acc711835f01e6071400a800d1faa0144733807705ba195408d844123be1c42028c7570f0a1bdc7118cef091a308c0548696801b0d7c028805f001a023c07085e50f8e28cc72c405f8ec6003432a81130012173a028c00d0caa4e22006c38920860de4044805100be0034798405f939e01cc0898ddf00be045c00f80fb07b63c345e384d4822f044c4e78073088e03ee6ef83311f2a114c7d1405f80e6012402f845f0662111c225405186f24b4c4e781131bbe24ec028804900be117c1258ab080a34b4c1518379127602248218389139e1d6c0898ddf00a200c41718447022e33ec69f405186f2044c1af811d0082273c00f844725a60a8c49d83890eb635cc093909900a2)))) (q (q (ReplayFast.packedGroup 6 0x20c78481c306c618cc0244019ab5a005e045816b003201cc00b8306803300bc045891317b9005e2cc8019002e022c0178bdd27862a4a00bc8d70116187c0158017009601340b68d6122f6084c1f1808d14ee055c84989bd06c22912046c08b013e05b2025c743005e012c547408b803200542cc8c0b011e2ce4046800d15120dc40458cdd22d2301a047c0150b320d7c577836305aa0054504408d802a166400c84431815022e00a8ace810744ec0064081996203e406c407d8042057a032d681000100d682f8000802b00d401780151f1a086403285a705dd00de9598000802b0054032802f001a222401b853719ca0e7c03e940f0102182c6d385c7111e05243bc4081908e3e4203ec0190ce21aa420e95a709fa484c2b5406586c20052030c1d10012297202ec3eb0099016e8538af4809f016c02e804f1b9e28b2027c361009e0ea44d2807b161d013e027805b945a04940308e9716b9013e02d80650ee2013a032c065189501c69cb934480c301840388a2c80c304941af806080f70b541d6909304ee0d02027c05d18e217f403d8759075247ec5ae833b132245a4a868c6d18d2246c0278bb080cb3504784806480e30ea402e406da58e0002032c593181101868538b0e80bb0d8c5ae405b86c22c3a02bc671000101561f192f680870b5458e40238d6641344a040178e860582006c5a10099001e33e804c80033ff4011801700021f7402a800d000e008c0408017008600840178a9680ab001c006801700460204021802105ee22248e9805527be33346164055802e008c000867f26de005a011c0070106005c00687710046222402b806d168e2a5c1b883a100aa30b433f804d00b60eb41ee8c2080ab005c0118889000e0154560405b801a001c3b880170106008c444806d00ae2d1c54b83710fe9015e6e58023001a0d849ef8a46804700bc00b4007802e015c02d8c31000e0864039802280b7005c02e805b2c55017602d801700ae018404080010b360174610406180b60e8400b405b802e01cc02b8681152e020c5a386870016000202bc05b0426005c02b809f21260154523405b802e003467a925d01160064080405782d6005e02d8bd1002e30cc10c82ef05ea1cb408f863b07c60fc47de8bf2807b4edc31d4017801a01545808017010201c461e82d5237a0dbc0464017807a30fc02d8bd101062d2c0308c3d002e018461e8055160200f461f80831696015c54f82b900b62f443b880010a1e25bc19480c500ca022438b40658eb60244422406180aa2c0401e8c3f01062d2c02b8a9f00b62f443b880010a1e0184a2e93da802f005c614403d801a0d844b7800d160201942348ccd24ba020404c8395187a220c01e8a9e80cb00340468b0100fa0204009806480fb00343b8836f237e30f4036c61f0211016e006805b0ee201b461f8055160201f4619883d0abe30f4363846881070d8c006407d80aa020a036c00d00da30cc03e8361187a2c0407f8060811b0d8c5a5407d80da30cc038ce1900aa35a4580406d80b6098403b8683009a01545808e27187a1894724943b034e2a7a02dc05b00da30fa02dc00100b630cc341826080b701c4614805b000200342d9836328062d2a038c08112fa016e02d800080db0204006836116020d8c16a8b4b00ca004ca368c3280cb020458082d500022a7c1b491bd187a0bec03684690a8630ca030c16908d1015e15c962e80ab0d8400640518a1e0132023d0b504ee537a006c055009a003402b913b0092011c0284057801a015c2cc8a0280af00342cc91f7005e2a12006cffd001a286402a804d227603a49868bf2801b00345a58a19024a075403040559ffa168402b8c331aea015202bc055024a4c3c0068ffd0b4201545a581d5024a015c0538061a1722f4202dc4490145015e7fe84490b42028a02acffd0b422862028c02f011d009e30d875900ad005601781d0801b0144013800d01021d0c032801480a30ccc00a402786be01442348027187e25bc00a8b010a3a020402a86c71879015600a8b011b9605fc619405186be2c040288dcb1865014607f8b00804f25bc00a8027186605fc61e850308d205a4058402784324bcc849846907022c0200ac13f00e20144030805b00fa01340468015192633d430f840d0806084c013825d2102015203ec6870b2a4dbc542406180b656b4026807d00c226fa03ec05b001a0204028807d03fa1a1c0248a790426143c14194310e2209740e98a9a80fb018402dc05103a22a5c50a82d311c62fb402d863680a301f4028808f83a22a5c8fb8a14811b00341d0808080fb014409f8c33027e4bea028c051027e01c654f91f71431014600680810e860144024821300e24204015859f152901c60b08a9c80a3014454e80711926105c2068bf10b2a0132038c061014a2fc2028c00d005601c402680510b362a52038c7b90a5a441c9aa840d0c3e1b9202ac9bf050629e2019c75b071a0e4c9cf839106f648444ad86e91c461bac170805507b2125c9a4809709a610141bd82e110ae3b0c038820f0065002631b82f703a200243a3807d0b3e2d343f6876680fb0bdc0e8800900fa166407b407d96b6016e3a3913b009a012e343876680130bdc3b1800900b6006431b807d12fa012a03ec0190cfe44ec026405b8c6e016c004864b0e8e01f417b81d10e8e1d9c57087ed2276) (q (ReplayFast.packedGroup 6 0x9c3ad85f3003a479c01280c100622ddc01440318026009a014c019004e00748f3802501821bac1048d8d0032009c3ad801d086200a48f3802501820cfc2f986eb0f0239942588c3b06320c340c6402980320074013875b23ce0412012c75b0be61bac0404021809e372c048401d8032009c009801d0032009c3ad805f0dd6008cb388e0323aa363438c83d91c9e03b407e9037087204dc0278045025621e200ec019004e1d6c2f9872323aa00742fa8b76803b0064013875b0be61c8c8ea839b273d00663ac80190e460b2c00e83610ed2028407680890115007600c8dfb0eb60dec1c993a100820e444ec40198046008400c875b00260dec1c982e1067e4e841a583610722363401240198042008c02c83610eb252b44cd82e706be00641cb8c0506950066011899b0052041438c965b003a02b402486fd0b92006407683d91c9e257c07e804d00623de402980ea80430284010875929590086010957d112a040c5b840219da60082012c17d0f5e04648134021803202f41b080251c9e01340118137002e028c08180c70042095405d858f01c64c7c0099152818f013c33c897f23e1028e01283d90032393c05140bd803200941ec8e4f01fa028e4ad94f72215009600c8087010a02f4012837b06be0d840f88ed30222042408d811705a60bc40ed8e731b09022e02793df023502267fe80210236043c98f811680a7149452d8206804f3b4c0138ba9002d009e0298023004e04da029c023026e025c1698053009e0084a21809480f70b54169809680b3008c2e493af0e6618b44cd4053a7be025a024c0231cc62e6a011cccd09d20b241588e2306ce1e7c1d6810880332e9476980170056013c5ed94b5009a08643c78136802f006406e8049019e01ec06f8017029e013a00bc07b01be005c07c801901ba012406782b90046014c42482130a75014e03d80df002e03e400c80dd0092033c15c804d0a1e212473a94d504260f8c9d58088802f006406e801700a6016406f808b06de028a045c049019e00648b480dc80b3060c0118049019e006406e814f00b2013a024c023009244ec026808b0b3a0322045c02b0fda098402740498092037c07c80c701160322063c023005601f69b5804e8093008c063807d0091008e06c807b01be008c9dc93ed04260f8c0a2c649009d01ee051801700320374029836f00f5028e1b080a280130024b2c405b8012016a027c009009d010e0048042828700246b140678012019a05dc009017501160048044807f002401f40cb8012032a03cc00900f101be004806e828300245e6413d80120e1a08ac009022903be00480ee827700240ee406b801201aa09bc00908d104ce0049316825b00244a1412b80120fba094c0091bcd049e0048d2c824b00244a041238012255208ec0092a11046e00488a8822f0024437411380121a32088c0091305043e0048958821b00244d64109801223e2083c00915a904060048b5281ff00245b340fb80122a0a07cc00917c903d60048b3281e700245ea40f1801224da074c0091401038e0048a2281c3002451e40df801228ea06ec00916c903660048c16819f002463f40c980123152063c009134d03160048a608187002454840b98012316205ac009155502ce0048b688163002464140ab80122faa054c0091639029e0048ac8814b002460f40a380122c5a04fc00915d5026e0048b18812f0024529409580122bd2048c00911a1023e00488cc811b002456240838012278a031c00913a901860048a4080a70024640404b8012272a019c009141d00be0048c1a8047002460b930d147500661b1800914760d7c6e88b16802f002400c8b6501ba002416a80171cd228ea00cc009003231fc00b8a3b005e4e7462a40198012005c51d802f18aa006401183930eb6269ca56939f00820e44009804f00a600cc5f28b770fde024c02683ed017100be01194b90031008e004801714762b0c011931f182d008e0048ac312fa3154025800905a6008a00cc009162e0064017804b8012005c51d81db00e24e744cc802118fd00be004802e804751b4027401998aa25f400480171476557c60b40178012005c00c8c55009200842c98c16802f00241b18b6506c22c5c16a801705de13ec10c8023009d0066004801906c62d9200cc009003201260048361005f2c5c6e5804e804700240118c550026033463f402380120066015882318fd005e004916918fd00560048ac3158a1adc564400d80120cc400a80a9270600340a1846902fe0b243b08039029a0d7c01186fb2a7e005c4fc843d0ae90056006817f066208b411e8fcb06be00543228403082a393400bc009010e009423188d0802b00240bf8fcb06be0cc4164800d02860b043998d730df625047a686592472091411682c70296053443390e7087a1202006c015001a27c4105401580120cc416489430a7e3e8c0128503001b00240bf833105920b043b0835f1ae654fc4a086fb1e9a196400694d102962452006c0091286018a004c017005e006402580490056002400a800d1136177200bc0190096005c00a8061001200bc04189c3154629f4045c09308f501260248061805e005c0d7800c8093005c041802f00320124109804b002a002403089c31566085453e40738bde000200cc00d002e006400a8361005e4a349c9404b805e005c0068cef0aaa) (ReplayFast.packedGroup 6 0x7c248804f002e4f7c13080772c46025a020c363006d007e044801f276100de00980190136048406681068033003404f80910026026c01b80630146010400c8555009e00fc9798849026e0ae405f81068033014473a84c507c600642438491009e005c6d4837f133a3c02020c00d00be00dc043809500c6004c04d80a3011e027c47193b9261a387416c82d707e60f94109803f008201fc70c81370f8a005c7eb91cf1aed00de009809b06c600d64118106801b027c006801300ae026c0908511006a01ec04b82ef042600fc0d28017004a1ad4a0682770e2900d6009805701360484288875b06c6041c8b4945706ce00da006c09f0026015c04d812100c60fa41f1939d020e00d40a182f5009a0cc41c4803f039e00341e44035823e00d404340378d6601cc3c5402387e2241c41f8d5d026d00561b0801480434eac09b40158036049c1af80150042008c013c02b00b1008e0708e9701fd008601081011b9e038a010c01b0042164c07b4021827601c42c98032802b006c383801506be0084a5c80790276164c04240218092008401b82f480430d7c00a87070036005c0248fb9009e008435993db024900867dc804f05ea084c178872907fe09ec12e827700420d9c88d83ad0165008699b81650322192402a8032802b008400d8015004e374c053401580360d7c01080230096005400d80c327da013a00ac13d261e04f4383925d1c3204e419c86fb002a3852025c01b0016048c6e9402380c2012c005808280430d7c0298021009602d49ce80c480430b4c1af8053003601ac071802105a64204a368213009e1ee4032402186be014c169806b01c6020c0748511210251b401082130046013a035c01b11c601e2029d18506ce014c8b480c480a746141b39169003651ac07b40378426086403540278132029200dcf091ffa006c397804e8047386400b401b9e124f2c00d80530a45006e01183610036008c085952d21fe418c0698291026a106c1bf894b0fcd008e085801b0a9e47940728023082e22141bf952d20c6461c82880d519821362011c0e500fa042c0298ffd003654b4831918701aa0c74a31803701a2009c01180b680fb006c7fe924f2562403a029cf090036153c40a95ad0a9e15ac1f18052803740dc03e92b11e1202b4098801b1a8d02b609a836100fa047c6a38409015a274a03ed03700f902866e5804e81171d5c09b40899c32084c9d889c70505021e031812f012902160809285017101ae70c804e807b0fc401e4065806201e202fc54d00f1010e05280f7005e002c06140278a7e04b402f8f98803f124400b401182ca0192002c00f027e0014045801f00220cc405e401f81160bc485387290086019c3bb4001827e007c007813f000a0d8c000808b0662004403581250df63854013813880d70d7c04582f5214e0244281803e801f000409f808b2086003a002c005027e007a01dc08b214d000609f80010662007e045800f85e20d7c03d4001807604fc1b1806b010a0f240f4860906be361c27e801f0002022c05e8005001d007e6c3801f07aa2d42042c5e5027e171c045835f06ce021a035c5c7007601ac0f483c906be04fc0458085071202f2042c3670116021a035c13f007601ac1b385c7011602141af8087a14e499405440858bd21dfa035c36301160f240e7835f009b429c04f90b900c500ee09f80a100760b2402682c10116374c04585c705ea0bc4109872900b238645a493db002a1dd405340599f72013a020c21325ee0f8c9d5805880770f0409f8085009a022c3ae81710076079c0f1877d027201ac05d8141011215d42228e0b25ee51ac17a80ef07c6062c020403b827e0134042875d02e20f0401d80870113022c1c080050a06005c02790a704320254960809e810f01343ae8171027e022c04382f504264974077408781160d7ca35805a807704fc1b1803a810b119c04440818432020201dc087010a045c01d89b281130b0409f80bb011224843054089827e02ec04440bd80f60bc205dc08b06be02b685380908147024c04f404d809a02861db9184809b04fc05080a3015a04dc02680070f72103417f8363215902b609f80a1014602b405e80bb1a360d7c04f40bd81b604fc1b1814100d502ee1af80a30142036c09f82c91cc602b416082b1011654e44f68017024a429c04d8363005a0bd413d806a815b04dc51c8007009b0b24045835f0099028e050813f05820b1c16480a3015a02ec09288ef22f63c041e280e70c2502ee1e08fa6815b3fac381858c8147028404580a306c6187c09c92831c25028e164813f024a1bec045836302723882050c13f009e3ee4045c13f01150266097806081170d8c02440898bc615d2040c0172a5e019a02fcfa10b523a6a02cc219009d014e7fe81371452013a026d0a70135012608f8f09024d011622481128083113402640318b1e0132000c5db000100a67fe80ba804f1d840b84025a4ba04da011c0130131008607194570d6a04dc3ab82b909320eb200ec21928a21acc0bc963480330fb402640138032009c81b8019004e0094027802100261bac00e80291c06082200ec019004e2ea400b8025009e00740008023026e008400986eb147e213402686b31c0627ba012c0190061004e00c80270026006401390370032009c01080248053372c04f402599d6380c5bb401d8032))) (q (ReplayFast.packedGroup 5 0x1407a800f020e003400b86b704c63f4434d869d224e1cb424385c700220d1a006c0070042041a003c361001e00240028003250a0ae41d6837306de047404f80070c6206c402e808f0032005c033945128ae142c25d80af1aee20dc0224007809e00fc01e4005800e346c0038005001e02940fb80f68017098c00b400786c202540028091020e0024007800b001a019c0038013009e51442c98129024214ac4b440138122187492e8695013a2c1448e9332800f0d840338107015204dc315904b009e0d9ca28813706c2024400387d709da1ee4883873301ad00361b0862706c2041c00986250122003411a804f003a1a5c0944013815204dc35e862b009e51440d08006801f002400780050161003e00480ff0ee20d8404d811501360b54a6f95492125002e1b08009000a010c68d8009013600140838097001602a2004c00f003e002416a8013212606c402380a4803f002400f83610362025200fc015001202549dc8062801f03dc0d8800980120f8c00f8361020e003c849401f801203dc041955f002a041a004c3e300120d8400f8095014200a4324401f8012164c1b0801f004600ac03a4023a7f2013a00fc3e3001f084c10c81448013003c00f85930011007e09380268013002485380150241003e00980a50066061400a8094801b3c4c6394005800a003c00a800d024e001402d8d1b00c6203c083400d800a000403c83610026346c01a809a800b003400a8005024100362c98078800b346c03c4003801a000c0028023002e05a413181371bd201cc03440058026000c00d81830266429c0064003801a006c0018d1b0065000e1b1801b001a00bc16a800501ea008c00f80030bfa003419d803901f601bc7e24023801a008616a90930426386400fd46d009d00661f183f10031001603c800d0006424c109801f000a14440108023002d0086a15849107c60fc46bb8021009d008e0bb8023009d007e00f800c805f0194001401f8eb201b403981652802427a002c003002603fc00d802f0062003400982d5000617f4177946d11ea013c01c808c8007004c001810d0fb202e2001c003002e003419d8005003e04046e582b9009e032c109802584c65034012401f80ae005c00682631be254341b3801f1fa21a7407880f509260dac71892852b221e9200fc6b30d6a022c3c2400580760032001c00d0142007c0028363003603cc07180930012000a002d1fb001a0cec002401f803e040401b804f043225c47e082c5026d007e00f803782ee003200fc04f174225c409b400d802a0032001c7590c3e22440014019a2f6013a006c0130136027c0068019024200dc02080632762) (q (ReplayFast.packedGroup 2 0x40908095000a018c003809f03ae0db2003c003012a0004090803f04261ee40184003800a049c85340018002000a002c3630007000c00a83648007002400780050006001c055800d00160d84054400b8166005c15c833b001654bc016821301020094027400d800a000c0038361004202a2003c015000e) (ReplayFast.packedGroup 0 0x7fe801b002a00040018095000a4c3403140018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39383 : (runProg 6 (evenMask 217) (s39383,get4 s39383 0) p39383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [2, 4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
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
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h12 h22 h26 h28 h30 h44 h46 h54 h61 h64 h76 h84 h90 h94 h107 h116
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u86 := (R u22 Z1076 22)
  have u43 := (R u107 Z2189 107)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s39383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z843 65),Z5010,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1740,Z5773,Z1740,Z1740⟩,⟨(R u44 Z2461 44),Z7112,(R u44 Z2461 44),(R u44 Z2461 44)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4324,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R (R u22 Z1100 22) u30 30) u54 54) u150 150),Z5461,(R (R (R (R u22 Z1100 22) u30 30) u54 54) u150 150),(R (R (R (R u22 Z1100 22) u30 30) u54 54) u150 150)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5871,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2677,(R Z7322 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z369 71),Z4469,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1360,Z5564,Z1360,Z1360⟩,⟨(R u71 Z2021 71),Z6815,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2875,(R Z7525 u28 28),Z2875,Z2875⟩⟩,⟨⟨Z651,Z4666,Z651,Z651⟩,⟨Z1580,Z5666,Z1580,Z1580⟩,⟨(R u107 Z2235 107),(R Z6936 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3257,(R Z7721 u116 116),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3696,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,Z5039,Z917,Z917⟩,⟨Z1761,Z5817,Z1761,Z1761⟩,⟨(R u121 Z2541 121),(R Z7172 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z296 u86 86),Z4356,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u71 Z1163 71),Z5487,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1899,Z6733,Z1899,Z1899⟩,⟨Z2757,Z7369,Z2757,Z2757⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),Z4504,(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨Z1386,Z5590,Z1386,Z1386⟩,⟨Z2058,(R Z6841 u28 28),Z2058,Z2058⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7589 u28 28),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u94 Z692 94),Z4708,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1602,Z5690,Z1602,Z1602⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6976,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3357,(R Z7760 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3824,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z999 84),Z5056,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u107 Z1799 107),Z5836,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7221,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z320 71),Z4400,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1213 84),Z5503,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1937,Z6765,Z1937,Z1937⟩,⟨Z2832,(R Z7444 u28 28),Z2832,Z2832⟩⟩,⟨⟨Z493,Z4564,Z493,Z493⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5615,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2078,Z6868,Z2078,Z2078⟩,⟨Z3018,(R Z7643 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z740 71),Z4959,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u94 Z1643 94),Z5706,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7020 u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4100,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u22 Z1030 22),Z5441,(R u22 Z1030 22),(R u22 Z1030 22)⟩,⟨Z1830,Z5854,Z1830,Z1830⟩,⟨Z2656,Z7278,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z337 7),Z4440,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1274 121),Z5527,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1984 7),Z6792,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2855,(R Z7491 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u44 (R u12 Z561 12) 44),Z4625,(R u44 (R u12 Z561 12) 44),(R u44 (R u12 Z561 12) 44)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5645,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2136,Z6895,Z2136,Z2136⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7673,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z788,Z4986,Z788,Z788⟩,⟨(R u65 Z1704 65),Z5744,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2431,(R Z7072 u28 28),Z2431,Z2431⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),Z5016,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1746,Z5777,Z1746,Z1746⟩,⟨Z2489,(R Z7128 u28 28),Z2489,Z2489⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4332,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),Z5467,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1873,Z6715,Z1873,Z1873⟩,⟨(R Z2688 u20 20),Z7335,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R u1 Z398 1),Z4476,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1365 u28 28) u155 155),Z5571,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2032,Z6820,Z2032,Z2032⟩,⟨Z2884,Z7533,Z2884,Z2884⟩⟩,⟨⟨Z657,Z4676,Z657,Z657⟩,⟨Z1586,Z5670,Z1586,Z1586⟩,⟨(R (R u107 Z2239 107) u108 108),Z6950,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7735 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3752,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z943,Z5043,Z943,Z943⟩,⟨Z1765,Z5821,Z1765,Z1765⟩,⟨(R u121 Z2548 121),Z7189,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4364,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),Z5491,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1905,Z6749,Z1905,Z1905⟩,⟨(R (R Z2766 u118 118) u125 125),Z7399,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),Z4510,(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨Z1390,Z5595,Z1390,Z1390⟩,⟨Z2064,(R (R Z6846 u28 28) u116 116),Z2064,Z2064⟩,⟨(R u57 Z2941 57),(R Z7594 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4719,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,Z5694,Z1606,Z1606⟩,⟨Z2310,Z6986,Z2310,Z2310⟩,⟨Z3375,(R Z7774 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1007 84),Z5424,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1818,Z5840,Z1818,Z1818⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7232,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z325 71),Z4411,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1226 84),Z5508,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6769 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2838,Z7461,Z2838,Z2838⟩⟩,⟨⟨(R u107 Z532 107),Z4570,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u94 Z1474 94),Z5627,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2082,(R Z6876 u116 116),Z2082,Z2082⟩,⟨(R u57 Z3029 57),(R Z7649 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z748 71),Z4963,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1657 u128 128),Z5713,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2403,Z7038,Z2403,Z2403⟩,Z3447⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4112,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1064,Z5447,Z1064,Z1064⟩,⟨Z1834,Z5858,Z1834,Z1834⟩,⟨(R Z2660 u116 116),Z7293,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4450,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1280 121),Z5531,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1992 7),(R Z6796 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2859,Z7503,Z2859,Z2859⟩⟩,⟨⟨Z620,Z4635,Z620,Z620⟩,⟨Z1554,Z5652,Z1554,Z1554⟩,⟨Z2171,Z6900,Z2171,Z2171⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R Z7688 u28 28),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z804,Z4994,Z804,Z804⟩,⟨Z1720,Z5751,Z1720,Z1720⟩,⟨Z2435,Z7084,Z2435,Z2435⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3663,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,Z5020,Z859,Z859⟩,⟨Z1752,Z5781,Z1752,Z1752⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z7134 u28 28),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨(R u22 Z264 22),Z4342,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R u7 Z1141 7),Z5471,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1879,Z6719,Z1879,Z1879⟩,⟨(R Z2692 u20 20),(R Z7341 u116 116),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u65 Z422 65),Z4488,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1372,Z5578,Z1372,Z1372⟩,⟨Z2044,Z6828,Z2044,Z2044⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7570,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4688,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1591,Z5682,Z1591,Z1591⟩,⟨(R u44 Z2254 44),(R Z6961 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3321,(R Z7748 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3757,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z948 84),Z5047,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1788,Z5825,Z1788,Z1788⟩,⟨Z2560,Z7196,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z309 7),Z4374,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1182,Z5495,Z1182,Z1182⟩,⟨Z1920,Z6753,Z1920,Z1920⟩,⟨(R Z2771 u125 125),Z7417,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z473,Z4541,Z473,Z473⟩,⟨(R u84 Z1425 84),Z5605,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2070,Z6855,Z2070,Z2070⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7612,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u7 Z719 7),Z4730,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5698,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6994 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3385,(R Z7806 u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4067,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1017 84),Z5428,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1822,Z5845,Z1822,Z1822⟩,⟨Z2620,Z7247,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z329 71),Z4416,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,Z5516,Z1235,Z1235⟩,⟨Z1963,Z6780,Z1963,Z1963⟩,⟨Z2847,(R Z7472 u116 116),Z2847,Z2847⟩⟩,⟨⟨(R u12 Z547 12),Z4576,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u94 Z1479 94),Z5634,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u121 Z2115 121),Z6887,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3046 121),Z7654,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z761,Z4972,Z761,Z761⟩,⟨(R u1 Z1672 1),Z5730,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2415,Z7054,Z2415,Z2415⟩,Z3472⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4120,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1073 u86 86),Z5451,(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨(R u44 Z1838 44),Z5862,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2664 u116 116),Z7301,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4459,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z5546,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u7 Z1997 7),Z6805,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2864,Z7511,Z2864,Z2864⟩⟩,⟨⟨Z629,Z4646,Z629,Z629⟩,⟨Z1560,Z5657,Z1560,Z1560⟩,⟨(R (R Z2187 u110 110) u122 122),Z6906,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3211,Z7697,Z3211,Z3211⟩⟩,⟨⟨Z808,Z4998,Z808,Z808⟩,⟨Z1729,Z5765,Z1729,Z1729⟩,⟨(R u107 Z2440 107),Z7089,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 (R u22 Z882 22) 26),Z5034,(R u26 (R u22 Z882 22) 26),(R u26 (R u22 Z882 22) 26)⟩,⟨Z1757,Z5785,Z1757,Z1757⟩,⟨(R u57 Z2512 57),Z7152,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z288,Z4347,Z288,Z288⟩,⟨(R u7 Z1148 7),Z5483,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1894,Z6725,Z1894,Z1894⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7356 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z430 65),Z4494,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1378,Z5584,Z1378,Z1378⟩,⟨Z2053,Z6833,Z2053,Z2053⟩,⟨Z2914,(R Z7578 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u94 Z681 94),Z4700,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1597,Z5686,Z1597,Z1597⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6970,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3327,(R Z7754 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3800,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z961,Z5051,Z961,Z961⟩,⟨(R u107 Z1793 107),Z5831,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7204,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z316 7),Z4391,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u22 Z1197 22),Z5499,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z1924,Z6758,Z1924,Z1924⟩,⟨Z2828,Z7438,Z2828,Z2828⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4548,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5611,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2074,Z6863,Z2074,Z2074⟩,⟨(R u121 Z2961 121),Z7635,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4954,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u94 Z1635 94),Z5702,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2334,(R Z7000 u28 28),Z2334,Z2334⟩,⟨Z3425,(R Z7830 u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4082,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5433,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u44 Z1826 44),Z5850,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2639 u179 179),Z7259,(R Z2639 u179 179),(R Z2639 u179 179)⟩⟩,⟨⟨(R u71 Z333 71),Z4424,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5522,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6785,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2851,Z7478,Z2851,Z2851⟩⟩,⟨⟨(R u44 (R u12 Z553 12) 44),Z4584,(R u44 (R u12 Z553 12) 44),(R u44 (R u12 Z553 12) 44)⟩,⟨Z1487,Z5639,Z1487,Z1487⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6891 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7665 u116 116),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z772,Z4979,Z772,Z772⟩,⟨(R u65 Z1695 65),Z5739,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2427 u43 43),Z7062,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3501⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4320,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u22 Z1079 22),Z5456,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z1857,Z5866,Z1857,Z1857⟩,⟨Z2669,(R Z7310 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z365 71),Z4464,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1352,Z5559,Z1352,Z1352⟩,⟨(R u71 Z2013 71),Z6809,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2869,(R Z7520 u116 116),Z2869,Z2869⟩⟩,⟨⟨Z644,Z4653,Z644,Z644⟩,⟨Z1574,Z5661,Z1574,Z1574⟩,⟨(R u107 Z2230 107),Z6920,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z7712,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u1 Z814 1),Z5005,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1735,Z5769,Z1735,Z1735⟩,⟨(R u107 Z2446 107),(R Z7097 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z5013,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1741,Z5774,Z1741,Z1741⟩,⟨Z2463,Z7117,Z2463,Z2463⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4328,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R (R u22 Z1101 22) u30 30) u54 54) u150 150),Z5462,(R (R (R (R u22 Z1101 22) u30 30) u54 54) u150 150),(R (R (R (R u22 Z1101 22) u30 30) u54 54) u150 150)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5872,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2678,Z7326,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z370 71),Z4471,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1362 u28 28) u155 155),Z5566,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R u71 Z2022 71),Z6817,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2876,(R Z7526 u28 28),Z2876,Z2876⟩⟩,⟨⟨Z652,Z4668,Z652,Z652⟩,⟨Z1583,Z5667,Z1583,Z1583⟩,⟨(R (R u107 Z2236 107) u108 108),Z6940,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7722,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3725,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z938 u20 20),Z5040,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1762,Z5818,Z1762,Z1762⟩,⟨(R u121 Z2542 121),Z7176,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z297 u86 86),Z4359,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u71 Z1165 71),Z5488,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1900,(R Z6738 u28 28),Z1900,Z1900⟩,⟨Z2758,(R Z7375 u116 116),Z2758,Z2758⟩⟩,⟨⟨(R u26 Z446 26),Z4505,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1387,Z5591,Z1387,Z1387⟩,⟨Z2059,(R Z6842 u28 28),Z2059,Z2059⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z7590 u28 28),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u94 Z695 94),Z4710,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1603,Z5691,Z1603,Z1603⟩,⟨(R u44 (R Z2263 u43 43) 44),(R Z6980 u116 116),(R u44 (R Z2263 u43 43) 44),(R u44 (R Z2263 u43 43) 44)⟩,⟨Z3359,(R (R Z7761 u28 28) u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3825,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1001 84),Z5419,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u107 Z1805 107),Z5837,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7227,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z321 71),Z4403,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1215 84),Z5504,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6766,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2833,(R Z7447 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u12 Z496 12),Z4565,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5616,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2079,Z6869,Z2079,Z2079⟩,⟨(R u57 Z3019 57),(R Z7645 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4960,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u94 Z1644 94),Z5707,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7021,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4103,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u22 Z1032 22),Z5443,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1831,Z5855,Z1831,Z1831⟩,⟨Z2657,Z7280,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z338 7),Z4442,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),Z5528,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1986 7),Z6793,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2856,Z7495,Z2856,Z2856⟩⟩,⟨⟨(R u44 (R u12 Z564 12) 44),Z4627,(R u44 (R u12 Z564 12) 44),(R u44 (R u12 Z564 12) 44)⟩,⟨(R u126 (R u94 Z1542 94) 126),Z5646,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R u44 Z2140 44),Z6896,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3071,Z7675,Z3071,Z3071⟩⟩,⟨⟨Z794,Z4989,Z794,Z794⟩,⟨Z1712,Z5745,Z1712,Z1712⟩,⟨(R u107 Z2432 107),Z7076,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),Z5017,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1749,Z5778,Z1749,Z1749⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z7130 u28 28),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4339,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),Z5468,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1874,Z6716,Z1874,Z1874⟩,⟨(R Z2689 u20 20),Z7336,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u65 Z415 65),Z4484,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1366 u28 28) u155 155),Z5572,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨Z2033,Z6822,Z2033,Z2033⟩,⟨Z2885,Z7540,Z2885,Z2885⟩⟩,⟨⟨Z663,Z4682,Z663,Z663⟩,⟨Z1588,Z5671,Z1588,Z1588⟩,⟨(R (R u107 Z2240 107) u108 108),Z6953,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨(R Z3263 u125 125),(R (R Z7739 u28 28) u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3753,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z944 84),Z5044,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1768,Z5822,Z1768,Z1768⟩,⟨(R u121 Z2550 121),Z7190,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4367,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),Z5492,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1911,Z6750,Z1911,Z1911⟩,⟨(R (R Z2767 u118 118) u125 125),Z7403,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z4511,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨Z1391,Z5596,Z1391,Z1391⟩,⟨Z2067,(R Z6847 u28 28),Z2067,Z2067⟩,⟨(R u57 Z2945 57),(R (R Z7595 u28 28) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4722,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1614,Z5695,Z1614,Z1614⟩,⟨Z2313,(R Z6990 u116 116),Z2313,Z2313⟩,⟨Z3380,Z7782,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3914,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1008 84),Z5425,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1819,Z5841,Z1819,Z1819⟩,⟨Z2613,(R Z7238 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z326 71),Z4412,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1227 84),Z5509,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1951,Z6772,Z1951,Z1951⟩,⟨Z2839,Z7462,Z2839,Z2839⟩⟩,⟨⟨(R u107 Z535 107),Z4571,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u94 Z1475 94),Z5630,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2083,Z6884,Z2083,Z2083⟩,⟨(R u57 Z3031 57),(R (R Z7650 u28 28) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z749 71),Z4964,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1659,Z5714,Z1659,Z1659⟩,⟨Z2404,Z7041,Z2404,Z2404⟩,Z3449⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4114,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1067,Z5448,Z1067,Z1067⟩,⟨(R u44 Z1835 44),Z5859,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2661 u116 116),Z7295,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4452,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1282 u90 90),Z5540,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u7 Z1993 7),Z6799,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2860,Z7505,Z2860,Z2860⟩⟩,⟨⟨Z621,Z4636,Z621,Z621⟩,⟨Z1555,Z5653,Z1555,Z1555⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z6901,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7691 u28 28),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z805 u76 76),Z4995,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1723,Z5752,Z1723,Z1723⟩,⟨Z2437,(R Z7085 u28 28),Z2437,Z2437⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3665,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,Z5029,Z864,Z864⟩,⟨Z1753,Z5782,Z1753,Z1753⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R Z7135 u28 28) u116 116),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u22 Z267 22),Z4343,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u7 Z1143 7),Z5472,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1885,Z6720,Z1885,Z1885⟩,⟨Z2719,Z7342,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z424 65),Z4490,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,Z5579,Z1373,Z1373⟩,⟨Z2045,(R Z6829 u28 28),Z2045,Z2045⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7571,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4691,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1592,Z5683,Z1592,Z1592⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6964,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3322,(R Z7749 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z950 84),Z5048,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1789 u43 43),Z5826,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2564,(R Z7200 u116 116),Z2564,Z2564⟩⟩,⟨⟨(R u7 Z310 7),Z4376,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u22 Z1184 22),Z5496,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z1921,(R Z6754 u28 28),Z1921,Z1921⟩,⟨Z2825,Z7426,Z2825,Z2825⟩⟩,⟨⟨Z484,Z4543,Z484,Z484⟩,⟨Z1427,Z5606,Z1427,Z1427⟩,⟨Z2071,Z6856,Z2071,Z2071⟩,⟨(R u121 Z2955 121),Z7622,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4732,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5699,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6995 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3386,(R Z7815 u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4072,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5429,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u44 Z1823 44),Z5846,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2623,(R Z7248 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z330 71),Z4419,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5517,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6781,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2848,Z7474,Z2848,Z2848⟩⟩,⟨⟨(R u12 Z548 12),Z4578,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u94 Z1481 94),Z5636,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u121 Z2117 121),Z6888,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7659,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u12 Z769 12),Z4975,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u65 Z1689 65),Z5732,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2423 u43 43),Z7056,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3475⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4315,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1074 u86 86),Z5452,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1845,Z5863,Z1845,Z1845⟩,⟨Z2665,(R Z7305 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z362 71),Z4460,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z5548,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,⟨(R u71 Z2007 71),Z6806,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2865,(R Z7512 u28 28),Z2865,Z2865⟩⟩,⟨⟨Z632,Z4648,Z632,Z632⟩,⟨Z1562,Z5658,Z1562,Z1562⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z6911,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3231,Z7699,Z3231,Z3231⟩⟩,⟨⟨(R Z809 u76 76),Z4999,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1730,Z5766,Z1730,Z1730⟩,⟨Z2441,Z7090,Z2441,Z2441⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z894 84),Z5036,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1758,Z5786,Z1758,Z1758⟩,⟨(R u57 Z2518 57),Z7158,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z291,Z4348,Z291,Z291⟩,⟨(R u7 Z1149 7),Z5484,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1895,Z6728,Z1895,Z1895⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7357 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z431 65),Z4496,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,Z5585,Z1379,Z1379⟩,⟨Z2055,Z6836,Z2055,Z2055⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7582,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u94 Z684 94),Z4702,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1598,Z5687,Z1598,Z1598⟩,⟨(R u44 Z2259 44),(R Z6972 u28 28),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3351,(R Z7756 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3821,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,Z5052,Z969,Z969⟩,⟨Z1794,Z5832,Z1794,Z1794⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7206,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z317 7),Z4392,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u22 Z1198 22),Z5500,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z1925,Z6761,Z1925,Z1925⟩,⟨Z2829,Z7439,Z2829,Z2829⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4560,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1447,Z5612,Z1447,Z1447⟩,⟨Z2075,Z6864,Z2075,Z2075⟩,⟨(R u121 Z2962 121),Z7637,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z733 71),Z4955,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1637,Z5703,Z1637,Z1637⟩,⟨Z2336,Z7001,Z2336,Z2336⟩,⟨Z3427,(R Z7835 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4084,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5436,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u44 Z1827 44),Z5851,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2651,Z7266,Z2651,Z2651⟩⟩,⟨⟨Z334,Z4428,Z334,Z334⟩,⟨(R u57 Z1248 57),Z5524,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6786,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2852,(R Z7481 u116 116),Z2852,Z2852⟩⟩,⟨⟨(R u44 (R u12 Z555 12) 44),Z4586,(R u44 (R u12 Z555 12) 44),(R u44 (R u12 Z555 12) 44)⟩,⟨Z1490,Z5640,Z1490,Z1490⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6892,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3057 121),Z7667,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z774,Z4981,Z774,Z774⟩,⟨(R u65 Z1698 65),Z5740,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2428 107),Z7067,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3503⟩⟩,⟨⟨⟨Z194,Z4321,Z194,Z194⟩,⟨(R u22 Z1082 22),Z5457,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5867,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2671,Z7314,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z366 71),Z4466,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1353,Z5560,Z1353,Z1353⟩,⟨(R u71 Z2016 71),Z6810,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2872,Z7521,Z2872,Z2872⟩⟩,⟨⟨Z646,Z4654,Z646,Z646⟩,⟨Z1577,Z5662,Z1577,Z1577⟩,⟨(R u107 Z2232 107),(R Z6922 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z7717,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u1 Z817 1),Z5006,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1736,Z5770,Z1736,Z1736⟩,⟨Z2451,Z7101,Z2451,Z2451⟩,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),Z5014,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1743,Z5775,Z1743,Z1743⟩,⟨(R u44 Z2472 44),(R Z7118 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4329,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R (R u22 Z1102 22) u30 30) u54 54) u150 150),Z5465,(R (R (R (R u22 Z1102 22) u30 30) u54 54) u150 150),(R (R (R (R u22 Z1102 22) u30 30) u54 54) u150 150)⟩,⟨(R (R Z1870 u108 108) u116 116),Z6713,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2680,(R Z7333 u28 28),Z2680,Z2680⟩⟩,⟨⟨Z387,Z4472,Z387,Z387⟩,⟨(R (R Z1363 u28 28) u155 155),Z5567,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u71 Z2023 71),Z6818,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2877,(R (R Z7529 u28 28) u116 116),Z2877,Z2877⟩⟩,⟨⟨Z653,Z4670,Z653,Z653⟩,⟨Z1584,Z5668,Z1584,Z1584⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6944 u116 116),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7732 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3729,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z940 u20 20),Z5041,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1763,Z5819,Z1763,Z1763⟩,⟨(R u121 Z2544 121),Z7182,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R Z298 u86 86),Z4360,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u71 Z1167 71),Z5489,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1902,Z6742,Z1902,Z1902⟩,⟨Z2761,Z7377,Z2761,Z2761⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z4506,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1388,Z5592,Z1388,Z1388⟩,⟨Z2061,(R Z6843 u28 28),Z2061,Z2061⟩,⟨(R u57 Z2939 57),(R Z7591 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z700 u110 110),Z4712,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1604,Z5692,Z1604,Z1604⟩,⟨Z2295,Z6981,Z2295,Z2295⟩,⟨Z3372,(R Z7762 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1002 84),Z5421,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u107 Z1808 107),Z5838,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7229,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z322 71),Z4404,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1217,Z5506,Z1217,Z1217⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6767,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2834,(R (R Z7451 u28 28) u116 116),Z2834,Z2834⟩⟩,⟨⟨(R Z519 u43 43),Z4567,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5625,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2080,Z6871,Z2080,Z2080⟩,⟨(R u57 Z3020 57),(R Z7646 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z745 71),Z4961,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u94 Z1646 94),Z5711,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R Z2347 u125 125),(R Z7025 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3445⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4104,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,Z5444,Z1049,Z1049⟩,⟨(R u44 Z1832 44),Z5856,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2658,(R Z7281 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z339 7),Z4447,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),Z5529,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1987 7),Z6794,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2857,Z7501,Z2857,Z2857⟩⟩,⟨⟨Z599,Z4628,Z599,Z599⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z5648,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u44 Z2151 44),Z6898,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u44 Z3079 44),(R Z7676 u116 116),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z799,Z4990,Z799,Z799⟩,⟨Z1717,Z5748,Z1717,Z1717⟩,⟨(R u107 Z2433 107),Z7081,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),Z5018,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1750,Z5779,Z1750,Z1750⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z7131 u28 28),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩⟩,⟨⟨Z247,Z4340,Z247,Z247⟩,⟨(R u7 Z1137 7),Z5469,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1876,Z6717,Z1876,Z1876⟩,⟨(R Z2690 u20 20),Z7337,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u65 Z418 65),Z4485,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1368,Z5574,Z1368,Z1368⟩,⟨Z2041,Z6823,Z2041,Z2041⟩,⟨Z2888,Z7554,Z2888,Z2888⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4683,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1589,Z5680,Z1589,Z1589⟩,⟨(R u107 Z2241 107),(R Z6957 u116 116),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3318,(R Z7743 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3754,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z945 84),Z5045,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1777,Z5823,Z1777,Z1777⟩,⟨(R u121 Z2551 121),Z7191,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4371,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),Z5493,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1914,Z6751,Z1914,Z1914⟩,⟨(R (R Z2769 u118 118) u125 125),Z7405,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u26 Z457 26),Z4512,(R u26 Z457 26),(R u26 Z457 26)⟩,⟨Z1392,Z5597,Z1392,Z1392⟩,⟨Z2068,Z6849,Z2068,Z2068⟩,⟨(R u57 Z2946 57),(R Z7596 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4724,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5696,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6991,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3382,Z7786,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3962,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1010 84),Z5426,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u44 Z1820 44),Z5842,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2618,Z7240,Z2618,Z2618⟩⟩,⟨⟨(R u71 Z327 71),Z4413,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1228,Z5511,Z1228,Z1228⟩,⟨Z1954,Z6773,Z1954,Z1954⟩,⟨Z2842,(R Z7466 u116 116),Z2842,Z2842⟩⟩,⟨⟨(R u107 Z538 107),Z4572,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u94 Z1476 94),Z5632,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u57 Z2089 57),Z6885,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),(R Z7651 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z751 71),Z4965,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1663 1),Z5715,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2409,(R Z7043 u28 28),Z2409,Z2409⟩,Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4115,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1070 u86 86),Z5449,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u44 Z1836 44),Z5860,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2662 u116 116),Z7296,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z343 7),Z4456,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u26 Z1296 26),Z5544,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u7 Z1995 7),Z6800,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2862,Z7506,Z2862,Z2862⟩⟩,⟨⟨Z623,Z4640,Z623,Z623⟩,⟨Z1556,Z5655,Z1556,Z1556⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z6903,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R Z7695 u28 28) u116 116),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R Z806 u76 76),Z4996,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1724,Z5762,Z1724,Z1724⟩,⟨(R u107 Z2438 107),Z7087,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u26 (R u22 Z869 22) 26),Z5030,(R u26 (R u22 Z869 22) 26),(R u26 (R u22 Z869 22) 26)⟩,⟨Z1754,Z5783,Z1754,Z1754⟩,⟨Z2507,(R Z7136 u28 28),Z2507,Z2507⟩⟩,⟨⟨Z269,Z4344,Z269,Z269⟩,⟨(R u7 Z1145 7),Z5481,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1888,(R Z6721 u28 28),Z1888,Z1888⟩,⟨Z2735,Z7347,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z427 65),Z4491,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1375,Z5580,Z1375,Z1375⟩,⟨Z2047,Z6831,Z2047,Z2047⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7572,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z679,Z4696,Z679,Z679⟩,⟨Z1594,Z5684,Z1594,Z1594⟩,⟨(R u44 Z2256 44),Z6965,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3323,(R (R Z7752 u28 28) u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3795,Z35,Z35⟩,⟨(R u84 Z952 84),Z5049,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1790 u43 43),Z5827,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2576,Z7201,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z314 7),Z4383,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1191,Z5497,Z1191,Z1191⟩,⟨Z1922,Z6756,Z1922,Z1922⟩,⟨Z2826,Z7428,Z2826,Z2826⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4544,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u84 Z1429 84),Z5609,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2072,Z6857,Z2072,Z2072⟩,⟨(R u121 Z2956 121),(R Z7633 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4952,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u94 Z1633 94),Z5700,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R (R Z2321 u61 61) u173 173),(R Z6996 u28 28),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3388,Z7822,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4076,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5430,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1824,Z5848,Z1824,Z1824⟩,⟨Z2632,(R Z7251 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z331 71),Z4420,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5519,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z1973 u118 118),Z6782,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2849,Z7476,Z2849,Z2849⟩⟩,⟨⟨(R u44 (R u12 Z550 12) 44),Z4580,(R u44 (R u12 Z550 12) 44),(R u44 (R u12 Z550 12) 44)⟩,⟨Z1484,Z5637,Z1484,Z1484⟩,⟨(R u121 Z2119 121),Z6889,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3048 121),Z7660,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z770 12),Z4977,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1692 65),Z5736,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2425,Z7057,Z2425,Z2425⟩,Z3498⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4316,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1075,Z5453,Z1075,Z1075⟩,⟨Z1848,Z5864,Z1848,Z1848⟩,⟨Z2667,Z7308,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z363 71),Z4462,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z5549,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u71 Z2010 71),Z6807,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2866,Z7513,Z2866,Z2866⟩⟩,⟨⟨Z635,Z4651,Z635,Z635⟩,⟨Z1563,Z5659,Z1563,Z1563⟩,⟨(R u107 Z2226 107),Z6917,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z7704,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R Z810 u76 76),Z5000,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1732,Z5767,Z1732,Z1732⟩,⟨Z2443,Z7092,Z2443,Z2443⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3692,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z906 84),Z5037,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1759,Z5787,Z1759,Z1759⟩,⟨(R u121 Z2535 121),Z7160,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R Z294 u86 86),Z4352,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u71 Z1158 71),Z5485,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1897,Z6730,Z1897,Z1897⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7360 u28 28) u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z436,Z4500,Z436,Z436⟩,⟨Z1381,Z5586,Z1381,Z1381⟩,⟨Z2056,Z6838,Z2056,Z2056⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7587,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z689,Z4703,Z689,Z689⟩,⟨Z1600,Z5688,Z1600,Z1600⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6973,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3352,(R (R Z7757 u28 28) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3822,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z997 84),Z5054,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u107 Z1796 107),Z5833,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7209,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z318 71),Z4396,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1202,Z5501,Z1202,Z1202⟩,⟨Z1928,(R Z6762 u116 116),Z1928,Z1928⟩,⟨Z2830,(R Z7442 u116 116),Z2830,Z2830⟩⟩,⟨⟨(R Z491 u90 90),Z4561,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1461,Z5613,Z1461,Z1461⟩,⟨Z2076,Z6866,Z2076,Z2076⟩,⟨(R u121 Z2963 121),(R Z7641 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z736 71),Z4956,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1638,Z5704,Z1638,Z1638⟩,⟨(R (R Z2342 u110 110) u125 125),Z7003,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3428,Z7841,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4092,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,Z5437,Z1023,Z1023⟩,⟨Z1828,Z5852,Z1828,Z1828⟩,⟨Z2652,Z7272,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z335 7),Z4430,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1253 57),Z5525,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1977,Z6787,Z1977,Z1977⟩,⟨Z2853,Z7482,Z2853,Z2853⟩⟩,⟨⟨(R u12 Z557 12),Z4587,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1499 u125 125),Z5641,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2126 121),Z6893,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7668,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u12 Z777 12),Z4984,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u65 Z1701 65),Z5741,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2429,Z7068,Z2429,Z2429⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4322,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u22 Z1088 22),Z5458,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R Z1866 u108 108),Z5868,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2672,(R Z7318 u116 116),Z2672,Z2672⟩⟩,⟨⟨(R u71 Z367 71),Z4467,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1358,Z5561,Z1358,Z1358⟩,⟨(R u71 Z2018 71),Z6811,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2873,(R Z7522 u28 28),Z2873,Z2873⟩⟩,⟨⟨Z647,Z4660,Z647,Z647⟩,⟨Z1578,Z5664,Z1578,Z1578⟩,⟨(R u107 Z2233 107),Z6926,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3254,Z7718,Z3254,Z3254⟩⟩,⟨⟨(R u1 Z823 1),Z5008,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1738,Z5771,Z1738,Z1738⟩,⟨Z2454,Z7107,Z2454,Z2454⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),Z5015,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,Z5776,Z1744,Z1744⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7122,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4331,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,Z5466,Z1129,Z1129⟩,⟨Z1871,Z6714,Z1871,Z1871⟩,⟨Z2683,Z7334,Z2683,Z2683⟩⟩,⟨⟨(R u1 Z392 1),Z4474,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5570,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2030,(R Z6819 u28 28),Z2030,Z2030⟩,⟨Z2878,(R Z7530 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z654,Z4674,Z654,Z654⟩,⟨Z1585,Z5669,Z1585,Z1585⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6949 u28 28),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7734 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3750,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z942 u20 20),Z5042,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1764,Z5820,Z1764,Z1764⟩,⟨(R u121 Z2547 121),Z7188,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4362,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1169 71),Z5490,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1903,Z6748,Z1903,Z1903⟩,⟨Z2764,Z7383,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z453 12),Z4508,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1389,Z5593,Z1389,Z1389⟩,⟨Z2062,(R Z6845 u28 28),Z2062,Z2062⟩,⟨(R u57 Z2940 57),(R Z7592 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z705,Z4716,Z705,Z705⟩,⟨Z1605,Z5693,Z1605,Z1605⟩,⟨Z2308,Z6983,Z2308,Z2308⟩,⟨Z3373,(R (R Z7768 u28 28) u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1004 84),Z5423,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1814,Z5839,Z1814,Z1814⟩,⟨(R (R Z2611 u118 118) u122 122),Z7230,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z324 71),Z4408,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1225 84),Z5507,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6768,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2836,Z7455,Z2836,Z2836⟩⟩,⟨⟨Z531,Z4568,Z531,Z531⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5626,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2081,Z6873,Z2081,Z2081⟩,⟨(R u57 Z3022 57),(R Z7647 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z746 71),Z4962,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1649,Z5712,Z1649,Z1649⟩,⟨Z2401,(R Z7036 u116 116),Z2401,Z2401⟩,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4108,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1060,Z5446,Z1060,Z1060⟩,⟨(R u44 Z1833 44),Z5857,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2659,Z7282,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z340 7),Z4448,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),Z5530,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1990 7),Z6795,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2858,(R Z7502 u28 28),Z2858,Z2858⟩⟩,⟨⟨Z609,Z4632,Z609,Z609⟩,⟨Z1553,Z5650,Z1553,Z1553⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6899 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7677,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z800,Z4992,Z800,Z800⟩,⟨Z1718,Z5750,Z1718,Z1718⟩,⟨(R u107 Z2434 107),Z7083,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),Z5019,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1751,Z5780,Z1751,Z1751⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7132 u28 28),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u22 Z261 22),Z4341,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u7 Z1139 7),Z5470,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1877,Z6718,Z1877,Z1877⟩,⟨(R Z2691 u20 20),Z7338,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u65 Z421 65),Z4486,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1370,Z5575,Z1370,Z1370⟩,⟨Z2042,Z6826,Z2042,Z2042⟩,⟨Z2897,(R Z7568 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4684,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1590,Z5681,Z1590,Z1590⟩,⟨(R u44 Z2253 44),Z6959,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3319,(R (R Z7746 u28 28) u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z947 84),Z5046,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1787 u43 43),Z5824,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2556,(R Z7192 u28 28),Z2556,Z2556⟩⟩,⟨⟨(R u7 Z308 7),Z4372,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),Z5494,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1919,Z6752,Z1919,Z1919⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7413 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u26 Z459 26),Z4516,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1393,Z5598,Z1393,Z1393⟩,⟨Z2069,Z6850,Z2069,Z2069⟩,⟨(R u57 Z2947 57),Z7599,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4727,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5697,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6992 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3384,Z7798,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4064,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1013 84),Z5427,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1821,Z5844,Z1821,Z1821⟩,⟨Z2619,Z7242,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z328 71),Z4415,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1232 u86 86),Z5514,(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨Z1957,Z6779,Z1957,Z1957⟩,⟨Z2843,Z7468,Z2843,Z2843⟩⟩,⟨⟨(R Z540 u76 76),Z4575,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u94 Z1478 94),Z5633,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6886,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3045 121),Z7652,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z758,Z4966,Z758,Z758⟩,⟨(R u1 Z1666 1),Z5716,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2411,Z7047,Z2411,Z2411⟩,Z3470⟩⟩,⟨⟨⟨Z141,Z4116,Z141,Z141⟩,⟨(R Z1072 u86 86),Z5450,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1837,Z5861,Z1837,Z1837⟩,⟨(R Z2663 u116 116),(R Z7297 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4458,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z5545,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u7 Z1996 7),Z6803,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2863,(R Z7510 u116 116),Z2863,Z2863⟩⟩,⟨⟨Z625,Z4644,Z625,Z625⟩,⟨Z1557,Z5656,Z1557,Z1557⟩,⟨(R (R Z2186 u108 108) u122 122),Z6905,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R Z7696 u28 28),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z807 u76 76),Z4997,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1726,Z5763,Z1726,Z1726⟩,⟨(R u107 Z2439 107),Z7088,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 (R u22 Z881 22) 26),Z5031,(R u26 (R u22 Z881 22) 26),(R u26 (R u22 Z881 22) 26)⟩,⟨Z1755,Z5784,Z1755,Z1755⟩,⟨(R u57 Z2509 57),Z7139,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z286,Z4345,Z286,Z286⟩,⟨(R u7 Z1146 7),Z5482,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1893,Z6724,Z1893,Z1893⟩,⟨Z2738,Z7352,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z428 65),Z4492,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1377,Z5582,Z1377,Z1377⟩,⟨Z2052,Z6832,Z2052,Z2052⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7577,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z680,Z4698,Z680,Z680⟩,⟨Z1595,Z5685,Z1595,Z1595⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z6969 u116 116),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3326,(R Z7753 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,Z5050,Z958,Z958⟩,⟨(R Z1791 u43 43),Z5829,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7203,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z315 7),Z4384,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u22 Z1196 22),Z5498,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z1923,Z6757,Z1923,Z1923⟩,⟨Z2827,Z7436,Z2827,Z2827⟩⟩,⟨⟨(R Z488 u76 76),Z4545,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u84 Z1438 84),Z5610,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2073,Z6858,Z2073,Z2073⟩,⟨(R u121 Z2957 121),Z7634,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4953,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u94 Z1634 94),Z5701,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2332,(R (R Z6999 u28 28) u116 116),Z2332,Z2332⟩,⟨Z3390,(R Z7825 u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4080,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5431,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1825,Z5849,Z1825,Z1825⟩,⟨(R Z2634 u179 179),(R Z7256 u28 28),(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R u71 Z332 71),Z4422,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5521,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6783 u28 28),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2850,(R Z7477 u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u12 Z551 12),Z4582,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1485,Z5638,Z1485,Z1485⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6890,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3055 121),Z7661,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u12 Z771 12),Z4978,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1694 65),Z5738,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2426 u43 43),(R Z7058 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3500⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4319,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u22 Z1077 22),Z5454,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z1851,Z5865,Z1851,Z1851⟩,⟨Z2668,Z7309,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z364 71),Z4463,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1341,Z5550,Z1341,Z1341⟩,⟨(R u71 Z2012 71),(R Z6808 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2868,Z7516,Z2868,Z2868⟩⟩,⟨⟨Z641,Z4652,Z641,Z641⟩,⟨Z1566,Z5660,Z1566,Z1566⟩,⟨(R u107 Z2228 107),Z6918,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z7706,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z811,Z5001,Z811,Z811⟩,⟨Z1734,Z5768,Z1734,Z1734⟩,⟨(R u107 Z2444 107),(R Z7093 u116 116),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3694,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z5038,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1760,Z5788,Z1760,Z1760⟩,⟨(R u121 Z2538 121),Z7162,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z295,Z4354,Z295,Z295⟩,⟨(R u71 Z1161 71),Z5486,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1898,Z6731,Z1898,Z1898⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7361 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z440,Z4502,Z440,Z440⟩,⟨Z1384,Z5588,Z1384,Z1384⟩,⟨Z2057,(R Z6839 u28 28),Z2057,Z2057⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z7588 u28 28),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u94 Z690 94),Z4704,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1601,Z5689,Z1601,Z1601⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6975,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3353,(R Z7758 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z998 84),Z5055,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1797,Z5835,Z1797,Z1797⟩,⟨Z2596,(R Z7217 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z319 71),Z4399,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1207 u20 20),Z5502,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1931,Z6764,Z1931,Z1931⟩,⟨Z2831,Z7443,Z2831,Z2831⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4562,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1464,Z5614,Z1464,Z1464⟩,⟨Z2077,(R Z6867 u116 116),Z2077,Z2077⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7642,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z739 71),Z4958,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1640,Z5705,Z1640,Z1640⟩,⟨(R (R Z2344 u110 110) u125 125),Z7016,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4096,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u22 Z1027 22),Z5438,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u44 Z1829 44),Z5853,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2655,(R Z7276 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z336 7),Z4432,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1254 57),Z5526,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u7 Z1981 7),(R Z6791 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2854,(R Z7488 u116 116),Z2854,Z2854⟩⟩,⟨⟨(R u44 (R u12 Z559 12) 44),Z4588,(R u44 (R u12 Z559 12) 44),(R u44 (R u12 Z559 12) 44)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5644,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R u121 Z2128 121),Z6894,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),Z7672,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z782,Z4985,Z782,Z782⟩,⟨(R u65 Z1703 65),Z5742,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2430,Z7070,Z2430,Z2430⟩,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4323,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R (R u22 Z1098 22) u30 30) u54 54) u150 150),Z5459,(R (R (R (R u22 Z1098 22) u30 30) u54 54) u150 150),(R (R (R (R u22 Z1098 22) u30 30) u54 54) u150 150)⟩,⟨(R Z1867 u116 116),Z5869,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2674,Z7320,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z368 71),Z4468,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1359,Z5563,Z1359,Z1359⟩,⟨(R u71 Z2019 71),Z6812,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2874,(R Z7524 u28 28),Z2874,Z2874⟩⟩,⟨⟨Z649,Z4662,Z649,Z649⟩,⟨Z1579,Z5665,Z1579,Z1579⟩,⟨(R u107 Z2234 107),Z6934,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3255,Z7720,Z3255,Z3255⟩⟩,⟨⟨(R u65 Z840 65),Z5009,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1739,Z5772,Z1739,Z1739⟩,⟨(R u44 Z2459 44),(R Z7108 u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39383 ok39383)
